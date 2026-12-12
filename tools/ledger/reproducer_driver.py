"""Runs inside the container started by `run_reproducers.py`; it is copied in with its job list.

    python3 -I /tmp/src/reproducer_driver.py

Reads `/tmp/src/jobs.json`, runs each command in a fresh copy of its folder, builds and runs each
concrete execution with and without sanitizers, and leaves in `/tmp/out` one `results.json` with the
exit codes and durations and one file per captured stream. It decides nothing: the checks are
applied on the host. Standard library only, since it runs with the Python of the image.
"""

import json
import os
import shutil
import subprocess
import time
from pathlib import Path

SRC = Path("/tmp/src")
OUT = Path("/tmp/out")
RUN = Path("/tmp/run")
SANITIZED = ["gcc", "-std=c99", "-O0", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
PLAIN = ["clang", "-std=c99", "-O2"]


def run(argv, cwd, limit, extra=None):
    """(exit code, stdout, stderr, seconds); 124 after a timeout, 127 when the program cannot start."""
    env = dict(os.environ)
    env.update(extra or {})
    started = time.monotonic()
    try:
        child = subprocess.Popen(
            argv, cwd=str(cwd), env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True
        )
    except OSError as error:
        return 127, b"", str(error).encode(), 0.0
    try:
        out, err = child.communicate(timeout=limit)
        code = child.returncode
    except subprocess.TimeoutExpired:
        # The provers a command starts are in its process group: a negative pid names the group.
        try:
            os.kill(-child.pid, 9)
        except OSError:
            pass
        out, err = child.communicate()
        code = 124
    if code < 0:
        code = 128 - code
    return code, out, err, round(time.monotonic() - started, 1)


def fresh(folder):
    shutil.rmtree(RUN, ignore_errors=True)
    shutil.copytree(SRC / "tree" / folder, RUN)


def keep(name, data):
    (OUT / name).write_bytes(data)


def main():
    jobs = json.loads((SRC / "jobs.json").read_text(encoding="utf-8"))
    OUT.mkdir(parents=True, exist_ok=True)
    results: dict = {"commands": [], "exec": [], "sanitizer_probe": {}}

    code, out, err, _ = run(["frama-c", "-version"], SRC, 60)
    results["frama_c"] = (out + err).decode("utf-8", "replace").strip().splitlines()[:1]
    results["frama_c_exit_code"] = code

    # The commit of the source tree the image keeps, when it keeps one. That the installed Frama-C was
    # built from it is not something a run can show.
    results["source_tree"] = None
    tree = jobs.get("source_tree")
    if tree and Path(tree, ".git").exists():
        code, out, _, _ = run(["git", "rev-parse", "HEAD"], tree, 60)
        changed, listed, _, _ = run(["git", "status", "--porcelain", "--untracked-files=no"], tree, 300)
        if code == 0 and changed == 0:
            results["source_tree"] = {
                "path": tree,
                "head": out.decode("utf-8", "replace").strip(),
                "tracked_files_modified": len(listed.decode("utf-8", "replace").splitlines()),
            }

    probe = OUT / "probe"
    probe.mkdir(exist_ok=True)
    (probe / "p.c").write_text("int main(void) { return 0; }\n", encoding="utf-8")
    for compiler in ("gcc", "clang"):
        link, _, err, _ = run([compiler, "-fsanitize=undefined,address", "p.c", "-o", "p_" + compiler], probe, 120)
        entry: dict = {"link_exit_code": link, "run_exit_code": None, "detail": err.decode("utf-8", "replace")[-200:]}
        if link == 0:
            entry["run_exit_code"], _, err, _ = run([str(probe / ("p_" + compiler))], probe, 60)
            entry["detail"] = err.decode("utf-8", "replace")[-200:]
        results["sanitizer_probe"][compiler] = entry
    shutil.rmtree(probe, ignore_errors=True)

    for job in jobs["commands"]:
        fresh(job["copy_root"])
        cwd = RUN / job["cwd_in_copy"] if job["cwd_in_copy"] else RUN
        code, out, err, seconds = run(job["argv"], cwd, job["limit"], job["env"])
        keep(f"c{job['index']}.out", out)
        keep(f"c{job['index']}.err", err)
        results["commands"].append(
            {"index": job["index"], "exit_code": code, "seconds": seconds, "limit": job["limit"]}
        )

    for job in jobs["exec"]:
        compile_flags = [f for f in job["compile_flags"] if not (f.startswith("-l") or f == "-pthread")]
        link_flags = [f for f in job["compile_flags"] if f.startswith("-l") or f == "-pthread"]
        defines = ["-D" + d for d in job["defines"]]
        built_entry: dict = {"index": job["index"], "configs": {}}
        for name, base in (("gcc_asan_ubsan", SANITIZED), ("clang_O2", PLAIN)):
            fresh(job["dir"])
            source = RUN / job["file"]
            binary = f"/tmp/exec_{job['index']}_{name}"
            argv = [*base, *compile_flags, *defines, source.name, "-o", binary, *link_flags, "-lm"]
            built, out, err, _ = run(argv, source.parent, 300)
            keep(f"x{job['index']}.{name}.build", out + err)
            config: dict = {"built": built == 0, "exit_code": None, "seconds": None}
            if built == 0:
                code, out, err, seconds = run([binary], source.parent, 60, {"ASAN_OPTIONS": "detect_leaks=0"})
                keep(f"x{job['index']}.{name}.out", out)
                keep(f"x{job['index']}.{name}.err", err)
                config.update(exit_code=code, seconds=seconds)
            built_entry["configs"][name] = config
        results["exec"].append(built_entry)

    (OUT / "results.json").write_text(json.dumps(results, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
