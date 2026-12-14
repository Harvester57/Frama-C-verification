"""Run the case drivers of `ledger/package_cases.toml` inside the image (no network).

A generated case (`tools/ledger/row_cases.py`) runs its reproducer and control command lines and the
stage's concrete executions instead (`one_generated`). For every other case, in its own copy of its
folder:
- `frama_c`, then `frama_c_2` if given: stock `frama-c` with those arguments;
- `commands`: other command lines (for example a compiler printing assembly), in order;
- every program of `programs` (default: the driver), built and run under the three sanitizer
  configurations of `ub_check.py`, once per variant (a list of `-D` options). A program the
  `frama_c` command wrote (for example with `-ocode printed.c`) can be named here.
Raw outputs go to $W/out/cases/<id>/; `tools/ledger/package_runs.py --import` reads them and keeps
only hashes, check results and short tails.

    python3 run_cases.py cases.json     (cases.json is written by package_runs.py stage)
"""

import concurrent.futures
import json
import os
import shutil
import subprocess
import sys

W = os.environ.get("W", "/tmp/x")
COMMON = ["-O0", "-g", "-fno-omit-frame-pointer", "-w"]
CONFIGS = {
    "gcc-ub-asan": ["gcc", "-fsanitize=undefined,address,float-cast-overflow", "-fno-sanitize-recover=all"],
    "clang-ub-asan": ["clang", "-fsanitize=undefined,address", "-fno-sanitize-recover=all"],
    "clang-msan": ["clang", "-fsanitize=memory", "-fsanitize-memory-track-origins", "-fno-sanitize-recover=all"],
}
# The image has no llvm-symbolizer; the sanitizer runtimes accept addr2line, so that clang's reports
# carry the file and line of each frame (gcc's runtime symbolizes on its own).
SYMBOLIZER = "external_symbolizer_path=/usr/bin/addr2line"
ENV = dict(
    os.environ,
    ASAN_OPTIONS="detect_leaks=0:halt_on_error=1:abort_on_error=0:" + SYMBOLIZER,
    UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1:" + SYMBOLIZER,
    MSAN_OPTIONS="halt_on_error=1:" + SYMBOLIZER,
)


def run(cmd, cwd, timeout):
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            env=ENV,
            stdin=subprocess.DEVNULL,
            timeout=timeout,
            errors="replace",
        )
        return p.returncode, (p.stdout or ""), (p.stderr or "")
    except subprocess.TimeoutExpired:
        return 124, "", "timeout"


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def iso_check(path, defines, cwd):
    """Whether a C file is ISO C as gcc reads it: it compiles as GNU C, and with -std=c11
    -pedantic-errors. _DEFAULT_SOURCE only declares library functions; it allows no extension."""
    gnu = run(["gcc", "-std=gnu11", "-fsyntax-only", "-w"] + defines + [path], cwd, 120)
    iso = run(
        ["gcc", "-std=c11", "-pedantic-errors", "-fsyntax-only", "-D_DEFAULT_SOURCE"] + defines + [path], cwd, 120
    )
    # A file of lemmas only is an empty translation unit, which says nothing about a program.
    errors = [ln for ln in iso[2].splitlines() if "error" in ln and "empty translation unit" not in ln]
    first = errors[0] if errors else ""
    if iso[0] != 0 and not errors:
        iso = (0,) + iso[1:]
    return {"file": path, "gnu_rc": gnu[0], "iso_rc": iso[0], "iso_error": first[:300]}


def one_generated(case, out, work):
    """A case written from a ledger row (tools/ledger/row_cases.py): its reproducer and control command
    lines, each in its folder, then each concrete execution the stage commits, built and run under the
    three configurations, then an ISO C check of every C file the command lines and executions name."""
    iso = []
    for i, entry in enumerate(case.get("runs") or []):
        cwd = os.path.join(work, entry.get("cwd") or "")
        env = dict(ENV, **(entry.get("env") or {}))
        try:
            p = subprocess.run(
                ["frama-c"] + entry["argv"],
                cwd=cwd,
                capture_output=True,
                text=True,
                env=env,
                stdin=subprocess.DEVNULL,
                timeout=entry.get("limit_seconds") or case.get("limit_seconds", 600),
                errors="replace",
            )
            rc, so, se = p.returncode, p.stdout or "", p.stderr or ""
        except subprocess.TimeoutExpired:
            rc, so, se = 124, "", "timeout"
        write(os.path.join(out, f"run{i}.out"), so + "\n" + se)
        write(os.path.join(out, f"run{i}.stdout"), so)
        write(os.path.join(out, f"run{i}.rc"), str(rc))
        for name in entry.get("files") or []:
            if name.endswith((".c", ".i")) and os.path.isfile(os.path.join(cwd, name)):
                iso.append(dict(iso_check(name, [], cwd), run=i))
    for pi, ex in enumerate(case.get("execs") or []):
        flags = [f for f in ex.get("flags") or [] if f != "-lm"]
        # The stages name their defines without -D, as reproducer_driver.py reads them.
        ex = dict(ex, defines=[d if d.startswith("-D") else "-D" + d for d in ex.get("defines") or []])
        # Built and run in the folder of its file, as reproducer_driver.py does.
        where = os.path.join(work, os.path.dirname(ex["file"]))
        source = os.path.basename(ex["file"])
        for cfg, tool in CONFIGS.items():
            tag = f"p{pi}.v0.{cfg}"
            exe = os.path.join(work, "a.out")
            build = tool[:1] + COMMON + tool[1:] + flags + ex.get("defines", []) + [source, "-o", exe, "-lm"]
            brc, _, bse = run(build, where, 300)
            write(os.path.join(out, tag + ".build_rc"), str(brc))
            if brc != 0:
                write(os.path.join(out, tag + ".build_err"), bse[-4000:])
                continue
            rrc, rso, rse = run([exe], where, 60)
            write(os.path.join(out, tag + ".run_rc"), str(rrc))
            write(os.path.join(out, tag + ".stdout"), rso)
            write(os.path.join(out, tag + ".stderr"), rse)
        iso.append(dict(iso_check(source, ex.get("defines", []), where), file=ex["file"], exec=pi))
    write(os.path.join(out, "iso.json"), json.dumps(iso, indent=1, sort_keys=True) + "\n")


def one(case, root):
    out = os.path.join(root, case["id"])
    work = os.path.join("/tmp", "case-" + case["id"])
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(os.path.join(W, case["dir"]), work)
    os.makedirs(out, exist_ok=True)
    if case.get("generated"):
        one_generated(case, out, work)
        return
    limit = case.get("limit_seconds", 600)
    for key in ("frama_c", "frama_c_2"):
        if case.get(key):
            rc, so, se = run(["frama-c"] + case[key], work, limit)
            write(os.path.join(out, key + ".out"), so + se)
            write(os.path.join(out, key + ".rc"), str(rc))
    for ci, argv in enumerate(case.get("commands") or []):
        rc, so, se = run(argv, work, limit)
        write(os.path.join(out, f"cmd{ci}.out"), so + se)
        write(os.path.join(out, f"cmd{ci}.rc"), str(rc))
    for pi, program in enumerate(case.get("programs") or [case["driver"]]):
        for vi, variant in enumerate(case.get("variants") or [[]]):
            # A variant is a list of -D options, or {"defines": [...], "args": [...]}.
            defines = variant.get("defines", []) if isinstance(variant, dict) else variant
            args = variant.get("args", []) if isinstance(variant, dict) else []
            for cfg, tool in CONFIGS.items():
                tag = f"p{pi}.v{vi}.{cfg}"
                exe = os.path.join(work, "a.out")
                build = tool[:1] + COMMON + tool[1:] + defines + [program, "-o", exe, "-lm"]
                brc, _, bse = run(build, work, 300)
                write(os.path.join(out, tag + ".build_rc"), str(brc))
                if brc != 0:
                    write(os.path.join(out, tag + ".build_err"), bse[-4000:])
                    continue
                rrc, rso, rse = run([exe] + args, work, 60)
                write(os.path.join(out, tag + ".run_rc"), str(rrc))
                write(os.path.join(out, tag + ".stdout"), rso)
                write(os.path.join(out, tag + ".stderr"), rse)


def main(spec_path):
    cases = json.load(open(spec_path, encoding="utf-8"))
    root = os.path.join(W, "out", "cases")
    os.makedirs(root, exist_ok=True)
    jobs = int(os.environ.get("JOBS", "1"))
    if jobs > 1:
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            for done in pool.map(lambda c: (one(c, root), c["id"])[1], cases):
                print("case", done, "done", flush=True)
    else:
        for case in cases:
            one(case, root)
            print("case", case["id"], "done", flush=True)
    versions = {
        t: subprocess.run([t, "--version"], capture_output=True, text=True).stdout.splitlines()[0]
        for t in ("gcc", "clang")
    }
    versions["frama-c"] = subprocess.run(["frama-c", "-version"], capture_output=True, text=True).stdout.strip()
    write(os.path.join(root, "versions.json"), json.dumps(versions, indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main(sys.argv[1])
