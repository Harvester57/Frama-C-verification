"""Execute the reproducer command lines of the defect ledger on an image that holds stock Frama-C.

    python tools/ledger/run_reproducers.py --image framac-dropin-src:local            # every stage
    python tools/ledger/run_reproducers.py --image framac-dropin-src:local wp-vc-verified
    python tools/ledger/run_reproducers.py --list                                     # what would run

Only command lines that a committed file spells out in full are run (`tools/ledger/defects.py` says
which, and why the others are not): `frama-c ...` on source files tracked in the stage's `diff/`
folder, needing no module that the stage's script builds. Nothing is written to make a row runnable.

One container per stage, without network and without a bind mount (AGENTS.md, Section 2): the tracked
files of the stage's `diff/` folder are copied in with `reproducer_driver.py`, which runs each command
under a timeout in a fresh copy of its folder, and builds and runs each concrete execution the stage
commits, once with `-fsanitize=address,undefined` and once without. The container is removed whatever
happens. On the host, each committed check is applied to the output (`defects.evaluate_check`), and
the result is merged, stage by stage as each finishes, into `ledger/reproducer_runs.json`, which
`build_ledger.py` reads.

What a run establishes: that this command line, on this image, ended with this exit code and this
output, and which of the checks its stage commits for it that output meets. It does not judge what
the output means for the defect: its impact needs the oracle of docs/ALIGNMENT_PLAN.md (Phase 3,
step 6), which this tool does not have.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime
import hashlib
import json
import subprocess
import sys
import tempfile
import threading
from pathlib import Path
from typing import Any

import defects
import ledgerlib
import replays

_WRITE = threading.Lock()


def sh(argv: list[str], *, timeout: float | None = None) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(argv, capture_output=True, timeout=timeout, check=False)


def text_of(done: subprocess.CompletedProcess[bytes]) -> str:
    return (done.stdout + done.stderr).decode("utf-8", "replace")


def jobs_of(records: list[dict[str, Any]], seconds: int) -> dict[str, Any]:
    """The job list of a stage and, in the same order, the record each job belongs to."""
    commands: list[dict[str, Any]] = []
    executions: list[dict[str, Any]] = []
    owners: dict[str, list[tuple[str, dict[str, Any]]]] = {"commands": [], "exec": []}
    for record in records:
        for command in record["reproducer"]["commands"]:
            if defects.is_runnable(command):
                inside = command["cwd"][len(command["copy_root"]) :].strip("/")
                commands.append(
                    {
                        "index": len(commands),
                        "argv": command["argv"],
                        "env": command["env"],
                        "copy_root": command["copy_root"],
                        "cwd_in_copy": inside,
                        # The time its stage allows the command, where the stage commits one.
                        "limit": command["limit_seconds"] or seconds,
                    }
                )
                owners["commands"].append((record["id"], command))
        for execution in record["reproducer"]["exec"]:
            executions.append(
                {
                    "index": len(executions),
                    "file": execution["file"],
                    "dir": execution["dir"],
                    "defines": execution["defines"],
                    "compile_flags": execution["compile_flags"],
                }
            )
            owners["exec"].append((record["id"], execution))
    return {"jobs": {"commands": commands, "exec": executions}, "owners": owners}


def read_stream(out: Path, name: str) -> bytes:
    path = out / name
    return path.read_bytes() if path.is_file() else b""


def judge(owners: dict[str, Any], results: dict[str, Any], out: Path) -> dict[str, dict[str, Any]]:
    """Per defect: each run with the committed checks applied to its output."""
    by_defect: dict[str, dict[str, Any]] = {}
    codes = {entry["index"]: entry for entry in results["commands"]}
    for index, (identifier, command) in enumerate(owners["commands"]):
        if index not in codes:
            raise SystemExit(f"command {index} left no result ({command['text'][:80]})")
        raw_out, raw_err = read_stream(out, f"c{index}.out"), read_stream(out, f"c{index}.err")
        stdout, stderr = raw_out.decode("utf-8", "replace"), raw_err.decode("utf-8", "replace")
        output = stdout + "\n" + stderr
        code = codes[index]["exit_code"]
        lines = [line.rstrip() for line in output.splitlines() if line.strip()]
        by_defect.setdefault(identifier, {"commands": [], "exec": []})["commands"].append(
            {
                "role": command["role"],
                "text": command["text"],
                "inputs_sha256": command["inputs_sha256"],
                "limit_seconds": codes[index]["limit"],
                "exit_code": code,
                "seconds": codes[index]["seconds"],
                "output_sha256": hashlib.sha256(raw_out + b"\0" + raw_err).hexdigest(),
                "checks": [
                    {**check, "met": defects.evaluate_check(check, code, output, stdout)} for check in command["checks"]
                ],
                "tail": [line[:200] for line in lines[-3:]],
            }
        )
    built = {entry["index"]: entry for entry in results["exec"]}
    for index, (identifier, execution) in enumerate(owners["exec"]):
        if index not in built:
            raise SystemExit(f"execution {index} left no result ({execution['file']})")
        configs: dict[str, Any] = {}
        for name, config in built[index]["configs"].items():
            entry: dict[str, Any] = {"built": config["built"], "exit_code": config["exit_code"]}
            if config["built"]:
                stdout = read_stream(out, f"x{index}.{name}.out").decode("utf-8", "replace")
                stderr = read_stream(out, f"x{index}.{name}.err").decode("utf-8", "replace")
                output = stdout + "\n" + stderr
                met = [defects.evaluate_check(c, config["exit_code"], output, stdout) for c in execution["checks"]]
                entry["checks_met"] = all(m is True for m in met)
                entry["stdout_sha256"] = hashlib.sha256(stdout.encode()).hexdigest()
                if name == "gcc_asan_ubsan":
                    entry["sanitizer_clean"] = defects.sanitizer_clean(output)
            else:
                entry["build_tail"] = read_stream(out, f"x{index}.{name}.build").decode("utf-8", "replace")[-300:]
            configs[name] = entry
        by_defect.setdefault(identifier, {"commands": [], "exec": []})["exec"].append(
            {"file": execution["file"], "inputs_sha256": execution["inputs_sha256"], "configs": configs}
        )
    return dict(sorted(by_defect.items()))


def run_stage(
    root: Path, stage: str, records: list[dict[str, Any]], image: str, image_id: str, seconds: int, tree: str
) -> dict[str, Any]:
    planned = jobs_of(records, seconds)
    planned["jobs"]["source_tree"] = tree
    name = f"reproducers-{stage}"
    sh(["docker", "rm", "-f", name])
    try:
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "src"
            for rel in ledgerlib.tracked_files(root, f"{stage}/diff/*"):
                target = source / "tree" / rel[len(stage) + 1 :]
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes((root / rel).read_bytes())
            (source / "jobs.json").write_text(json.dumps(planned["jobs"]), encoding="utf-8", newline="\n")
            driver = Path(__file__).with_name("reproducer_driver.py").read_bytes().replace(b"\r\n", b"\n")
            (source / "reproducer_driver.py").write_bytes(driver)
            created = sh(
                [
                    "docker",
                    "create",
                    "--network=none",
                    "--name",
                    name,
                    "--entrypoint",
                    "bash",
                    image,
                    "-lc",
                    "python3 -I /tmp/src/reproducer_driver.py",
                ]  # fmt: skip
            )
            if created.returncode != 0:
                raise SystemExit(f"{stage}: docker create failed: {text_of(created)[-300:]}")
            copied = sh(["docker", "cp", f"{source}/.", f"{name}:/tmp/src"])
            if copied.returncode != 0:
                raise SystemExit(f"{stage}: docker cp failed: {text_of(copied)[-300:]}")
            jobs = planned["jobs"]
            started = sh(
                ["docker", "start", "-a", name],
                timeout=sum(job["limit"] for job in jobs["commands"]) + 400 * len(jobs["exec"]) + 900,
            )
            out = Path(temp) / "out"
            fetched = sh(["docker", "cp", f"{name}:/tmp/out", str(out)])
            if fetched.returncode != 0 or not (out / "results.json").is_file():
                raise SystemExit(
                    f"{stage}: no results came back (exit {started.returncode}): {text_of(started)[-400:]}"
                )
            results = json.loads((out / "results.json").read_text(encoding="utf-8"))
            judged = judge(planned["owners"], results, out)
    finally:
        sh(["docker", "rm", "-f", name])
    return {
        "image": {"name": image, "id": image_id},
        "frama_c": (results["frama_c"] or ["not read"])[0],
        "date": datetime.date.today().isoformat(),
        "source_tree": results.get("source_tree"),
        "default_limit_seconds": seconds,
        "sanitizer_probe": {
            compiler: {"link_exit_code": probe["link_exit_code"], "run_exit_code": probe["run_exit_code"]}
            for compiler, probe in sorted(results["sanitizer_probe"].items())
        },
        "defects": judged,
    }


def merge(root: Path, stage: str, result: dict[str, Any]) -> None:
    """Write one stage's runs into the record as soon as they exist, so a later failure loses nothing."""
    path = root / defects.RUNS
    with _WRITE:
        record = json.loads(ledgerlib.read_text(path)) if path.exists() else {}
        record["note"] = (
            "Written by tools/ledger/run_reproducers.py. One entry per stage: the image, the date, and for each "
            "defect the command lines and concrete executions that were run, with their exit codes and, for each "
            "check its stage commits, whether the output met it. The entries record runs; tools/ledger/defects.py "
            "says what they establish."
        )
        stages = record.setdefault("stages", {})
        stages[stage] = result
        record["stages"] = dict(sorted(stages.items()))
        ledgerlib.write_text(path, ledgerlib.dump_json(record))


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("stages", nargs="*")
    parser.add_argument("--image")
    parser.add_argument("--jobs", type=int, default=3, help="stages run at once")
    parser.add_argument("--timeout", type=int, default=300, help="seconds allowed to one command line")
    parser.add_argument(
        "--source-tree",
        default="/home/opam/frama-c",
        help="directory of the image whose git commit is recorded, when the image keeps a source tree",
    )
    parser.add_argument("--list", action="store_true", help="print what would run, and run nothing")
    args = parser.parse_args(argv)
    root = ledgerlib.REPO_ROOT
    registry = [s["dir"] for s in ledgerlib.load_registry()]
    unknown = sorted(set(args.stages) - set(registry))
    if unknown:
        raise SystemExit(f"not stages: {unknown}")
    built = defects.build(root, registry, replays.build(root, registry))
    todo: dict[str, list[dict[str, Any]]] = {}
    for stage in args.stages or registry:
        file = built["files"].get(f"{defects.OUTPUT_DIR}/{stage}.json")
        if file:
            planned = jobs_of(file["defects"], args.timeout)["jobs"]
            if planned["commands"] or planned["exec"]:
                todo[stage] = file["defects"]
    if args.list:
        total = 0
        for stage, records in todo.items():
            planned = jobs_of(records, args.timeout)["jobs"]
            total += len(planned["commands"])
            print(f"{stage}: {len(planned['commands'])} command lines, {len(planned['exec'])} concrete executions")
        print(f"{total} command lines in {len(todo)} stages")
        return 0
    if not args.image:
        raise SystemExit("--image is required to run")
    inspected = sh(["docker", "image", "inspect", "-f", "{{.Id}}", args.image])
    image_id = text_of(inspected).strip()
    if not image_id.startswith("sha256:"):
        raise SystemExit(f"image {args.image} not found locally")
    failed: list[str] = []
    with concurrent.futures.ThreadPoolExecutor(max(1, args.jobs)) as pool:
        futures = {
            pool.submit(run_stage, root, stage, records, args.image, image_id, args.timeout, args.source_tree): stage
            for stage, records in todo.items()
        }
        for future in concurrent.futures.as_completed(futures):
            stage = futures[future]
            try:
                result = future.result()
            except (SystemExit, subprocess.TimeoutExpired, OSError, ValueError) as error:
                failed.append(stage)
                print(f"{stage}: NOT RECORDED: {str(error)[:300]}", flush=True)
                continue
            merge(root, stage, result)
            runs = [r for entry in result["defects"].values() for r in entry["commands"]]
            checked = [r for r in runs if r["checks"]]
            met = sum(1 for r in checked if all(c["met"] is True for c in r["checks"]))
            print(
                f"{stage}: {len(runs)} command lines run; {len(checked)} carry a committed check, of which {met} "
                f"met every one; {len(runs) - len(checked)} carry none",
                flush=True,
            )
    print(f"{defects.RUNS}: {len(todo) - len(failed)} stages recorded, {len(failed)} not recorded {sorted(failed)}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
