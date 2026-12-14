#!/usr/bin/env python3
"""Runs of the upstream bug packages and of the case drivers that classify their GitHub issues.

    python tools/ledger/package_runs.py stage --packages ../frama-c/docs/upstream/frama-c --out DIR
    python tools/ledger/package_runs.py run --out DIR --image IMAGE [--parts stock,sanitizers,cases]
    python tools/ledger/package_runs.py --import DIR
    python tools/ledger/package_runs.py --labels

A package of `../frama-c/docs/upstream/frama-c` is a reproducer (`repro/NN-*.sh` and its C files)
and a patch (`patches/NN-*.patch`). `ledger/package_cases.toml` names the packages and, for each
GitHub issue, the cases that classify it: a driver C file under `tools/ledger/package_harness/cases/`,
the `frama-c` command run on it, the checks its output must meet, and the rule of Phase 3 step 6
(docs/ALIGNMENT_PLAN.md) that judges it.

`stage` copies the packages, the case drivers and the harness of `tools/ledger/package_harness/`
into DIR/w and writes the SHA-256 of every staged file to DIR/w/inputs.json. `run` executes them in
containers without network (docker create --network=none, docker cp, docker start -a, docker cp,
docker rm -f), each part on a fresh container of IMAGE:
- stock: each package's reproducer on the image's own build of Frama-C;
- sanitizers: every reproducer C file with a `main`, under three sanitizer configurations;
- cases: every case (`run_cases.py`);
- patched: each package's patch applied with `git am --3way`, rebuilt, installed, reproducer rerun;
- upstream: upstream `master` fetched from the git bundle DIR/w/up.bundle, rebuilt, reproducers rerun.

`--import DIR` reduces a run to `ledger/package_runs.json`: exit codes, `RESULT:` lines, the hashes of
inputs and outputs, and for each case the result of each check. Raw logs are never copied. The
record names the image by its id. `--labels` prints the `evidence:`, `reach:` and `impact:` labels the
record gives each issue.

How a case is judged is written here, not in the record: `RULES` transcribes the family table of
Phase 3 step 6 and the owner's clarifications of 2026-12-13, `NEUTRAL` lists the options that leave a
command at default reach, and `UNSOUND_MODELS` the WP models the WP manual documents as unsound.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any

import ledgerlib
from defects import SANITIZER_MARKS, evaluate_check

RECORD = "ledger/package_runs.json"
CASES = "ledger/package_cases.toml"
HARNESS = Path(__file__).resolve().parent / "package_harness"
MSAN_MARK = "WARNING: MemorySanitizer"
SAN_LINE = re.compile(r"(runtime error:.*|ERROR: AddressSanitizer: [^\n]*|WARNING: MemorySanitizer: [^\n]*)")
CONFIGS = ("gcc-ub-asan", "clang-ub-asan", "clang-msan")

# Options that select what is printed, which prover runs or which target is modelled, and leave a
# command at default reach. Any other option makes the case `non-default`.
NEUTRAL = {
    "-no-unicode": "output encoding",
    "-then": "sequencing",
    "-then-on": "sequencing on a project another option made",
    "-report": "prints property statuses",
    "-print": "prints the normalised program",
    "-ocode": "names the file -print writes",
    "-eva": "runs Eva with its defaults",
    "-wp": "runs WP with its defaults",
    "-rte": "runs RTE with its defaults (-rte-float-to-int, -rte-div, -rte-shift and -rte-mem are on)",
    "-e-acsl": "runs E-ACSL with its defaults (what e-acsl-gcc runs)",
    "-then-last": "sequencing on the last project made",
    "-wp-prover": "chooses the provers",
    "-wp-timeout": "prover time limit",
    "-wp-cache": "prover cache mode",
    "-wp-par": "number of prover processes",
    "-wp-session": "where proofs and scripts are kept",
    "-wp-print": "prints the goals",
    "-wp-rte": "adds RTE guards to WP goals",
    "-eva-msg-key": "message selection",
    "-wp-msg-key": "message selection",
    "-kernel-msg-key": "message selection",
    "-cpp-extra-args": "preprocessor arguments",
}
# Options that take an argument (the next word is not an option of its own).
TAKES_ARGUMENT = {
    "-ocode",
    "-wp-prover",
    "-wp-timeout",
    "-wp-cache",
    "-machdep",
    "-eva-msg-key",
    "-wp-msg-key",
    "-kernel-msg-key",
    "-cpp-extra-args",
    "-wp-model",
    "-eva-domains",
    "-eva-builtin",
    "-eva-slevel",
    "-eva-precision",
    "-then-on",
    "-wp-par",
    "-wp-session",
    "-warn-special-float",
}
# WP models the WP manual documents as unsound (section 2.4.3 of the local copy,
# ../frama-c/docs/references/wp/frama-c-wp-manual.md).
UNSOUND_MODELS = {
    "cast": '"Select Typed memory model with unlimited casts (unsound)."',
    "real": '"Real Model: floating-point operations are transformed on reals, with no rounding. This is completely unsound with respect to C and IEEE semantics."',
}

RULES = {
    "run-violates": "a goal or status Valid, a value range missed or a point reported unreachable, and one "
    "sanitizer-clean concrete run, in all three configurations, that shows it false",
    "two-runs": "a dependency or assigns clause reported Valid or irrelevant, and two sanitizer-clean runs that "
    "differ only in that input and print different outputs",
    "missing-alarm": "no alarm at the targeted operation, a clean run on in-range inputs, and a run whose first "
    "sanitizer report is undefined behaviour at that operation (owner, 2026-12-13)",
    "closed-false": "a false closed statement, lemma or `ensures \\false` under a satisfiable precondition proved "
    "on a model the WP manual does not call unsound, and a concrete evaluation or a second proof showing it "
    "false (owner, 2026-12-13)",
    "printer-diff": "the program Frama-C prints and the source, both sanitizer-clean, print different outputs",
    "access-count": "the code Frama-C prints differs from the source in an access the native run cannot show, "
    "counted in the printed code and the compiled source",
    "monitor-accepts": "an instrumented run that accepts a UB-free execution violating the annotation (E-ACSL row): "
    "the E-ACSL monitor of the driver runs to its end without reporting the annotation, a control annotation "
    "that is false is reported by the same monitor, and the driver built natively runs sanitizer-clean in all "
    "three configurations and prints a value that makes the annotation false",
    "no-cli": "no command line reaches the code: never soundness",
}


# How a met case shows its rule, as `--labels` prints it next to the labels.
SHOWN_BY = {
    "run-violates": "run-violates: a clean run",
    "two-runs": "two-runs: two clean runs",
    "missing-alarm": "missing-alarm: first sanitizer report at the operation",
    "printer-diff": "printer-diff: the printed program run",
    "access-count": "access-count: observable access counted in the assembly",
    "monitor-accepts": "monitor-accepts: the instrumented run and a clean native run",
}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_cases(root: Path = ledgerlib.REPO_ROOT) -> dict[str, Any]:
    with (root / CASES).open("rb") as handle:
        return tomllib.load(handle)


# ----------------------------------------------------------------------------- stage and run


def stage_rows(w: Path, spec: dict[str, Any]) -> list[dict[str, Any]]:
    """Stage the generated cases: the tracked files of each stage folder they name, under w/rows/."""
    cases = []
    staged: set[str] = set()
    for case in spec["case"]:
        if not case.get("generated"):
            continue
        if case["dir"] not in staged:
            for rel in ledgerlib.tracked_files(ledgerlib.REPO_ROOT, f"{case['dir']}/*"):
                dest = w / "rows" / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes((ledgerlib.REPO_ROOT / rel).read_bytes())
            staged.add(case["dir"])
        cases.append(
            {k: v for k, v in case.items() if k in ("id", "generated", "runs", "execs", "limit_seconds")}
            | {"dir": f"rows/{case['dir']}"}
        )
    return cases


def stage(packages: Path | None, out: Path, branches: dict[int, str], rows_only: bool = False) -> None:
    spec = load_cases()
    w = out / "w"
    if rows_only:
        cases = stage_rows(w, spec)
        for f in HARNESS.rglob("*"):
            if f.is_file() and f.parent == HARNESS:
                (w / f.name).write_bytes(f.read_bytes())
        (w / "cases.json").write_text(json.dumps(cases, indent=1) + "\n", encoding="utf-8", newline="\n")
        inputs = {
            p.relative_to(w).as_posix(): sha256(p.read_bytes())
            for p in sorted(w.rglob("*"))
            if p.is_file() and p.name != "inputs.json"
        }
        (w / "inputs.json").write_text(
            json.dumps(inputs, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n"
        )
        print(f"staged {len(cases)} generated row cases, {len(inputs)} files in {w}")
        return
    assert packages is not None
    for sub in ("repro", "patches", "cases"):
        (w / sub).mkdir(parents=True, exist_ok=True)
    for n in spec["packages"]:
        pkg = f"{n:02d}"
        if n in branches:
            repo = packages.parents[2]
            names = subprocess.run(
                [
                    "git",
                    "-C",
                    str(repo),
                    "ls-tree",
                    "--name-only",
                    branches[n],
                    "docs/upstream/frama-c/repro/",
                    "docs/upstream/frama-c/patches/",
                ],
                capture_output=True,
                text=True,
                check=True,
            ).stdout.split()
            for path in names:
                if Path(path).name.startswith(pkg + "-"):
                    blob = subprocess.run(
                        ["git", "-C", str(repo), "show", f"{branches[n]}:{path}"], capture_output=True, check=True
                    ).stdout
                    sub = "patches" if "/patches/" in path else "repro"
                    (w / sub / Path(path).name).write_bytes(blob)
            continue
        for sub in ("repro", "patches"):
            for f in sorted((packages / sub).glob(pkg + "-*")):
                (w / sub / f.name).write_bytes(f.read_bytes())
    for f in HARNESS.rglob("*"):
        if f.is_file():
            dest = w / f.relative_to(HARNESS)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(f.read_bytes())
    cases = stage_rows(w, spec)
    for case in spec["case"]:
        if case.get("generated"):
            continue
        driver = Path(case["driver"])
        cases.append(
            {
                k: v
                for k, v in case.items()
                if k in ("id", "frama_c", "frama_c_2", "commands", "programs", "variants", "limit_seconds")
            }
            | {"dir": str(Path("cases") / driver.parent).replace("\\", "/"), "driver": driver.name}
        )
    (w / "cases.json").write_text(json.dumps(cases, indent=1) + "\n", encoding="utf-8", newline="\n")
    inputs = {
        p.relative_to(w).as_posix(): sha256(p.read_bytes())
        for p in sorted(w.rglob("*"))
        if p.is_file() and p.name != "inputs.json"
    }
    (w / "inputs.json").write_text(json.dumps(inputs, indent=1, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(f"staged {len(spec['packages'])} packages, {len(cases)} cases, {len(inputs)} files in {w}")


SCRIPTS = {
    "stock": "W=/tmp/x JOBS=6 bash /tmp/x/run_stock.sh stock {packages}",
    "sanitizers": "W=/tmp/x python3 /tmp/x/ub_check.py /tmp/x/out/ub.json",
    "cases": "W=/tmp/x python3 /tmp/x/run_cases.py /tmp/x/cases.json",
    "row_cases": "W=/tmp/x JOBS={jobs} python3 /tmp/x/run_cases.py /tmp/x/cases.json",
    "patched": "W=/tmp/x bash /tmp/x/run_patched.sh patched {packages}",
    "upstream": "W=/tmp/x bash /tmp/x/run_upstream.sh {packages}",
}


def run(out: Path, image: str, parts: list[str], jobs: int = 1) -> int:
    spec = load_cases()
    packages = " ".join(f"{n:02d}" for n in spec["packages"])
    today = datetime.date.today().isoformat()
    image_id = subprocess.run(
        ["docker", "image", "inspect", image, "--format", "{{.Id}}"], capture_output=True, text=True, check=True
    ).stdout.strip()
    meta_path = out / "meta.json"
    meta = json.loads(meta_path.read_text(encoding="utf-8")) if meta_path.exists() else {}
    meta.update(image=image, image_id=image_id)
    (out / "out").mkdir(parents=True, exist_ok=True)
    for part in parts:
        script = SCRIPTS[part].format(packages=packages, jobs=jobs)
        meta.setdefault("dates", {})[part] = today
        cmd = f"rm -rf /tmp/x && cp -r /tmp/w /tmp/x && mkdir -p /tmp/x/out && {script}"
        cid = subprocess.run(
            ["docker", "create", "--network=none", image, "bash", "-c", cmd], capture_output=True, text=True, check=True
        ).stdout.strip()
        try:
            subprocess.run(["docker", "cp", str(out / "w") + "/.", f"{cid}:/tmp/w"], check=True)
            started = subprocess.run(["docker", "start", "-a", cid], capture_output=True, text=True)
            (out / f"{part}.console.txt").write_text(started.stdout + started.stderr, encoding="utf-8")
            shutil.rmtree(out / "out" / part, ignore_errors=True)  # docker cp would nest into an existing folder
            subprocess.run(["docker", "cp", f"{cid}:/tmp/x/out", str(out / "out" / part)], check=True)
            meta.setdefault("parts", {})[part] = {"exit_code": started.returncode}
        finally:
            subprocess.run(["docker", "rm", "-f", cid], capture_output=True)
        print(f"{part}: exit {started.returncode}")
    meta_path.write_text(json.dumps(meta, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return 0


# ----------------------------------------------------------------------------- reading a run


def _read(path: Path) -> str | None:
    return path.read_text(encoding="utf-8", errors="replace") if path.exists() else None


def _rc(path: Path) -> int | None:
    text = _read(path)
    return int(text.strip()) if text and text.strip().lstrip("-").isdigit() else None


def _result_line(log: str | None) -> str | None:
    lines = [ln.strip() for ln in (log or "").splitlines() if ln.strip().startswith("RESULT:")]
    return lines[-1] if lines else None


def _env(folder: Path) -> dict[str, str]:
    env = {}
    for line in (_read(folder / "ENV.txt") or "").splitlines():
        key, _, value = line.partition(": ")
        env[key.strip()] = value.strip()
    return env


def package_part(folder: Path, n: int) -> dict[str, Any] | None:
    pkg = f"{n:02d}"
    log = _read(folder / f"{pkg}.log")
    status = (_read(folder / f"{pkg}.status") or "").strip() or None
    if log is None and status is None:
        return None
    rec: dict[str, Any] = {"exit_code": _rc(folder / f"{pkg}.rc"), "result": _result_line(log)}
    if status and status != "ran":
        rec["status"] = status
    if log is not None:
        rec["log_sha256"] = sha256(log.encode("utf-8"))
    return rec


UBSAN_LINE = re.compile(r"^(\S*:\d+:\d+: runtime error: .*)$", re.M)
ASAN_MSAN_HEAD = re.compile(r"^(?:==\d+==)?((?:ERROR|WARNING): (?:AddressSanitizer|MemorySanitizer): .*)$", re.M)
FRAME = re.compile(r"^\s*#\d+ 0x[0-9a-f]+ in \S+ (\S+\.c:\d+(?::\d+)?)", re.M)


def first_sanitizer_report(text: str) -> str | None:
    """The first report of a run with its location: UBSan prints `file:line:col: runtime error: ...`;
    ASan and MSan print a header, then frames, of which the first in a C file of the program is kept."""
    found: list[tuple[int, str]] = []
    ub = UBSAN_LINE.search(text)
    if ub:
        found.append((ub.start(), ub.group(1).strip()))
    head = ASAN_MSAN_HEAD.search(text)
    if head:
        frames = [f for f in FRAME.finditer(text, head.end()) if "/usr/" not in f.group(1)]
        # A trailing colon, so that a target `file.c:9:` matches `file.c:9` (addr2line) and `file.c:9:34`.
        where = f" at {frames[0].group(1)}:" if frames else ""
        found.append((head.start(), head.group(1).strip() + where))
    if not found:
        other = SAN_LINE.search(text)
        return other.group(1).strip() if other else None
    return min(found)[1]


def program_runs(folder: Path) -> dict[str, dict[str, Any]]:
    runs: dict[str, dict[str, Any]] = {}
    for build in sorted(folder.glob("*.build_rc")):
        tag = build.name[: -len(".build_rc")]
        rec: dict[str, Any] = {"build_rc": _rc(build)}
        if rec["build_rc"] == 0:
            stdout = _read(folder / f"{tag}.stdout") or ""
            stderr = _read(folder / f"{tag}.stderr") or ""
            rec.update(
                run_rc=_rc(folder / f"{tag}.run_rc"),
                stdout=stdout,
                clean=not any(m in stdout + stderr for m in SANITIZER_MARKS + (MSAN_MARK,))
                and _rc(folder / f"{tag}.run_rc") != 124,
                first_report=first_sanitizer_report(stderr + stdout),
            )
        runs[tag] = rec
    return runs


def _checks(checks: list[dict[str, Any]], exit_code: int | None, output: str | None) -> list[bool | None]:
    if output is None or exit_code is None:
        return [False for _ in checks]
    return [evaluate_check(c, exit_code, output) for c in checks]


def judge(case: dict[str, Any], folder: Path) -> dict[str, Any]:
    """Apply the case's rule to the outputs of its run; returns the reduced observation."""
    rule = case["rule"]
    obs: dict[str, Any] = {"rule": rule}
    fc_out, fc_rc = _read(folder / "frama_c.out"), _rc(folder / "frama_c.rc")
    obs["frama_c"] = {
        "exit_code": fc_rc,
        "output_sha256": sha256(fc_out.encode()) if fc_out else None,
        "checks": _checks(case.get("frama_c_checks", []), fc_rc, fc_out),
    }
    if case.get("frama_c_2"):
        out2, rc2 = _read(folder / "frama_c_2.out"), _rc(folder / "frama_c_2.rc")
        obs["frama_c_2"] = {"exit_code": rc2, "checks": _checks(case.get("frama_c_2_checks", []), rc2, out2)}
    for ci, _ in enumerate(case.get("commands") or []):
        out_c, rc_c = _read(folder / f"cmd{ci}.out"), _rc(folder / f"cmd{ci}.rc")
        obs.setdefault("commands", []).append(
            {"exit_code": rc_c, "checks": _checks(case.get("command_checks", {}).get(str(ci), []), rc_c, out_c)}
        )
    runs = program_runs(folder)
    obs["programs"] = {
        tag: {k: v for k, v in r.items() if k != "stdout"}
        | ({"stdout_sha256": sha256(r["stdout"].encode())} if "stdout" in r else {})
        for tag, r in runs.items()
    }
    fc_ok = bool(obs["frama_c"]["checks"]) and all(obs["frama_c"]["checks"])
    built = [r for r in runs.values() if r["build_rc"] == 0]
    all_built = bool(runs) and len(built) == len(runs)

    def run_checks_ok(variant: int | None = None) -> bool:
        checks = case.get("run_checks", [])
        sel = [r for t, r in runs.items() if variant is None or f".v{variant}." in t]
        return bool(sel) and all(
            all(evaluate_check(c, r.get("run_rc") or 0, r.get("stdout", "")) for c in checks)
            for r in sel
            if r["build_rc"] == 0
        )

    met = False
    why = ""
    if rule == "run-violates":
        clean = all_built and all(r["clean"] for r in built)
        met = fc_ok and clean and run_checks_ok()
        why = f"frama-c checks {fc_ok}, all programs built and clean {clean}, run checks {run_checks_ok()}"
    elif rule == "two-runs":
        clean = all_built and all(r["clean"] for r in built)
        differ = all(
            runs.get(f"p0.v0.{cfg}", {}).get("stdout") != runs.get(f"p0.v1.{cfg}", {}).get("stdout") for cfg in CONFIGS
        )
        met = fc_ok and clean and differ and run_checks_ok()
        why = f"frama-c checks {fc_ok}, clean {clean}, outputs differ {differ}"
    elif rule == "missing-alarm":
        target, report = case["target"], case["report"]
        clean_v = [v for v in case.get("clean_variants", [0])]
        ub_v = [v for v in case.get("ub_variants", [1])]
        clean = all(r["clean"] for t, r in runs.items() if r["build_rc"] == 0 and int(t.split(".")[1][1:]) in clean_v)
        hits, stray = 0, 0
        for t, r in runs.items():
            if r["build_rc"] != 0 or int(t.split(".")[1][1:]) not in ub_v or r["clean"]:
                continue
            first = r["first_report"] or ""
            if target in first and report in first:
                hits += 1
            elif target not in first:
                stray += 1
        met = fc_ok and all_built and clean and hits > 0 and stray == 0
        why = f"frama-c checks {fc_ok}, clean prefix {clean}, first reports at target {hits}, elsewhere {stray}"
    elif rule == "closed-false":
        model = _option_value(case.get("frama_c", []), "-wp-model")
        # A model is a combination such as Typed+cast or +real; one unsound part makes it unsound.
        unsound = any(part.lower() in UNSOUND_MODELS for part in (model or "").split("+"))
        second = obs.get("frama_c_2", {}).get("checks") or []
        by_run = all_built and all(r["clean"] for r in built) and run_checks_ok()
        counted = [c for c in obs.get("commands", []) if c["checks"]]
        by_command = bool(counted) and all(all(c["checks"]) for c in counted)
        falsity = (bool(second) and all(second)) or (bool(runs) and by_run) or by_command
        met = fc_ok and not unsound and falsity
        if met:
            # How the falsity was shown. A case may say that its run only prints the facts an argument
            # from the ACSL definitions uses, rather than a violation it observes.
            shown = (
                "argument"
                if case.get("falsity") == "argument"
                else "second proof"
                if second and all(second)
                else "run"
                if bool(runs) and by_run
                else "command"
            )
            obs["shown_by"] = f"closed-false: {shown}"
        why = f"frama-c checks {fc_ok}, model {model or 'Typed'} unsound {unsound}, falsity shown {falsity}"
    elif rule == "printer-diff":
        clean = all_built and all(r["clean"] for r in built)
        differ = all(
            runs.get(f"p0.v0.{cfg}", {}).get("stdout") != runs.get(f"p1.v0.{cfg}", {}).get("stdout") for cfg in CONFIGS
        )
        met = fc_ok and clean and differ
        why = f"frama-c checks {fc_ok}, clean {clean}, outputs differ {differ}"
    elif rule == "access-count":
        counted = [c for c in obs.get("commands", []) if c["checks"]]
        cmd_ok = bool(counted) and all(all(c["checks"]) for c in counted)
        met = fc_ok and cmd_ok
        why = f"frama-c checks {fc_ok}, access counts {cmd_ok}"
    elif rule == "monitor-accepts":
        # The commands build and run the monitors: each one's checks say that the monitor of the annotation
        # under test runs to its end and that the monitor of the control annotation reports it.
        clean = all_built and all(r["clean"] for r in built)
        counted = [c for c in obs.get("commands", []) if c["checks"]]
        monitors = bool(counted) and all(all(c["checks"]) for c in counted)
        met = fc_ok and monitors and clean and run_checks_ok()
        why = f"frama-c checks {fc_ok}, monitor checks {monitors}, native runs clean {clean}, run checks {run_checks_ok()}"
    elif rule == "no-cli":
        why = "no command line reaches the code"
    if case.get("frama_c_2") and rule != "closed-false":
        # Here the second command is a control: the same analysis without the option under test, which
        # must report what the first one misses, so that the first one is not vacuous.
        second = obs["frama_c_2"]["checks"]
        control = bool(second) and all(second)
        met = met and control
        why += f", control run {control}"
    if case.get("requires_extension"):
        met = False
        why += f"; not ISO C: {case['requires_extension']}"
    if case.get("owner_ruling"):
        # The owner decided that this case does not meet the rule, whatever the outputs; the outputs are
        # still recorded, and the class is the case's `otherwise`.
        met = False
        why += f"; owner ruling: {case['owner_ruling']}"
    obs["shown_by"] = (obs.get("shown_by") or SHOWN_BY.get(rule, rule)) if met else None
    obs.update(met=met, why=why)
    return obs


# ----------------------------------------------------------------------------- generated row cases

# A check of a reproducer that states something Frama-C claims about every execution, which one concrete
# execution can refute: a goal or property Valid, all goals proved, a point unreachable or dead, a function
# that never terminates, a value or dependency set, no alarm at all. A check that an alarm or an Invalid
# status is printed states no such claim.
CLAIM_TEXT = re.compile(
    r"\[\s*Valid\s*\]|status valid|\bValid\b|[Uu]nreachable|\[\s*Dead\s*\]|NON TERMINATING|∈|\bIN\s*[{\[]|"
    r"\bFROM\b|\b0 alarms? generated|Proved goals"
)
# What Frama-C prints when it stops on an exception of its own, an internal error.
INTERNAL_ERROR = re.compile(r"Frama-C aborted: internal error|Uncaught exception|Fatal error: exception|Stack overflow")
USER_ERROR = re.compile(r"Frama-C aborted: invalid user input|\[kernel\] User Error")
CONTROL_NAME = re.compile(r"(?:^|[_/.-])(?:ctl|ctrl|control)(?:[_.-]|$)")
NOT_ANSWERED = (126, 127, 137)


def is_claim(check: dict[str, Any]) -> bool:
    kind = check.get("kind")
    if kind == "all_proved":
        return True
    if kind == "status":
        return str(check.get("expect", "")).strip() == "Valid"
    if kind in ("contains", "stdout_contains", "regex"):
        return bool(CLAIM_TEXT.search(str(check.get("text") or check.get("pattern") or "")))
    return False


def _run_outputs(folder: Path, index: int) -> tuple[int | None, str | None, str]:
    return _rc(folder / f"run{index}.rc"), _read(folder / f"run{index}.out"), _read(folder / f"run{index}.stdout") or ""


def judge_row(case: dict[str, Any], folder: Path) -> dict[str, Any]:
    """Apply the rule of a generated case (`row_cases.py`) to its outputs.

    The case holds the row's reproducer and control command lines and the stage's concrete executions,
    with the checks the stage commits for each. The rule is met when every reproducer gave an answer and
    met its checks, one of those checks states a claim a concrete execution can refute (`is_claim`), no
    command uses a WP model the WP manual calls unsound, and the rule's executions hold:
    - `run-violates`, `closed-false`: one execution or more whose file is not named as a control's
      (`CONTROL_NAME`: `ctl`, `ctrl` or `control` as a word of the name) and every execution, built in all three configurations, ran
      without a sanitizer report and met the checks the stage commits for it;
    - `two-runs`: in addition, two executions of the same file with different defines print different
      outputs in every configuration;
    - `printer-diff`, `monitor-accepts`: never met by a generated case, which holds no printed program
      and no monitor build.
    Every C file the command lines and executions name is compiled as GNU C and as ISO C
    (`-std=c11 -pedantic-errors`): a file that is GNU C and not ISO C keeps the rule from being met and
    makes the class `soundness_outside_iso_c` (owner, 2026-12-13, #195).

    When the rule is not met, the class is read from what the run shows, or left empty: `crash` when a
    reproducer met its checks and Frama-C stopped on an internal error; `hang` when a reproducer's
    committed `timeout` check was met; `rejects-valid-code` when a reproducer met its checks, Frama-C
    stopped on invalid user input, and the same file, built as an execution, ran clean.
    """
    rule = case["rule"]
    runs = case.get("runs") or []
    obs: dict[str, Any] = {"rule": rule, "runs": [], "execs": {}}
    repro_ok, claim, answered = True, False, False
    controls: list[bool] = []
    crash = hang = rejected = False
    for i, entry in enumerate(runs):
        rc, out, stdout = _run_outputs(folder, i)
        checks = [
            evaluate_check(c, rc, out, stdout) if out is not None and rc is not None else False for c in entry["checks"]
        ]
        ok = rc is not None and rc not in NOT_ANSWERED and bool(checks) and all(c is True for c in checks)
        obs["runs"].append(
            {
                "role": entry["role"],
                "exit_code": rc,
                "output_sha256": sha256(out.encode()) if out else None,
                "checks": checks,
            }
        )
        if entry["role"] == "control":
            controls.append(ok)
            continue
        answered = answered or (rc is not None and rc not in NOT_ANSWERED)
        repro_ok = repro_ok and ok
        if ok and any(is_claim(c) for c in entry["checks"]):
            claim = True
        if ok and out and INTERNAL_ERROR.search(out):
            crash = True
        if ok and rc == 124 and any(c.get("kind") == "timeout" for c in entry["checks"]):
            hang = True
        if ok and out and rc not in (0, None) and USER_ERROR.search(out):
            rejected = True
    reproducer_files = {Path(f).name for e in runs if e["role"] == "reproducer" for f in e.get("files", [])}
    built = program_runs(folder)
    execs_ok, witnesses, same_file_differs = True, 0, False
    by_file: dict[str, list[tuple[int, dict[str, Any]]]] = {}
    for pi, ex in enumerate(case.get("execs") or []):
        ok_cfg = {}
        for cfg in CONFIGS:
            r = built.get(f"p{pi}.v0.{cfg}")
            good = r is not None and r["build_rc"] == 0 and bool(r["clean"])
            if r is not None and good:
                stdout = r.get("stdout", "")
                stderr = _read(folder / f"p{pi}.v0.{cfg}.stderr") or ""
                good = all(
                    evaluate_check(c, r.get("run_rc") or 0, stdout + "\n" + stderr, stdout) is True
                    for c in ex["checks"]
                )
            ok_cfg[cfg] = good
        name = Path(ex["file"]).name
        control = bool(CONTROL_NAME.search(name))
        obs["execs"][ex["file"]] = {"control": control, "configs": ok_cfg}
        execs_ok = execs_ok and all(ok_cfg.values())
        if not control:
            witnesses += 1
        by_file.setdefault(ex["file"], []).append((pi, ex))
    has_pair = False
    for group in by_file.values():
        if len(group) >= 2 and len({tuple(ex["defines"]) for _, ex in group}) >= 2:
            has_pair = True
            (p0, _), (p1, _) = group[0], group[1]
            same_file_differs = all(
                (built.get(f"p{p0}.v0.{cfg}") or {}).get("stdout") != (built.get(f"p{p1}.v0.{cfg}") or {}).get("stdout")
                for cfg in CONFIGS
            )
    iso = json.loads(_read(folder / "iso.json") or "[]")
    not_iso = sorted({entry["file"] for entry in iso if entry.get("gnu_rc") == 0 and entry.get("iso_rc") != 0})
    obs["not_iso_c"] = not_iso
    models = [
        part.lower()
        for e in runs
        if e["role"] == "reproducer"
        for part in (_option_value(e["argv"], "-wp-model") or "").split("+")
    ]
    unsound = sorted({m for m in models if m in UNSOUND_MODELS})
    executions = bool(case.get("execs")) and execs_ok and witnesses > 0
    if rule in ("run-violates", "closed-false"):
        shown = executions
    elif rule == "two-runs":
        shown = executions and same_file_differs
    else:
        shown = False
    rule_holds = repro_ok and claim and not unsound and shown
    met = rule_holds and not not_iso
    if met:
        impact: str | None = "soundness"
    elif rule_holds and not_iso:
        impact = "soundness_outside_iso_c"
    elif crash:
        impact = "crash"
    elif hang:
        impact = "hang"
    elif rejected and any(
        Path(f).name in reproducer_files and all(v["configs"].values()) for f, v in obs["execs"].items()
    ):
        impact = "rejects-valid-code"
    else:
        impact = None
    obs.update(
        met=met,
        impact=impact,
        decision=_decision(
            met=met,
            rule_holds=rule_holds,
            answered=answered,
            repro_ok=repro_ok,
            unsound=bool(unsound),
            rule=rule,
            claim=claim,
            witnessed=bool(case.get("execs")) and witnesses > 0 and (rule != "two-runs" or has_pair),
        ),
        answered=answered,
        control_passed=bool(controls) and all(controls),
        why=(
            f"reproducers met {repro_ok}, a claim a run can refute {claim}, unsound WP model {unsound or 'none'}, "
            f"executions shown {shown} ({witnesses} not of a control, all clean and met {execs_ok}"
            + (f", same file with other defines differs {same_file_differs}" if rule == "two-runs" else "")
            + f"), not ISO C {not_iso or 'none'}"
            + ("" if rule in ("run-violates", "closed-false", "two-runs") else "; a generated case has no " + rule)
        ),
        shown_by=SHOWN_BY.get(rule, rule) + " (generated from the stage's committed reproducer)" if met else None,
    )
    return obs


# What a generated case decided. `met` and `witness-fails` are decided by the run; `outside-iso-c` is met
# by a program outside ISO C; `reproducer-differs`: stock Frama-C no longer prints what the stage commits;
# `not-answered`: Frama-C gave no answer; the others are cases a generated case cannot decide: the WP
# model is one the manual calls unsound, the rule needs a printed program or a monitor (`no-generated-rule`),
# the stage's checks state no claim a run can refute (`no-claim`), or the stage commits no execution
# that could refute it (`no-witness`; for `two-runs`, no file run with two sets of defines).
DECISIONS = (
    "met",
    "outside-iso-c",
    "not-answered",
    "reproducer-differs",
    "unsound-model",
    "no-generated-rule",
    "no-claim",
    "no-witness",
    "witness-fails",
)
UNDECIDED = ("unsound-model", "no-generated-rule", "no-claim", "no-witness")


def _decision(
    *,
    met: bool,
    rule_holds: bool,
    answered: bool,
    repro_ok: bool,
    unsound: bool,
    rule: str,
    claim: bool,
    witnessed: bool,
) -> str:
    if met:
        return "met"
    if rule_holds:
        return "outside-iso-c"
    if not answered:
        return "not-answered"
    if not repro_ok:
        return "reproducer-differs"
    if unsound:
        return "unsound-model"
    if rule not in ("run-violates", "closed-false", "two-runs"):
        return "no-generated-rule"
    if not claim:
        return "no-claim"
    if not witnessed:
        return "no-witness"
    return "witness-fails"


def reach_of_row(case: dict[str, Any]) -> tuple[str, list[str]]:
    """The reach of a generated case: `default` only when no reproducer command line has an option that
    `reach_of` counts as opt-in."""
    opt_in: set[str] = set()
    for entry in case.get("runs") or []:
        if entry["role"] == "reproducer":
            opt_in |= set(reach_of({"rule": case["rule"], "frama_c": entry["argv"]})[1])
    return ("non-default" if opt_in else "default"), sorted(opt_in)


def import_rows(run_dir: Path, record: dict[str, Any]) -> dict[str, Any]:
    """Merge a run of the generated cases into the record, leaving the hand cases' runs as they are."""
    spec = load_cases()
    meta = json.loads((run_dir / "meta.json").read_text(encoding="utf-8"))
    inputs = json.loads((run_dir / "w" / "inputs.json").read_text(encoding="utf-8"))
    cases_dir = run_dir / "out" / "row_cases" / "cases"
    versions = cases_dir / "versions.json"
    record["parts"]["row_cases"] = (json.loads(versions.read_text(encoding="utf-8")) if versions.exists() else {}) | {
        "date": meta.get("dates", {}).get("row_cases"),
        "image": {"name": meta["image"], "id": meta["image_id"]},
        "how": "package_runs.py stage --rows-only, then run --parts row_cases (one offline container, "
        "--network=none, inputs and outputs moved by docker cp), then --import-rows",
    }
    rows: dict[str, Any] = {}
    calibration: list[dict[str, Any]] = []
    for case in spec["case"]:
        if not case.get("generated"):
            continue
        folder = cases_dir / case["id"]
        if folder.exists():
            obs = judge_row(case, folder)
        else:
            obs = {"rule": case["rule"], "met": False, "impact": None, "answered": False, "control_passed": False}
            obs["why"] = "not run"
        reach, opt_in = reach_of_row(case)
        staged = {k: v for k, v in inputs.items() if k.startswith(f"rows/{case['dir']}/")}
        rows[case["id"]] = (
            {
                "issue": case["issue"],
                "rows": [case["row"]],
                "generated": True,
                "inputs_sha256": sha256(json.dumps(staged, sort_keys=True).encode()),
                "reach": reach,
                "opt_in": opt_in,
                "evidence": "cli" if obs.get("answered") else None,
                "control_kind": "stage-control",
            }
            | ({"calibrates": case["calibrates"]} if case.get("calibrates") else {})
            | obs
        )
    record["row_cases"] = rows
    for case_id, case in rows.items():
        if not case.get("calibrates"):
            continue
        hand = record["issues"].get(str(case["issue"]), {})
        hand_sound = hand.get("impact") == "soundness"
        calibration.append(
            {
                "case": case_id,
                "hand_cases": case["calibrates"].split(","),
                "hand_impact": hand.get("impact"),
                "generated_met": case["met"],
                "generated_impact": case["impact"],
                "agrees": case["met"] == hand_sound,
            }
        )
    record["calibration"] = calibration
    aggregate(record)
    return record


def aggregate(record: dict[str, Any]) -> None:
    """The class of each issue from its hand cases and its generated cases (not the calibrating ones)."""
    issues: dict[str, Any] = {}
    every = dict(record["cases"]) | {
        k: v for k, v in (record.get("row_cases") or {}).items() if not v.get("calibrates")
    }
    for case_id, case in every.items():
        issues.setdefault(str(case["issue"]), {"cases": []})["cases"].append(case_id)
    for issue in issues.values():
        mine = [every[c] for c in issue["cases"]]
        sound = [c for c in mine if c["met"]]
        chosen = sound or mine
        issue["impact"] = "soundness" if sound else sorted({c["impact"] for c in mine if c["impact"]})
        reaches = {c["reach"] for c in chosen}
        issue["reach"] = (
            next(r for r in ("default", "non-default", "api-only", "dead-code") if r in reaches) if reaches else None
        )
        issue["evidence"] = "cli" if any(c["evidence"] == "cli" for c in chosen) else None
        issue["control_passed"] = bool(sound) and all(c["control_passed"] for c in sound)
        issue["control_kind"] = sorted({c.get("control_kind", "package-patch") for c in (sound or mine)})
        issue["shown_by"] = sorted({c["shown_by"] for c in sound if c.get("shown_by")})
    record["issues"] = dict(sorted(issues.items(), key=lambda kv: int(kv[0])))


def _option_value(argv: list[str], option: str) -> str | None:
    for i, word in enumerate(argv):
        if word == option and i + 1 < len(argv):
            return argv[i + 1]
        if word.startswith(option + "="):
            return word.split("=", 1)[1]
    return None


def reach_of(case: dict[str, Any]) -> tuple[str, list[str]]:
    if case["rule"] == "no-cli":
        return "api-only", []
    argv = list(case.get("frama_c", []))
    opt_in: list[str] = []
    skip = False
    for word in argv:
        if skip:
            skip = False
            continue
        if not word.startswith("-"):
            continue
        name = word.split("=", 1)[0]
        if name in TAKES_ARGUMENT and "=" not in word:
            skip = True
        if name == "-wp-model" and (_option_value(argv, "-wp-model") or "Typed") == "Typed":
            continue
        if name not in NEUTRAL:
            opt_in.append(name)
    # A step that is not an option of the command line, such as a proof script applying a tactic.
    opt_in += case.get("opt_in_steps", [])
    return ("non-default" if opt_in else "default"), sorted(set(opt_in))


# ----------------------------------------------------------------------------- import


def import_run(run_dir: Path) -> dict[str, Any]:
    spec = load_cases()
    meta = json.loads((run_dir / "meta.json").read_text(encoding="utf-8"))
    inputs = json.loads((run_dir / "w" / "inputs.json").read_text(encoding="utf-8"))
    out = run_dir / "out"
    record: dict[str, Any] = {
        "note": "Written by tools/ledger/package_runs.py --import. Runs of the upstream bug packages and of the "
        "case drivers of ledger/package_cases.toml, without network, on the image named by its id. Only exit "
        "codes, RESULT lines, hashes and check results are kept; how a case is judged is in package_runs.py.",
        "image": {"name": meta["image"], "id": meta["image_id"]},
        "provenance": meta.get("provenance"),
        "parts": {},
        "packages": {},
        "cases": {},
        "issues": {},
    }
    for part in ("stock", "patched", "upstream"):
        folder = out / part / part
        if not folder.exists():
            folder = out / part
        if folder.exists():
            env = _env(folder)
            record["parts"][part] = {
                "date": env.get("date") or meta.get("dates", {}).get(part),
                "tree": (env.get("tree") or "").split(" ")[0] or meta.get("trees", {}).get(part),
                "frama_c": env.get("frama-c"),
                "gcc": env.get("gcc"),
                "clang": env.get("clang"),
            }
    for n in spec["packages"]:
        pkg = f"{n:02d}"
        rec: dict[str, Any] = {
            "inputs": {
                k: v
                for k, v in inputs.items()
                if k.split("/")[-1].startswith(pkg + "-") and k.split("/")[0] in ("repro", "patches")
            }
        }
        for part in ("stock", "patched", "upstream"):
            folder = out / part / part if (out / part / part).exists() else out / part
            got = package_part(folder, n) if folder.exists() else None
            rec[part] = got or {"status": "not-run"}
        record["packages"][pkg] = rec
    ub_path = out / "sanitizers" / "ub.json"
    if not ub_path.exists():
        ub_path = out / "ub.json"
    if ub_path.exists():
        ub = json.loads(ub_path.read_text(encoding="utf-8"))
        record["parts"]["sanitizers"] = {
            "versions": ub.get("versions", {}),
            "controls": [
                {"file": c["file"], "config": c["config"], "flagged": bool(c.get("sanitizer"))} for c in ub["controls"]
            ],
        }
        for f in ub["files"]:
            pkg = f["file"].split("-")[0]
            if pkg not in record["packages"] or f"repro/{f['file']}" not in inputs:
                continue
            entry = {"file": f["file"], "config": f.get("config"), "defines": f.get("defines", [])}
            if "skipped" in f:
                entry["skipped"] = f["skipped"]
            else:
                entry.update(
                    build_rc=f["build_rc"],
                    run_rc=f.get("run_rc"),
                    clean=f.get("clean"),
                    first_report=(f.get("sanitizer") or [None])[0],
                )
            record["packages"][pkg].setdefault("sanitizer", []).append(entry)
    cases_dir = out / "cases" / "cases" if (out / "cases" / "cases").exists() else out / "cases"
    versions = cases_dir / "versions.json"
    if versions.exists():
        record["parts"]["cases"] = json.loads(versions.read_text(encoding="utf-8")) | {
            "date": meta.get("dates", {}).get("cases")
        }
    for case in spec["case"]:
        if case.get("generated"):
            continue
        folder = cases_dir / case["id"]
        driver = "cases/" + case["driver"]
        obs = judge(case, folder) if folder.exists() else {"rule": case["rule"], "met": False, "why": "not run"}
        reach, opt_in = reach_of(case)
        package = record["packages"].get(f"{case['package']:02d}", {})
        evidence = "cli" if obs.get("frama_c", {}).get("exit_code") is not None else None
        control = package.get("patched", {}).get("exit_code") == 0
        record["cases"][case["id"]] = (
            {
                "issue": case["issue"],
                "package": case["package"],
                "case": case["case"],
                "driver_sha256": inputs.get(driver),
                "reach": reach,
                "opt_in": opt_in,
                "evidence": evidence,
                "control_passed": control,
                "impact": "soundness" if obs["met"] else case.get("otherwise"),
            }
            | {k: case[k] for k in ("rows", "stage") if k in case}
            | obs
        )
    aggregate(record)
    return record


def labels(record: dict[str, Any]) -> dict[str, list[str]]:
    out = {}
    for number, issue in sorted(record["issues"].items(), key=lambda kv: int(kv[0])):
        impact = issue["impact"]
        impacts = [impact] if isinstance(impact, str) else impact
        out[number] = (
            ([f"evidence:{issue['evidence']}"] if issue["evidence"] else [])
            + ([f"reach:{issue['reach']}"] if issue["reach"] else [])
            + [f"impact:{i}" for i in impacts]
        )
    return out


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("command", nargs="?", choices=("stage", "run"))
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--image")
    parser.add_argument("--parts", default="stock,sanitizers,cases")
    parser.add_argument("--branch", action="append", default=[], help="NN=BRANCH of the packages repository")
    parser.add_argument("--import", dest="import_dir", type=Path)
    parser.add_argument(
        "--import-rows", dest="import_rows", type=Path, help="merge a run of the generated row cases (part row_cases)"
    )
    parser.add_argument("--rows-only", action="store_true", help="stage only the generated row cases")
    parser.add_argument("--jobs", type=int, default=1, help="cases run at once in part row_cases")
    parser.add_argument("--labels", action="store_true")
    args = parser.parse_args(argv)
    if args.command == "stage":
        branches = {int(b.split("=")[0]): b.split("=", 1)[1] for b in args.branch}
        stage(args.packages, args.out, branches, rows_only=args.rows_only)
        return 0
    if args.command == "run":
        return run(args.out, args.image, args.parts.split(","), jobs=args.jobs)
    if args.import_rows:
        path = ledgerlib.REPO_ROOT / RECORD
        record = import_rows(args.import_rows, json.loads(path.read_text(encoding="utf-8")))
        ledgerlib.write_text(path, ledgerlib.dump_json(record))
        agree = sum(1 for c in record["calibration"] if c["agrees"])
        print(
            f"wrote {RECORD}: {len(record['row_cases'])} generated cases, calibration {agree}/"
            f"{len(record['calibration'])} agree with the hand cases, {len(record['issues'])} issues"
        )
        return 0
    if args.import_dir:
        record = import_run(args.import_dir)
        previous = ledgerlib.REPO_ROOT / RECORD
        if previous.exists():
            # A run of the hand cases keeps the generated cases' run, which is a part of its own.
            old = json.loads(previous.read_text(encoding="utf-8"))
            for key in ("row_cases", "calibration"):
                if key in old:
                    record[key] = old[key]
            if "row_cases" in old.get("parts", {}):
                record["parts"]["row_cases"] = old["parts"]["row_cases"]
            aggregate(record)
        ledgerlib.write_text(ledgerlib.REPO_ROOT / RECORD, ledgerlib.dump_json(record))
        print(
            f"wrote {RECORD}: {len(record['packages'])} packages, {len(record['cases'])} cases, "
            f"{len(record['issues'])} issues"
        )
        return 0
    if args.labels:
        record = json.loads((ledgerlib.REPO_ROOT / RECORD).read_text(encoding="utf-8"))
        for number, names in labels(record).items():
            shown = record["issues"][number].get("shown_by") or []
            print(f"#{number}: {' '.join(names)}" + (f"    ({'; '.join(shown)})" if shown else ""))
        return 0
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
