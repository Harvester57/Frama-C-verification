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


def stage(packages: Path, out: Path, branches: dict[int, str]) -> None:
    spec = load_cases()
    w = out / "w"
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
    cases = []
    for case in spec["case"]:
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
    "patched": "W=/tmp/x bash /tmp/x/run_patched.sh patched {packages}",
    "upstream": "W=/tmp/x bash /tmp/x/run_upstream.sh {packages}",
}


def run(out: Path, image: str, parts: list[str]) -> int:
    spec = load_cases()
    packages = " ".join(f"{n:02d}" for n in spec["packages"])
    image_id = subprocess.run(
        ["docker", "image", "inspect", image, "--format", "{{.Id}}"], capture_output=True, text=True, check=True
    ).stdout.strip()
    meta_path = out / "meta.json"
    meta = json.loads(meta_path.read_text(encoding="utf-8")) if meta_path.exists() else {}
    meta.update(image=image, image_id=image_id)
    (out / "out").mkdir(parents=True, exist_ok=True)
    for part in parts:
        script = SCRIPTS[part].format(packages=packages)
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
    for case_id, case in record["cases"].items():
        issue = record["issues"].setdefault(str(case["issue"]), {"cases": []})
        issue["cases"].append(case_id)
    for number, issue in record["issues"].items():
        mine = [c for c in record["cases"].values() if str(c["issue"]) == number]
        sound = [c for c in mine if c["met"]]
        chosen = sound or mine
        issue["impact"] = "soundness" if sound else sorted({c["impact"] for c in mine if c["impact"]})
        reaches = {c["reach"] for c in chosen}
        issue["reach"] = (
            next(r for r in ("default", "non-default", "api-only", "dead-code") if r in reaches) if reaches else None
        )
        issue["evidence"] = "cli" if any(c["evidence"] == "cli" for c in chosen) else None
        issue["control_passed"] = bool(sound) and all(c["control_passed"] for c in sound)
        issue["shown_by"] = sorted({c["shown_by"] for c in sound if c.get("shown_by")})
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
    parser.add_argument("--labels", action="store_true")
    args = parser.parse_args(argv)
    if args.command == "stage":
        stage(args.packages, args.out, {int(b.split("=")[0]): b.split("=", 1)[1] for b in args.branch})
        return 0
    if args.command == "run":
        return run(args.out, args.image, args.parts.split(","))
    if args.import_dir:
        record = import_run(args.import_dir)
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
