#!/usr/bin/env python3
"""Positive witnesses: do the premises of a statement hold together somewhere? (Phase 5, step 3)

    python tools/specreview/positive.py run <stage> --image <Track B image> [--jobs 4] [--out FILE] [--log FILE]
    python tools/specreview/positive.py --check

A statement `forall x, H x -> C x` is proved whatever `H` is, and says nothing when no `x` makes `H`
hold. For each top-level statement of a stage (a statement that `Print Assumptions` is run on in its
`Extract.v`, chosen by the stage's `top_level` rule in tools/specreview/positive.toml), one generated
file, compiled in an offline container where the stage is built,

  1. reads the statement's premises off its text with `sat_of` (tools/specreview/sat/SpecSat.v):
     `exists x, H x /\\ True`, the conclusion replaced by `True`, and
  2. states that proposition as an `Example` and proves it with `sat_solve`, which searches values of
     the stage's pools (tools/specreview/sat/<Pool>.v, values of the stage's differential harness) and
     closes each premise by computation. The kernel checks the values it found.

Each row also lists the types of the statement's variables for which no pool gives values
(`types_without_values`): what a search that found nothing lacked.

What a statement gets:

  found        the Example compiled: the premises hold together at the values found
  no premise   the statement has no premise: there is nothing to satisfy
  not found    the search ended without values; this proves nothing either way
  unsupported  the premises could not be read off the statement
  timeout      the file was cut by its time limit
  error        the file did not end as one of the above

The statements are named as `Extract.v` spells them, and the generated file opens with the lines of
`Extract.v` before its first `Print Assumptions`, so a name resolves as it does there. The report is
ledger/review/positive/<stage>.json. The rule that chose its statements is stated in it.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import time
import tomllib
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ledger"))
sys.path.insert(0, str(HERE))
import ledgerlib  # noqa: E402
import mutate  # noqa: E402

OUTPUT_DIR = "ledger/review/positive"
CONFIG = "tools/specreview/positive.toml"
SAT_DIR = "tools/specreview/sat"
GENERIC = "SpecSat.v"
OUTCOMES = ("found", "no premise", "not found", "unsupported", "timeout", "error")
# The statements the exit gate counts, by the stage's `top_level` rule.
TOP_LEVEL = {
    "sound": "audited by `Print Assumptions` in the stage's Extract.v, with `sound` in its name",
    "audited": "audited by `Print Assumptions` in the stage's Extract.v",
}
_PRINT = re.compile(r"^\s*Print\s+Assumptions\s+([A-Za-z_][\w'.]*)\s*\.", re.MULTILINE)
_EXTRACTION = re.compile(r"^\s*(?:Recursive\s+)?Extraction\b", re.MULTILINE)
_MARK = re.compile(r"SPECREVIEW-BEGIN positive (\S+) (\d+)(?:%nat)? SPECREVIEW-END")
_NOVALUES = re.compile(r"SPECREVIEW-NOVALUES (.+?) SPECREVIEW-END")


def load_config(root: Path) -> dict[str, Any]:
    return tomllib.loads(ledgerlib.read_text(root / CONFIG))


def rules_of(root: Path, stage: str) -> dict[str, Any]:
    rules = load_config(root).get("stages", {}).get(stage)
    if rules is None:
        raise SystemExit(f"{stage} has no rules in {CONFIG}")
    if rules.get("top_level", "sound") not in TOP_LEVEL:
        raise SystemExit(f"{stage}: top_level is one of {sorted(TOP_LEVEL)}")
    return dict(rules)


def pools_of(rules: dict[str, Any]) -> list[str]:
    """The stage's files under tools/specreview/sat/, in the order they are compiled and imported."""
    pool = rules.get("pool", [])
    return [pool] if isinstance(pool, str) else list(pool)


def extract_header_and_names(root: Path, stage: str) -> tuple[str, list[str]]:
    """The lines of Extract.v before its first `Print Assumptions`, and the names it is run on, in order."""
    text = ledgerlib.read_text(root / stage / "rocq" / "Extract.v")
    first = _PRINT.search(text)
    if first is None:
        raise SystemExit(f"{stage}/rocq/Extract.v runs `Print Assumptions` on nothing")
    header = text[: first.start()]
    if _EXTRACTION.search(ledgerlib.strip_comments(header)):
        raise SystemExit(f"{stage}/rocq/Extract.v extracts before its first `Print Assumptions`")
    names: list[str] = []
    for name in _PRINT.findall(text):
        if name not in names:
            names.append(name)
    return header, names


def is_top_level(name: str, rules: dict[str, Any]) -> bool:
    if rules.get("top_level", "sound") == "audited":
        return True
    return "sound" in name.rsplit(".", 1)[-1].lower()


def source_of(header: str, pools: list[str], name: str) -> str:
    imports = " ".join(["SpecSat", *pools])
    statement = f"(let T := type of @{name} in let P := sat_of T in exact P)"
    return "\n".join(
        [
            header.rstrip(),
            f"From SpecGrid Require Import {imports}.",
            "Goal Logic.True.",
            f"  (let T := type of @{name} in let n := sat_count T in let m := eval vm_compute in n in",
            f'   idtac "SPECREVIEW-BEGIN positive {name}" m "SPECREVIEW-END"; try sat_missing T).',
            "Abort.",
            f"Example specreview_premises_hold : ltac:{statement}.",
            'Proof. idtac "SPECREVIEW-STATED". sat_solve. Qed.',
            "",
        ]
    )


def read_result(name: str, log: str, code: int, seconds: int) -> dict[str, Any]:
    flat = mutate.squeeze(log)
    mark = _MARK.search(flat)
    if mark is None or mark.group(1) != name:
        return {"outcome": "unsupported" if code not in (124, 137) else "timeout", "seconds": seconds}
    premises = int(mark.group(2))
    missing = {"types_without_values": sorted(set(_NOVALUES.findall(flat)))}
    if code == 0:
        outcome = "found" if premises else "no premise"
        return {"outcome": outcome, "premises": premises, "seconds": seconds}
    if code in (124, 137):
        return {"outcome": "timeout", "premises": premises, "seconds": seconds} | missing
    # Rocq ends with 1 on an error, here the search giving up; any other code is a crash (an allocation
    # failure ends with 134), which is not a search that found nothing.
    if code == 1 and "SPECREVIEW-STATED" in flat:
        return {"outcome": "not found", "premises": premises, "seconds": seconds} | missing
    return {"outcome": "error", "premises": premises, "detail": flat[-300:], "seconds": seconds} | missing


def totals_of(rows: list[dict[str, Any]]) -> dict[str, Any]:
    def count(of: list[dict[str, Any]]) -> dict[str, int]:
        return {outcome: sum(r["outcome"] == outcome for r in of) for outcome in OUTCOMES}

    top = [r for r in rows if r["top_level"]]
    return {
        "statements": len(rows),
        "by_outcome": count(rows),
        "top_level": len(top),
        "top_level_by_outcome": count(top),
        "top_level_with_premises_and_no_witness": sorted(
            r["statement"] for r in top if r["outcome"] not in ("found", "no premise")
        ),
        # For the statements with no witness: the types no pool gives values of, by how many lack them.
        "types_without_values": dict(
            sorted(
                Counter(t for r in top for t in r.get("types_without_values", [])).items(),
                key=lambda item: (-item[1], item[0]),
            )
        ),
    }


def tool_digests(root: Path, stage: str, rules: dict[str, Any]) -> dict[str, str]:
    files = ["tools/specreview/positive.py", f"{SAT_DIR}/{GENERIC}"]
    files += [f"{SAT_DIR}/{pool}.v" for pool in pools_of(rules)]
    digests = {rel: hashlib.sha256((root / rel).read_bytes().replace(b"\r\n", b"\n")).hexdigest() for rel in files}
    digests[f"{CONFIG}#stages.{stage}"] = hashlib.sha256(
        json.dumps(rules, sort_keys=True, ensure_ascii=True).encode()
    ).hexdigest()
    return digests


def source_digest(root: Path, stage: str) -> str:
    return mutate.digest_of(root, mutate.stage_files(root, stage))


def build_siblings(root: Path, container: mutate.Container, timeout_seconds: int) -> tuple[int, str]:
    """Build every module of the theories the stage depends on, not only those the stage reads: a pool
    may import a module of a sibling stage (cvalue's pools use offsetmap's) that the stage never needs."""
    targets = " ".join(
        f"{sibling}/{Path(rel).stem}.vo"
        for sibling in container.siblings
        for rel in ledgerlib.tracked_files(root, f"{sibling}/rocq/*.v")
        if Path(rel).name != "Extract.v"
    )
    if not targets:
        return 0, ""
    script = (
        f"cd {mutate.WORKSPACE} && timeout --kill-after=10 {timeout_seconds} dune build -j {container.jobs} "
        f"{targets} > /tmp/build-siblings.log 2>&1; code=$?; tail -c 3000 /tmp/build-siblings.log; exit $code"
    )
    done = container.exec(script, timeout=timeout_seconds + 120)
    return done.returncode, mutate.text_of(done)


def run(root: Path, stage_name: str, args: argparse.Namespace) -> int:
    rules = rules_of(root, stage_name)
    stage = mutate.Stage(root, stage_name, mutate.load_config(root))
    image_id = mutate.text_of(mutate.sh(["docker", "image", "inspect", "-f", "{{.Id}}", args.image])).strip()
    if not image_id.startswith("sha256:"):
        raise SystemExit(f"image {args.image} not found locally")
    tool_at_start = tool_digests(root, stage_name, rules)
    sources_at_start = source_digest(root, stage_name)
    if mutate.uncommitted_tool_files(root) and not args.out:
        raise SystemExit("a report in the ledger is made by the committed tool: commit tools/specreview first")
    header, audited = extract_header_and_names(root, stage_name)
    names = [n for n in audited if is_top_level(n, rules)]
    if args.only:
        names = [n for n in names if n in args.only.split(",")]
    progress = mutate.Progress(args.log)
    progress.say(f"{stage_name}: {len(names)} statements, image {args.image} ({image_id[:19]}), {args.jobs} jobs")
    began = time.perf_counter()
    container = mutate.Container(f"specreview-pos-{stage_name}", args.image, root, stage, args.jobs)
    rows: list[dict[str, Any]] = []
    try:
        container.start()
        code, log, seconds = container.build(args.baseline_timeout)
        if code != 0:
            raise SystemExit(f"the stage does not build in {container.name} (exit {code}):\n{log[-1500:]}")
        progress.say(f"stage built in {seconds} s")
        code, log = build_siblings(root, container, args.baseline_timeout)
        if code != 0:
            raise SystemExit(f"the theories the stage depends on do not build in {container.name}:\n{log[-1500:]}")
        container.exec(f"rm -rf {mutate.GRID_WORKSPACE} && mkdir -p {mutate.GRID_WORKSPACE}", root=True)
        container.exec(f"chmod 777 {mutate.GRID_WORKSPACE}", root=True)
        for name in [GENERIC, *[f"{pool}.v" for pool in pools_of(rules)]]:
            source = ledgerlib.read_text(root / SAT_DIR / name)
            code, log, _ = mutate.run_generated(container, {name: source}, "rocq compile", 600, 1)[name]
            if code != 0:
                raise SystemExit(f"{name} does not compile in {args.image}:\n{log[-1500:]}")
        progress.say("SpecSat and the pool compiled")
        files = {f"P_{k:04d}.v": name for k, name in enumerate(names)}
        done = mutate.run_generated(
            container,
            {file: source_of(header, pools_of(rules), name) for file, name in files.items()},
            "rocq compile",
            args.timeout,
            args.jobs,
        )
        for file, name in files.items():
            code, log, spent = done[file]
            row = {"statement": name, "top_level": is_top_level(name, rules)}
            row |= read_result(name, log, code, spent)
            if row["outcome"] in ("error", "unsupported"):
                progress.say(f"{name}: {row['outcome']} | {mutate.squeeze(log)[-300:]}")
            rows.append(row)
    finally:
        container.remove()
        progress.say("container removed")
        progress.close()
    report = {
        "schema_version": 1,
        "note": "Generated by tools/specreview/positive.py run. A `not found` proves nothing either way.",
        "stage": stage_name,
        "partial": bool(args.only),
        "source_digest": sources_at_start,
        "tool": tool_at_start,
        "image": {"name": args.image, "id": image_id},
        "pools": pools_of(rules),
        "values_from": rules.get("values_from", ""),
        "top_level_rule": TOP_LEVEL[rules.get("top_level", "sound")],
        "audited_statements": len(audited),
        "what_is_searched": "values at which every premise of the statement holds; the conclusion is not evaluated",
        "run": {"date": time.strftime("%Y-%m-%d"), "jobs": args.jobs, "timeout_seconds": args.timeout},
        "seconds": round(time.perf_counter() - began, 1),
        "totals": totals_of(rows),
        "statements": rows,
    }
    problems = []
    if tool_digests(root, stage_name, rules_of(root, stage_name)) != tool_at_start:
        problems.append("the tool or its rules changed while the run was going")
    if source_digest(root, stage_name) != sources_at_start:
        problems.append("the stage's sources changed while the run was going")
    if args.only and not args.out:
        problems.append("a partial run is not written to the ledger: pass --out FILE")
    if not args.out and mutate.uncommitted_tool_files(root):
        problems.append("the tool's files differ from the committed ones")
    if problems and not args.out:
        for problem in problems:
            print("not written:", problem)
        return 2
    out = Path(args.out) if args.out else root / OUTPUT_DIR / f"{stage_name}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    ledgerlib.write_text(out, ledgerlib.dump_json(report))
    print(f"wrote {out}: {ledgerlib.dump_json(report['totals']['by_outcome'])}")
    return 0


def check(root: Path) -> int:
    failures = []
    directory = root / OUTPUT_DIR
    reports = sorted(directory.glob("*.json")) if directory.exists() else []
    for path in reports:
        report = json.loads(ledgerlib.read_text(path))
        stage = report["stage"]
        rules = load_config(root).get("stages", {}).get(stage)
        if rules is None:
            failures.append(f"{path.name}: the stage has no rules in {CONFIG}")
            continue
        if report.get("partial"):
            failures.append(f"{path.name}: a partial run")
        if report.get("source_digest") != source_digest(root, stage):
            failures.append(f"{path.name}: the sources of the stage changed; run the search again")
        if report.get("tool") != tool_digests(root, stage, dict(rules)):
            failures.append(f"{path.name}: made with other versions of the tool's files; run the search again")
        if report.get("totals") != totals_of(report["statements"]):
            failures.append(f"{path.name}: totals do not follow from the statements")
        _, audited = extract_header_and_names(root, stage)
        if [r["statement"] for r in report["statements"]] != [n for n in audited if is_top_level(n, dict(rules))]:
            failures.append(f"{path.name}: its statements are not the top-level statements of the stage")
    for failure in failures:
        print(failure)
    if failures:
        return 1
    print(f"positive witnesses: the committed reports are current: {len(reports)}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    sub = parser.add_subparsers(dest="command")
    run_parser = sub.add_parser("run")
    run_parser.add_argument("stage")
    run_parser.add_argument("--image", required=True)
    run_parser.add_argument("--jobs", type=int, default=4)
    run_parser.add_argument("--timeout", type=int, default=60, help="seconds for one generated file")
    run_parser.add_argument("--baseline-timeout", type=int, default=1500)
    run_parser.add_argument("--only", help="comma-separated statement names, as Extract.v spells them")
    run_parser.add_argument("--out")
    run_parser.add_argument("--log")
    args = parser.parse_args()
    root = ledgerlib.REPO_ROOT
    if args.check:
        return check(root)
    if args.command == "run":
        return run(root, args.stage, args)
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
