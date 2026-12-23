"""Non-TCB unit-test API exclusion gate (`ledger/non_tcb_apis.toml`).

    python tools/ledger/non_tcb.py --check
    python tools/ledger/non_tcb.py --check --repo-root <path>
    python tools/ledger/non_tcb.py --check --liveness-json <path> --wiring-json <path>

Deterministic checks:
  1. Schema and uniqueness validation of `ledger/non_tcb_apis.toml`.
  2. Every listed entry exists as a `val <function> : ...` declaration in its
     stage's extracted `.mli` file and matches its recorded signature.
  3. None of the listed non-TCB unit-test APIs appears as Class A (`A1`/`A2`)
     in committed stage ledgers (`ledger/stages/*.json`), `ledger/ratchet_baseline.json`,
     `ledger/liveness.json` (if present), or an explicitly passed `--liveness-json`.
  4. None of the listed non-TCB unit-test APIs has live call sites in
     `ledger/wiring_audit.json` (or an explicitly passed `--wiring-json`).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

import ledgerlib

CATALOG = "ledger/non_tcb_apis.toml"
CLASS_A = ("A1", "A2")
REQUIRED_FIELDS = ("stage", "module", "function", "mli", "signature", "reason")

_OCAML_TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\(\*|\*\)|[^"(*]+|[(*"]', re.S)
_VAL_START = re.compile(r"^val\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.*)$")
_DECL_BOUNDARY = re.compile(r"^(?:val|type|module|exception|external|include|open|end|class)\b")


@dataclass(frozen=True)
class NonTcbEntry:
    """One registered non-TCB unit-test or differential-witness API."""

    stage: str
    module: str
    function: str
    mli: str
    signature: str
    reason: str


def normalize_signature(sig: str) -> str:
    """Collapse internal whitespace so single-line and wrapped OCaml signatures compare equal."""
    return re.sub(r"\s+", " ", sig).strip()


def strip_ocaml_comments(src: str) -> str:
    """Remove nested OCaml `(* ... *)` comments while preserving string literals and line breaks."""
    out: list[str] = []
    depth = 0
    for match in _OCAML_TOKEN.finditer(src):
        tok = match.group(0)
        if tok == "(*":
            depth += 1
        elif tok == "*)" and depth > 0:
            depth -= 1
        elif depth == 0:
            out.append(tok)
        else:
            out.append("\n" * tok.count("\n"))
    return "".join(out)


def parse_mli_vals(src: str) -> dict[str, str]:
    """Parse top-level `val <name> : <signature>` declarations from an OCaml `.mli` source."""
    clean = strip_ocaml_comments(src)
    lines = clean.splitlines()
    vals: dict[str, str] = {}
    idx = 0
    while idx < len(lines):
        match = _VAL_START.match(lines[idx])
        if not match:
            idx += 1
            continue
        name = match.group(1)
        sig_parts = [match.group(2).strip()]
        nxt = idx + 1
        while nxt < len(lines):
            raw_line = lines[nxt]
            stripped = raw_line.strip()
            if not stripped:
                break
            if _DECL_BOUNDARY.match(raw_line):
                break
            sig_parts.append(stripped)
            nxt += 1
        vals[name] = normalize_signature(" ".join(part for part in sig_parts if part))
        idx = nxt
    return vals


def load_catalog(catalog_path: Path) -> tuple[list[NonTcbEntry], list[str]]:
    """Load `non_tcb_apis.toml` and return `(entries, schema_errors)`."""
    if not catalog_path.is_file():
        return [], [f"catalog file missing: {catalog_path.as_posix()}"]
    try:
        raw = tomllib.loads(ledgerlib.read_text(catalog_path))
    except tomllib.TOMLDecodeError as exc:
        return [], [f"invalid TOML in {catalog_path.as_posix()}: {exc}"]

    raw_entries = raw.get("api")
    if not isinstance(raw_entries, list):
        return [], [f"{catalog_path.as_posix()} must define an `[[api]]` array of tables"]

    entries: list[NonTcbEntry] = []
    errors: list[str] = []
    seen: set[tuple[str, str, str]] = set()

    for idx, item in enumerate(raw_entries):
        if not isinstance(item, dict):
            errors.append(f"api[{idx}] is not a table")
            continue
        missing = [field for field in REQUIRED_FIELDS if not str(item.get(field, "")).strip()]
        if missing:
            errors.append(f"api[{idx}] missing non-empty field(s): {', '.join(missing)}")
            continue
        entry = NonTcbEntry(
            stage=str(item["stage"]).strip(),
            module=str(item["module"]).strip(),
            function=str(item["function"]).strip(),
            mli=str(item["mli"]).strip(),
            signature=normalize_signature(str(item["signature"])),
            reason=str(item["reason"]).strip(),
        )
        key = (entry.stage, entry.module, entry.function)
        if key in seen:
            errors.append(f"duplicate catalog entry for {entry.stage} :: {entry.module}.{entry.function}")
            continue
        seen.add(key)
        entries.append(entry)

    return entries, errors


def check_catalog_symbols(repo_root: Path, entries: list[NonTcbEntry]) -> list[str]:
    """Verify every catalog entry exists as `val <function> : <signature>` in its `.mli` file."""
    errors: list[str] = []
    mli_cache: dict[Path, dict[str, str] | None] = {}

    for entry in entries:
        mli_path = repo_root / entry.mli
        if mli_path not in mli_cache:
            if not mli_path.is_file():
                mli_cache[mli_path] = None
            else:
                mli_cache[mli_path] = parse_mli_vals(ledgerlib.read_text(mli_path))
        vals = mli_cache[mli_path]
        if vals is None:
            errors.append(f"missing .mli file for {entry.module}.{entry.function}: {entry.mli}")
            continue
        if entry.function not in vals:
            errors.append(f"symbol `val {entry.function}` not found in {entry.mli} (stage {entry.stage})")
            continue
        actual_sig = vals[entry.function]
        if actual_sig != entry.signature:
            errors.append(
                f"signature mismatch for {entry.module}.{entry.function} in {entry.mli}: "
                f"catalog has `{entry.signature}`, .mli has `{actual_sig}`"
            )
    return errors


def _extract_class_a_from_payload(
    payload: dict[str, Any], default_stage: str | None = None
) -> dict[tuple[str, str], str]:
    """Extract `{(stage, operation): class}` for all Class A (`A1`/`A2`) ops from any supported liveness JSON."""
    found: dict[tuple[str, str], str] = {}

    # Format 1: ratchet_baseline.json (`class_a_operations: {stage: {op: "A1"|"A2"}}`)
    if isinstance(payload.get("class_a_operations"), dict):
        for stage, ops in payload["class_a_operations"].items():
            if not isinstance(ops, dict):
                continue
            for op, cls in ops.items():
                if cls in CLASS_A:
                    found[(str(stage), str(op))] = str(cls)

    # Format 2: liveness.build() (`by_stage: {stage: {"operations": {op: {"class": "A1"}}}}`)
    if isinstance(payload.get("by_stage"), dict):
        for stage, stage_info in payload["by_stage"].items():
            if not isinstance(stage_info, dict):
                continue
            ops = stage_info.get("operations", {})
            if isinstance(ops, dict):
                for op, info in ops.items():
                    cls = info.get("class") if isinstance(info, dict) else info
                    if cls in CLASS_A:
                        found[(str(stage), str(op))] = str(cls)

    # Format 3: stage ledger JSON (`dir` + `operations.liveness.operations`)
    ops_section = payload.get("operations")
    if isinstance(ops_section, dict):
        stage_name = str(payload.get("dir") or payload.get("stage") or default_stage or "")
        live_ops = (
            ops_section.get("liveness", {}).get("operations") if isinstance(ops_section.get("liveness"), dict) else None
        )
        if isinstance(live_ops, dict) and stage_name:
            for op, info in live_ops.items():
                cls = info.get("class") if isinstance(info, dict) else info
                if cls in CLASS_A:
                    found[(stage_name, str(op))] = str(cls)
        elif stage_name and not isinstance(ops_section.get("liveness"), dict):
            # Format 4: single-stage liveness dict (`{"stage": ..., "operations": {op: {"class": ...}}}`)
            for op, info in ops_section.items():
                if isinstance(info, dict) and info.get("class") in CLASS_A:
                    found[(stage_name, str(op))] = str(info["class"])

    # Format 5: `stages: {stage: {"operations": {op: {"class": ...}}}}` or `{stage: {op: "A1"}}`
    if isinstance(payload.get("stages"), dict):
        for stage, stage_info in payload["stages"].items():
            if not isinstance(stage_info, dict):
                continue
            raw_inner = stage_info.get("operations")
            inner_ops = raw_inner if isinstance(raw_inner, dict) else stage_info
            for op, info in inner_ops.items():
                cls = info.get("class") if isinstance(info, dict) else info
                if cls in CLASS_A:
                    found[(str(stage), str(op))] = str(cls)

    return found


def check_liveness_violations(
    repo_root: Path,
    entries: list[NonTcbEntry],
    liveness_json: Path | None = None,
) -> tuple[list[str], list[str]]:
    """Check liveness sources for Class A promotions of non-TCB APIs.

    Returns `(violations, sources_checked)`.
    """
    banned_by_stage_fn: dict[tuple[str, str], NonTcbEntry] = {(e.stage, e.function): e for e in entries}
    sources: list[tuple[str, Path, str | None]] = []

    if liveness_json is not None:
        if not liveness_json.is_file():
            return [f"liveness JSON not found: {liveness_json.as_posix()}"], []
        sources.append((liveness_json.as_posix(), liveness_json, None))
    else:
        monolithic = repo_root / "ledger" / "liveness.json"
        if monolithic.is_file():
            sources.append(("ledger/liveness.json", monolithic, None))
        stages_dir = repo_root / "ledger" / "stages"
        if stages_dir.is_dir():
            for stage_file in sorted(stages_dir.glob("*.json")):
                sources.append((stage_file.relative_to(repo_root).as_posix(), stage_file, stage_file.stem))
        baseline = repo_root / "ledger" / "ratchet_baseline.json"
        if baseline.is_file():
            sources.append(("ledger/ratchet_baseline.json", baseline, None))

    violations: list[str] = []
    checked: list[str] = []
    for label, path, default_stage in sources:
        checked.append(label)
        try:
            payload = json.loads(ledgerlib.read_text(path))
        except json.JSONDecodeError as exc:
            violations.append(f"invalid JSON in {label}: {exc}")
            continue
        if not isinstance(payload, dict):
            violations.append(f"unexpected top-level JSON type in {label}: expected object")
            continue
        class_a_ops = _extract_class_a_from_payload(payload, default_stage=default_stage)
        for (stage, op), cls in sorted(class_a_ops.items()):
            entry = banned_by_stage_fn.get((stage, op))
            if entry is not None:
                violations.append(
                    f"non-TCB unit-test API promoted to Class {cls} in {label}: "
                    f"{entry.stage} :: {entry.module}.{entry.function} ({entry.reason})"
                )
    return violations, checked


def check_wiring_violations(
    repo_root: Path,
    entries: list[NonTcbEntry],
    wiring_json: Path | None = None,
) -> tuple[list[str], list[str]]:
    """Check wiring audit JSON for live call sites targeting any non-TCB unit-test API."""
    if wiring_json is not None:
        if not wiring_json.is_file():
            return [f"wiring JSON not found: {wiring_json.as_posix()}"], []
        target_path = wiring_json
        label = wiring_json.as_posix()
    else:
        default_path = repo_root / "ledger" / "wiring_audit.json"
        if not default_path.is_file():
            return [], []
        target_path = default_path
        label = "ledger/wiring_audit.json"

    try:
        payload = json.loads(ledgerlib.read_text(target_path))
    except json.JSONDecodeError as exc:
        return [f"invalid JSON in {label}: {exc}"], [label]
    if not isinstance(payload, dict):
        return [f"unexpected top-level JSON type in {label}: expected object"], [label]

    banned_by_mod_fn: dict[tuple[str, str], NonTcbEntry] = {(e.module.lower(), e.function): e for e in entries}
    violations: list[str] = []

    for func in payload.get("functions", []):
        if not isinstance(func, dict):
            continue
        mod = str(func.get("module", "")).strip()
        fn_name = str(func.get("function", "")).strip()
        if not mod or not fn_name:
            callee = str(func.get("callee", "")).strip()
            parts = callee.split(".")
            if len(parts) >= 2:
                mod = mod or parts[-2]
                fn_name = fn_name or parts[-1]
        entry = banned_by_mod_fn.get((mod.lower(), fn_name))
        if entry is None:
            continue
        call_sites = int(func.get("call_sites", 0))
        not_live = int(func.get("not_live_applications", 0))
        every_not_live = bool(func.get("every_site_flagged_not_live", False))
        if call_sites > 0 and not every_not_live and call_sites > not_live:
            callers = [
                str(c.get("file", "?")) + ":" + str(c.get("value", "?"))
                for c in func.get("callers", [])
                if isinstance(c, dict)
            ]
            caller_desc = f" via {', '.join(callers)}" if callers else ""
            violations.append(
                f"non-TCB unit-test API has live wiring call site(s) in {label}: "
                f"{entry.stage} :: {entry.module}.{entry.function} "
                f"(call_sites={call_sites}, not_live={not_live}){caller_desc}"
            )
    return violations, [label]


def run_check(
    repo_root: Path,
    catalog_path: Path | None = None,
    liveness_json: Path | None = None,
    wiring_json: Path | None = None,
) -> dict[str, Any]:
    """Run all non-TCB unit-test API checks and return a structured verdict."""
    resolved_catalog = catalog_path if catalog_path is not None else repo_root / CATALOG
    entries, schema_errors = load_catalog(resolved_catalog)
    symbol_errors = check_catalog_symbols(repo_root, entries) if entries else []
    liveness_errors, liveness_sources = check_liveness_violations(repo_root, entries, liveness_json=liveness_json)
    wiring_errors, wiring_sources = check_wiring_violations(repo_root, entries, wiring_json=wiring_json)
    all_errors = [*schema_errors, *symbol_errors, *liveness_errors, *wiring_errors]
    return {
        "passed": not all_errors,
        "catalog": resolved_catalog.as_posix(),
        "entries_checked": len(entries),
        "liveness_sources_checked": liveness_sources,
        "wiring_sources_checked": wiring_sources,
        "schema_errors": schema_errors,
        "symbol_errors": symbol_errors,
        "liveness_violations": liveness_errors,
        "wiring_violations": wiring_errors,
        "errors": all_errors,
        "entries": [asdict(entry) for entry in entries],
    }


def _format_report(verdict: dict[str, Any]) -> str:
    lines = [
        f"non-tcb check: {'PASS' if verdict['passed'] else 'FAIL'} "
        f"({verdict['entries_checked']} cataloged APIs, "
        f"{len(verdict['liveness_sources_checked'])} liveness source(s), "
        f"{len(verdict['wiring_sources_checked'])} wiring source(s))"
    ]
    for err in verdict["errors"]:
        lines.append(f"  ERROR: {err}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate ledger/non_tcb_apis.toml and forbid Class A promotion of non-TCB APIs."
    )
    parser.add_argument(
        "--check", action="store_true", help="Run all non-TCB catalog, .mli symbol, liveness, and wiring checks."
    )
    parser.add_argument("--repo-root", type=Path, default=ledgerlib.REPO_ROOT, help="Repository root directory.")
    parser.add_argument(
        "--catalog",
        type=Path,
        default=None,
        help="Path to non_tcb_apis.toml (defaults to <repo-root>/ledger/non_tcb_apis.toml).",
    )
    parser.add_argument(
        "--liveness-json",
        type=Path,
        default=None,
        help="Explicit liveness JSON file to check instead of committed ledger files.",
    )
    parser.add_argument("--wiring-json", type=Path, default=None, help="Explicit wiring audit JSON file to check.")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit the structured verdict as JSON.")
    args = parser.parse_args(argv)

    if not args.check:
        parser.error("specify --check")

    verdict = run_check(
        repo_root=args.repo_root.resolve(),
        catalog_path=args.catalog.resolve() if args.catalog is not None else None,
        liveness_json=args.liveness_json.resolve() if args.liveness_json is not None else None,
        wiring_json=args.wiring_json.resolve() if args.wiring_json is not None else None,
    )
    if args.as_json:
        print(json.dumps(verdict, indent=2, sort_keys=True))
    else:
        print(_format_report(verdict))
    return 0 if verdict["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
