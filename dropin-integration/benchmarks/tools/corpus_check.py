#!/usr/bin/env python3
"""Helpers for verify_corpus.sh.

Subcommands:
  ids MANIFEST                       print the program ids, one per line
  field MANIFEST ID KEY              print a manifest field (lists: one per line)
  oracle MANIFEST ID STDOUT          check the ORACLE lines of a run against
                                     the manifest; print "name value" lines
  eva MANIFEST ID LOG ORACLES RC SECONDS OUT
                                     check one Frama-C/Eva log, write a JSON
                                     record to OUT, exit 1 on failure
  assemble MANIFEST RESULTS_DIR OUT full|partial [ID...]
                                     merge the per-program records into
                                     ground_truth.json, exit 1 on failure
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ELEM = chr(0x2208)  # the "element of" sign Eva prints in its states

ENTRY_RE = re.compile(r"^\s+([A-Za-z_][A-Za-z0-9_]*)\s+" + ELEM + r"\s+(.*?)\s*$")
INTERVAL_RE = re.compile(
    r"^\[(--|-?\d+)\.\.(--|-?\d+)\](?:,(-?\d+)%(\d+))?$"
)
COVERAGE_RE = re.compile(r"^COVERAGE (\S+) (\d+) (\d+)$")
FUNCS_RE = re.compile(r"(\d+) functions? analyzed \(out of (\d+)\)")
STMTS_RE = re.compile(r"(\d+) statements? reached \(out of (\d+)\)")
ERRORS_RE = re.compile(r"by the (Eva analyzer|Frama-C kernel):\s+(\d+) errors?")
ASSERT_RE = re.compile(
    r"Assertions\s+(\d+) valid\s+(\d+) unknown\s+(\d+) invalid\s+(\d+) total"
)
ORACLE_RE = re.compile(r"^ORACLE ([A-Za-z_][A-Za-z0-9_]*) (-?\d+)$")


def load_manifest(path: str) -> dict[str, dict]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    return {p["id"]: p for p in data["programs"]}


def contains(value: str, n: int) -> bool:
    """Whether Eva's printed abstract integer value contains n."""
    v = value.strip()
    if v == "[--..--]":
        return True
    if v.startswith("{") and v.endswith("}"):
        elems = [e.strip() for e in v[1:-1].split(";") if e.strip()]
        return any(int(e) == n for e in elems)
    m = INTERVAL_RE.match(v)
    if m:
        lo, hi, rem, mod = m.groups()
        if lo != "--" and n < int(lo):
            return False
        if hi != "--" and n > int(hi):
            return False
        if mod is not None and int(mod) > 0:
            return (n - int(rem)) % int(mod) == 0
        return True
    raise ValueError(f"unparsed Eva value: {value!r}")


def final_states(log: str, func: str) -> dict[str, str]:
    states: dict[str, str] = {}
    lines = log.splitlines()
    header = f"[eva:final-states] Values at end of function {func}:"
    inside = False
    for line in lines:
        if line.startswith("["):
            inside = line.strip() == header
            continue
        if inside:
            m = ENTRY_RE.match(line)
            if m:
                states[m.group(1)] = m.group(2)
    return states


def parse_oracles(text: str) -> list[tuple[str, int]]:
    out = []
    for line in text.splitlines():
        m = ORACLE_RE.match(line)
        if not m:
            raise ValueError(f"unexpected stdout line: {line!r}")
        out.append((m.group(1), int(m.group(2))))
    return out


def cmd_ids(manifest: str) -> int:
    for pid in load_manifest(manifest):
        print(pid)
    return 0


def cmd_field(manifest: str, pid: str, key: str) -> int:
    val = load_manifest(manifest)[pid][key]
    if isinstance(val, list):
        for item in val:
            print(item)
    else:
        print(val)
    return 0


def cmd_oracle(manifest: str, pid: str, stdout_path: str) -> int:
    prog = load_manifest(manifest)[pid]
    try:
        oracles = parse_oracles(Path(stdout_path).read_text(encoding="utf-8"))
    except ValueError as exc:
        print(f"{pid}: {exc}", file=sys.stderr)
        return 1
    names = [n for n, _ in oracles]
    if names != prog["oracle_globals"]:
        print(f"{pid}: ORACLE names {names} != manifest {prog['oracle_globals']}",
              file=sys.stderr)
        return 1
    for n, v in oracles:
        print(n, v)
    return 0


def cmd_eva(manifest: str, pid: str, log_path: str, oracle_path: str,
            rc: str, seconds: str, out: str) -> int:
    prog = load_manifest(manifest)[pid]
    log = Path(log_path).read_text(encoding="utf-8", errors="replace")
    oracles = [(ln.split()[0], int(ln.split()[1]))
               for ln in Path(oracle_path).read_text().splitlines() if ln.strip()]
    failures: list[str] = []
    if int(rc) != 0:
        failures.append(f"frama-c exit status {rc}")
    for m in ERRORS_RE.finditer(log):
        if int(m.group(2)) != 0:
            failures.append(f"{m.group(1)} reported {m.group(2)} error(s)")
    if re.search(r"^\[kernel\].*(User Error|aborted|Failure)", log, re.M):
        failures.append("Frama-C aborted")

    coverage = {}
    for line in log.splitlines():
        m = COVERAGE_RE.match(line)
        if m:
            coverage[m.group(1)] = (int(m.group(2)), int(m.group(3)))
    main_cov = coverage.get("main")
    if main_cov is None:
        failures.append("no coverage line for main")
    elif main_cov[0] != main_cov[1]:
        failures.append(f"main coverage {main_cov[0]}/{main_cov[1]}")
    fm = FUNCS_RE.search(log)
    sm = STMTS_RE.search(log)
    if not fm or fm.group(1) != fm.group(2):
        failures.append("not every function analyzed: "
                        + (fm.group(0) if fm else "no summary"))
    if not sm or sm.group(1) != sm.group(2):
        failures.append("not every statement reached: "
                        + (sm.group(0) if sm else "no summary"))
    am = ASSERT_RE.search(log)
    assertions = None
    if am:
        assertions = {"valid": int(am.group(1)), "unknown": int(am.group(2)),
                      "invalid": int(am.group(3)), "total": int(am.group(4))}
        if assertions["invalid"] != 0:
            failures.append(f"{assertions['invalid']} assertion(s) invalid")
    else:
        failures.append("no assertion summary")

    states = final_states(log, "main")
    containment = {}
    for name, value in oracles:
        if name not in states:
            failures.append(f"oracle {name} missing from Eva final state of main")
            containment[name] = {"concrete": value, "eva": None, "contained": False}
            continue
        try:
            ok = contains(states[name], value)
        except ValueError as exc:
            failures.append(str(exc))
            ok = False
        if not ok:
            failures.append(f"oracle {name}={value} not in Eva value {states[name]}")
        containment[name] = {"concrete": value, "eva": states[name], "contained": ok}

    record = {
        "eva_args": prog["eva_args"],
        "eva_exit_status": int(rc),
        "eva_seconds": round(float(seconds), 2),
        "main_coverage": ({"reached": main_cov[0], "total": main_cov[1]}
                          if main_cov else None),
        "summary_functions": fm.group(0) if fm else None,
        "summary_statements": sm.group(0) if sm else None,
        "assertions_cvalue": assertions,
        "oracle_containment": containment,
        "eva_failures": failures,
    }
    Path(out).write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    for f in failures:
        print(f"{pid}: {f}", file=sys.stderr)
    return 1 if failures else 0


def cmd_assemble(manifest: str, results_dir: str, out: str, mode: str,
                 *ids: str) -> int:
    progs = load_manifest(manifest)
    gt: dict[str, object] = {}
    all_ok = True
    for pid in (ids if mode == "partial" else progs):
        rdir = Path(results_dir) / pid
        if not (rdir / "native.json").exists():
            all_ok = False
            gt[pid] = {"passed": False, "error": "not run"}
            continue
        native = json.loads((rdir / "native.json").read_text())
        eva_path = rdir / "eva.json"
        eva = json.loads(eva_path.read_text()) if eva_path.exists() else None
        ok = (native["four_way_agreement"] and native["sanitizer_clean"]
              and eva is not None and not eva["eva_failures"])
        all_ok = all_ok and ok
        gt[pid] = {"file": progs[pid]["file"], "passed": ok, **native,
                   "eva_cvalue": eva}
    doc = {"eva_domains": "cvalue", "programs_verified": len(gt),
           "all_passed": all_ok, "programs": gt}
    Path(out).write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    return 0 if all_ok else 1


def main(argv: list[str]) -> int:
    cmds = {"ids": cmd_ids, "field": cmd_field, "oracle": cmd_oracle,
            "eva": cmd_eva, "assemble": cmd_assemble}
    if len(argv) < 2 or argv[1] not in cmds:
        print(__doc__, file=sys.stderr)
        return 2
    return cmds[argv[1]](*argv[2:])


if __name__ == "__main__":
    sys.exit(main(sys.argv))
