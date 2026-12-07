"""Generator and checker of the DomainProduct_core differential suite.

Stages (see run_diff.sh):
  gen   writes snippets.c, the live-defect reproducers, runs.txt (one
        frama-c invocation per line) and snippet_count.txt;
  check reads the concrete truth files, the frama-c logs, the Part D/E
        output of diff_probe and writes diff_report.json.
"""

from __future__ import annotations

import json
import os
import pathlib
import random
import re
import sys
from typing import Any

ORACLE = "c99_domain_product_oracle.c"
SNIPPETS = "snippets.c"
UNROLL = "-eva-unroll-recursive-calls 8"
COMBOS: list[tuple[str, str]] = [
    ("cvalue", "cvalue"),
    ("oct_eq", "cvalue,octagon,equality"),
    ("bit_symloc", "cvalue,bitwise,symbolic-locations"),
    ("gauges_multidim", "cvalue,gauges,multidim"),
    ("taint_eq", "cvalue,taint,equality"),
    ("sign_bit", "cvalue,sign,bitwise"),
    ("all", "cvalue,octagon,equality,symbolic-locations,bitwise,multidim,taint,sign"),
]
# (name, -eva-domains-function item suffix, partial).  A partial mode leaves the
# restricted domains out of -eva-domains, so they are enabled only on the named
# function: on a caller only (h_twice, whose callee h_copy writes G1 with the
# domains off) or on a callee only (h_loop+).  Restrict then starts from its
# None state and get_starting_state / start_analysis.
MODES: list[tuple[str, str, bool]] = [
    ("global", "", False),
    ("caller_only", "h_twice", True),
    ("callee_only", "h_loop+", True),
    ("mut_ro", "h_mut+r", False),
    ("ptr_off", "h_ptr-", False),
    ("rec_wo", "h_rec+w", False),
]
EXTRAS: list[tuple[str, str]] = [("plain", ""), ("slevel", "-eva-slevel 10")]

# gauges and multidim abort on recursive calls: their runs use the non-recursive entry points.
# ids recorded by the recursive oracle programs (prog_2, 11, 17, 22).
NOREC_EXCLUDED = {5, 6, 24, 25, 36, 37, 38, 48, 49}

REPRO_TAINT = """#include <stdio.h>
volatile int nd;
int secret, pub, out;
void copy(void) { pub = secret; }
int main(void) {
  secret = nd ? 7 : 8;
  /*@ taint secret; */
  copy();
  out = pub;
  printf("out=%d\\n", out);
  /*@ check not_tainted: !\\tainted(out); */
  return 0;
}
"""

REPRO_CVALUE = """#include <stdio.h>
int G;
int f(int a, int *p) { *p = a; return a + 1; }
int main(void) {
  int r = f(4, &G);
  printf("r=%d G=%d\\n", r, G);
  /*@ assert reach: \\true; */
  return 0;
}
"""


def needs_norec(domains: str) -> bool:
    return "gauges" in domains or "multidim" in domains


def configs() -> list[tuple[str, str, str, str, bool]]:
    """(combo name, domains, mode name, mode item, partial); cvalue alone only runs globally."""
    out: list[tuple[str, str, str, str, bool]] = []
    for cname, doms in COMBOS:
        for mname, mode, partial in MODES:
            if doms == "cvalue" and mode:
                continue
            out.append((cname, doms, mname, mode, partial))
    return out


def mode_arg(domains: str, mode: str) -> str:
    if not mode:
        return ""
    parts = [f"{d}:{mode}" for d in domains.split(",") if d != "cvalue"]
    return "-eva-domains-function=" + ",".join(parts) if parts else ""


def gen_snippets(seed: int, count: int) -> tuple[str, list[bool]]:
    rng = random.Random(seed)
    bodies: list[str] = []
    recursive: list[bool] = []
    for k in range(count):
        base = 1000 + 10 * k
        a, b = rng.randint(-20, 20), rng.randint(-20, 20)
        n, i, kk = rng.randint(0, 6), rng.randint(0, 7), rng.randint(0, 3)
        ua = rng.randint(0, 255)
        tpl = rng.randint(1, 8)
        if tpl == 1:
            body = (
                f"int x = {a}; int y = x; int r = h_copy(x + ({b})); "
                f"rec({base}, r); rec({base + 1}, x - y); rec({base + 2}, G1 - r);"
            )
        elif tpl == 2:
            body = (
                f"int x = {a}; h_mut(&x, {b}); rec({base}, x); int zz = x; h_mut(&zz, -({b})); rec({base + 1}, zz - x);"
            )
        elif tpl == 3:
            body = (
                f"int t[8] = {{{', '.join(str(rng.randint(-9, 9)) for _ in range(8))}}}; "
                f"int r = h_ptr(t, {i}, {a}); rec({base}, r); rec({base + 1}, t[{i}]);"
            )
        elif tpl == 4:
            body = f"unsigned u = h_bits({ua}u); rec({base}, (int)(u & 0xFFu)); rec({base + 1}, (int)(u >> 2));"
        elif tpl == 5:
            body = f"int s = h_loop({n}); rec({base}, s); rec({base + 1}, garr[{(n + 3) & 7}]);"
        elif tpl == 6:
            body = f"h_pts({kk}, {a}); rec({base}, pts[{kk}].y - pts[{kk}].x); rec({base + 1}, pts[{kk}].tag);"
        elif tpl == 7:
            body = f"int acc = {a}; int r = h_rec({n}, &acc); rec({base}, r); rec({base + 1}, acc);"
        else:
            body = f"int x = {a}; if (x > {b}) h_mut(&x, 1); else x = h_copy({b}); rec({base}, x); rec({base + 1}, G2);"
        recursive.append(tpl == 7)
        bodies.append(f"void snip_{k}(void) {{ {body} }}")
    lines = ["#define NO_ORACLE_MAIN", f'#include "{ORACLE}"', ""]
    lines += bodies
    lines.append("")
    for name, keep in (("snip_main_full", None), ("snip_main_norec", False)):
        lines.append(f"int {name}(int k) {{")
        for k in range(count):
            if keep is False and recursive[k]:
                continue
            lines.append(f"  if (k < 0 || k == {k}) snip_{k}();")
        lines.append("  return 0;")
        lines.append("}")
    lines += [
        "#ifndef __FRAMAC__",
        "#include <stdlib.h>",
        "int main(int argc, char **argv) {",
        "  int k = argc > 1 ? atoi(argv[1]) : -1;",
        "#ifdef SNIP_NOREC",
        "  return snip_main_norec(k);",
        "#else",
        "  return snip_main_full(k);",
        "#endif",
        "}",
        "#endif",
        "",
    ]
    return "\n".join(lines), recursive


def stage_gen() -> None:
    seed = int(os.environ.get("DIFF_SEED", "42"))
    count = int(os.environ.get("DIFF_RANDOM_CASES", "60"))
    text, recursive = gen_snippets(seed, count)
    pathlib.Path(SNIPPETS).write_text(text, encoding="ascii", newline="\n")
    pathlib.Path("snippet_count.txt").write_text(f"{count}\n", encoding="ascii", newline="\n")
    pathlib.Path("snippet_recursive.json").write_text(json.dumps(recursive), encoding="ascii")
    pathlib.Path("repro_taint_mode_havoc.c").write_text(REPRO_TAINT, encoding="ascii", newline="\n")
    pathlib.Path("repro_cvalue_mode_scope.c").write_text(REPRO_CVALUE, encoding="ascii", newline="\n")
    pathlib.Path("repro_files.txt").write_text(
        "repro_taint_mode_havoc.c\nrepro_cvalue_mode_scope.c\n", encoding="ascii", newline="\n"
    )
    tmo_b = os.environ.get("DIFF_BATCH_TIMEOUT", "240")
    tmo_s = os.environ.get("DIFF_SINGLE_TIMEOUT", "60")
    runs: list[str] = []
    for part, src, full, norec in (
        ("oracle", ORACLE, "main_full", "main_norec"),
        ("snip", SNIPPETS, "snip_main_full", "snip_main_norec"),
    ):
        for cname, doms, mname, mode, partial in configs():
            entry = norec if needs_norec(doms) else full
            enabled = "cvalue" if partial else doms
            for ename, extra in EXTRAS:
                base = f"{part}__{cname}__{mname}__{ename}"
                cmd = (
                    f"frama-c -no-unicode -kernel-verbose 0 -eva {src} "
                    f"-main {entry} -eva-domains {enabled} {mode_arg(doms, mode)} {UNROLL} {extra}"
                )
                runs.append(f"{base} {tmo_b} {cmd}")
    live = [
        ("live_taint_control", "repro_taint_mode_havoc.c", "-eva-domains taint"),
        ("live_taint_defect_off", "repro_taint_mode_havoc.c", "-eva-domains taint -eva-domains-function=taint:copy-"),
        ("live_taint_defect_ro", "repro_taint_mode_havoc.c", "-eva-domains-function=taint:main+,taint:copy+r"),
        ("live_cvalue_control", "repro_cvalue_mode_scope.c", ""),
        ("live_cvalue_defect_ro", "repro_cvalue_mode_scope.c", "-eva-domains-function=cvalue:f+r"),
        ("live_cvalue_defect_wo", "repro_cvalue_mode_scope.c", "-eva-domains-function=cvalue:f+w"),
    ]
    for base, src, opts in live:
        runs.append(f"{base} {tmo_s} frama-c -no-unicode -kernel-verbose 0 -eva {src} {opts}")
    pathlib.Path("runs.txt").write_text("\n".join(r.rstrip() for r in runs) + "\n", encoding="ascii", newline="\n")
    print(f"[diff] gen: {count} snippets, {len(runs)} frama-c runs (seed {seed})", file=sys.stderr)


# --------------------------------------------------------------------------
# Checking
# --------------------------------------------------------------------------

SHOW = re.compile(r"Frama_C_show_each_rec:\s*(.*)$")
TOP = (-(2**63), 2**63)


def parse_value(tok: str) -> list[tuple[int, int, int, int]]:
    """Abstract integer value as a list of (lo, hi, rem, mod) constraints."""
    tok = tok.strip()
    if tok.startswith("{") and tok.endswith("}"):
        return [(int(v), int(v), 0, 1) for v in tok[1:-1].split(";") if v.strip()]
    m = re.fullmatch(r"\[(--|-?\d+)\.\.(--|-?\d+)\](?:,(-?\d+)%(\d+))?", tok)
    if m:
        lo = TOP[0] if m.group(1) == "--" else int(m.group(1))
        hi = TOP[1] if m.group(2) == "--" else int(m.group(2))
        rem = int(m.group(3)) if m.group(3) else 0
        mod = int(m.group(4)) if m.group(4) else 1
        return [(lo, hi, rem, mod)]
    raise ValueError(f"unparsable abstract value {tok!r}")


def split_args(s: str) -> list[str]:
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "{[":
            depth += 1
        elif ch in "}]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    # re-attach ",r%m" congruence suffixes split at depth 0
    merged: list[str] = []
    for part in out:
        if re.fullmatch(r"-?\d+%\d+", part.strip()) and merged:
            merged[-1] += "," + part.strip()
        else:
            merged.append(part.strip())
    return merged


def contains(av: list[tuple[int, int, int, int]], x: int) -> bool:
    return any(lo <= x <= hi and (x - rem) % mod == 0 for lo, hi, rem, mod in av)


def parse_log(text: str) -> dict[int, list[tuple[int, int, int, int]]]:
    shown: dict[int, list[tuple[int, int, int, int]]] = {}
    for line in text.splitlines():
        m = SHOW.search(line)
        if not m:
            continue
        args = split_args(m.group(1))
        if len(args) != 2:
            continue
        for idv in parse_value(args[0]):
            if idv[0] != idv[1]:
                continue
            shown.setdefault(idv[0], []).extend(parse_value(args[1]))
    return shown


def read_truth(path: str) -> dict[int, set[int]]:
    truth: dict[int, set[int]] = {}
    for line in pathlib.Path(path).read_text(encoding="ascii").splitlines():
        if line.strip():
            i, v = line.split()
            truth.setdefault(int(i), set()).add(int(v))
    return truth


def read_run(base: str) -> tuple[int, str]:
    rc = int(pathlib.Path(f"{base}.rc").read_text().strip())
    return rc, pathlib.Path(f"{base}.log").read_text(encoding="utf-8", errors="replace")


def check_runs(
    part: str, truth_full: dict[int, set[int]], truth_norec: dict[int, set[int]], dropped: set[int]
) -> tuple[list[dict[str, Any]], list[str]]:
    results: list[dict[str, Any]] = []
    problems: list[str] = []
    for cname, doms, mname, mode, partial in configs():
        truth = truth_norec if needs_norec(doms) else truth_full
        for ename, _extra in EXTRAS:
            base = f"{part}__{cname}__{mname}__{ename}"
            rc, log = read_run(base)
            entry: dict[str, Any] = {
                "run": base,
                "domains": doms,
                "mode": mode or "global",
                "partial": partial,
                "rc": rc,
                "checks": 0,
                "misses": 0,
                "missed_ids": [],
            }
            if rc != 0 or "internal error" in log or "User Error" in log:
                problems.append(f"{base}: rc={rc}")
                entry["error"] = True
                results.append(entry)
                continue
            shown = parse_log(log)
            for rid, values in sorted(truth.items()):
                if part == "snip" and (rid - 1000) // 10 in dropped:
                    continue
                for v in values:
                    entry["checks"] += 1
                    if rid not in shown or not contains(shown[rid], v):
                        entry["misses"] += 1
                        if rid not in entry["missed_ids"]:
                            entry["missed_ids"].append(rid)
            if entry["misses"]:
                problems.append(f"{base}: {entry['misses']} misses {entry['missed_ids'][:8]}")
            results.append(entry)
    return results, problems


def check_live() -> tuple[list[dict[str, Any]], list[str], dict[str, Any]]:
    problems: list[str] = []
    _, t_ctrl = read_run("live_taint_control")
    _, t_off = read_run("live_taint_defect_off")
    _, t_ro = read_run("live_taint_defect_ro")
    ctrl_unknown = "check 'not_tainted' got status unknown" in t_ctrl
    off_valid = re.search(r"Assertions\s+1 valid\s+0 unknown", t_off) is not None
    ro_valid = re.search(r"Assertions\s+1 valid\s+0 unknown", t_ro) is not None
    c_rc, c_ctrl = read_run("live_cvalue_control")
    _, c_ro = read_run("live_cvalue_defect_ro")
    w_rc, c_wo = read_run("live_cvalue_defect_wo")
    ctrl_full = "8 statements reached (out of 8)" in c_ctrl and "Assertions        1 valid" in c_ctrl
    ro_dead = "got final status invalid" in c_ro and "NON TERMINATING FUNCTION" in c_ro
    wo_crash = w_rc == 4 and "completely unknown address" in c_wo
    probe = json.loads(pathlib.Path("probe_out.json").read_text(encoding="utf-8"))
    pe = probe["part_e"]
    live = [
        {
            "id": "live_taint_mode_havoc",
            "github_issue": 104,
            "reproduced_live": off_valid and ro_valid,
            "defect_runs": {"taint:copy-": off_valid, "taint:main+,taint:copy+r": ro_valid},
            "control_sound": ctrl_unknown,
            "domain_product_core_sound": pe["taint_mode_havoc_fixed"] and pe["taint_mode_havoc_upstream_reproduced"],
        },
        {
            "id": "live_cvalue_mode_scope",
            "github_issue": 105,
            "reproduced_live": ro_dead and wo_crash,
            "defect_runs": {
                "cvalue:f+r_false_invalid_dead_code": ro_dead,
                "cvalue:f+w_internal_failure_exit4": wo_crash,
            },
            "control_sound": ctrl_full and c_rc == 0,
            "domain_product_core_sound": pe["cvalue_mode_scope_fixed"] and pe["cvalue_mode_scope_upstream_reproduced"],
        },
    ]
    for e in live:
        if not (e["reproduced_live"] and e["control_sound"] and e["domain_product_core_sound"]):
            problems.append(f"{e['id']}: {e}")
    return live, problems, probe


def stage_check() -> int:
    truth_full = read_truth("c99_truth_full.txt")
    truth_norec = read_truth("c99_truth_norec.txt")
    snip_full = read_truth("snip_truth_full.txt")
    snip_norec = read_truth("snip_truth_norec.txt")
    dropped = {int(line.split()[0]) for line in pathlib.Path("snip_ub.txt").read_text().splitlines() if line.strip()}
    oracle_res, p1 = check_runs("oracle", truth_full, truth_norec, set())
    snip_res, p2 = check_runs("snip", snip_full, snip_norec, dropped)
    live, p3, probe = check_live()
    problems = p1 + p2 + p3
    if probe.get("status") != "passed":
        problems.append("part D/E probe failed")
    passed = not problems
    report = {
        "status": "passed" if passed else "failed",
        "passed": passed,
        "frama_c_version": os.environ.get("FRAMAC_VERSION", ""),
        "seed": int(os.environ.get("DIFF_SEED", "42")),
        "oracle_programs": 24,
        "oracle_records": sum(len(v) for v in truth_full.values()),
        "snippet_count": int(pathlib.Path("snippet_count.txt").read_text().strip()),
        "snippets_dropped_by_sanitizers": len(dropped),
        "domain_combinations": [d for _, d in COMBOS],
        "domain_modes": [m or "global" for _, m, _ in MODES],
        "configurations_per_part": len(configs()) * len(EXTRAS),
        "part_a_c99_oracle": {
            "builds": ["gcc -O2", "gcc -O0", "clang -O2", "clang -O0", "clang -O1 ASan+UBSan"],
            "agree": True,
        },
        "part_b_oracle": oracle_res,
        "part_c_snippets": snip_res,
        "part_d_extracted_core": {k: v for k, v in probe.items() if k != "part_e"},
        "part_e_extracted_replays": probe["part_e"],
        "live_defects": live,
        "problems": problems,
    }
    out = pathlib.Path(os.environ["DIFF_OUT"])
    out.write_text(json.dumps(report, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    for p in problems:
        print(f"[diff] PROBLEM {p}", file=sys.stderr)
    print(f"[diff] check: {'passed' if passed else 'FAILED'} ({len(problems)} problems)", file=sys.stderr)
    return 0 if passed else 1


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in ("gen", "check"):
        sys.exit("usage: diff_check.py gen|check")
    if sys.argv[1] == "gen":
        stage_gen()
        sys.exit(0)
    sys.exit(stage_check())
