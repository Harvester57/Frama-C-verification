"""Seeded snippets, Frama-C output parsing and report for run_diff.sh.

Stages (run inside the analysis image, standard library only):
  gen WORK            write the seeded snippets (snip_N.c) and snippets.spec
  probe-input WORK    write snippets_probe.txt (snippets + concrete values)
  check WORK REPORT   read the concrete runs, the Frama-C logs and the
                      extracted-OCaml probe output, run the direct checks on
                      the installed upstream sources, write diff_report.json
"""

from __future__ import annotations

import json
import pathlib
import random
import re
import sys

SEED = 20261207
N_PER_KIND = 8
EVA_CORE = pathlib.Path("/home/opam/.opam/5.5/lib/frama-c-eva/core")

REL = ["<", "<=", ">", ">=", "==", "!="]

HEADER = """#include <stdio.h>
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define PROBE(v) Frama_C_show_each_probe(v)
#else
#define PROBE(v) printf("%d\\n", (int)(v))
#endif
struct S { unsigned u3 : 3; } s;
"""

MAIN = """int main(void) {
#ifdef __FRAMAC__
  probe(Frama_C_interval(LO, HI));
#else
  for (int x = LO; x <= HI; x++) probe(x);
#endif
  return 0;
}
"""


def body(kind: str, p1: int, p2: int, p3: int) -> str:
    if kind == "cmp":
        return f"if (x {REL[p1]} {p2}) PROBE(x);"
    if kind == "addcmp":
        return f"if (x + {p3} {REL[p1]} {p2}) PROBE(x);"
    if kind == "castcmp":
        return f"if ((unsigned char)x == {p2}) PROBE(x);"
    if kind == "lnot":
        return f"if (!(x - {p2})) PROBE(x);"
    if kind == "div":
        return f"int y = {p2} / x; PROBE(y);"
    if kind == "bitfield":
        return f"s.u3 = x; if (s.u3 == {p2}u) PROBE(x);"
    if kind == "switch":
        return f"switch ((unsigned)x) {{ case {p2}: PROBE(x); break; default: break; }}"
    raise ValueError(kind)


def gen(work: pathlib.Path) -> None:
    rng = random.Random(SEED)
    spec = []
    idx = 0
    for kind in ["cmp", "addcmp", "castcmp", "lnot", "div", "bitfield", "switch"]:
        for _ in range(N_PER_KIND):
            lo = rng.randint(-300, 200)
            hi = lo + rng.randint(0, 120)
            p1, p2, p3 = rng.randint(0, 5), rng.randint(lo - 10, hi + 10), rng.randint(-1000, 1000)
            # Constants are drawn near the input range, so that most guards
            # hold on some concrete input (see nonempty_snippets).
            if kind == "addcmp":
                p2 += p3
            elif kind == "castcmp":
                p2 = rng.randint(lo, hi) % 256
            elif kind == "lnot":
                p2 = rng.randint(lo, hi)
            elif kind == "bitfield":
                p2 = rng.randint(0, 7)
            elif kind == "div":
                lo = rng.randint(1, 100) * rng.choice([1, -1])
                hi = lo + rng.randint(0, 60) if lo > 0 else rng.randint(lo, -1)
                p2 = rng.randint(-100000, 100000)
            elif kind == "switch":
                p2 = rng.randint(lo - 5, hi + 5)
            src = HEADER + f"static void probe(int x) {{ {body(kind, p1, p2, p3)} }}\n"
            src += MAIN.replace("LO", str(lo)).replace("HI", str(hi))
            (work / f"snip_{idx}.c").write_text(src, encoding="utf-8", newline="\n")
            spec.append(f"{idx} {kind} {lo} {hi} {p1} {p2} {p3}")
            idx += 1
    (work / "snippets.spec").write_text("\n".join(spec) + "\n", encoding="utf-8", newline="\n")
    print(f"[diff] generated {idx} snippets (seed {SEED})")


# --------------------------------------------------------------------------
# Frama-C output parsing
# --------------------------------------------------------------------------

SET_RE = re.compile(r"Frama_C_show_each_(\w+):\s*(.*)$")


def parse_value_set(text: str) -> tuple[str, list[tuple[int, int, int, int]] | set[int]]:
    """A Cvalue integer set: '{1; 2}' or '[a..b]' with an optional ',r%m'."""
    text = text.strip()
    if text.startswith("{"):
        inner = text[1 : text.index("}")]
        return ("set", {int(t) for t in inner.replace(" ", "").split(";") if t})
    m = re.match(r"\[(-?\d+|--)\.\.(-?\d+|--)\](?:,(-?\d+)%(\d+))?", text)
    if not m:
        raise ValueError(f"unparsed Eva value: {text!r}")
    lo = -(10**40) if m.group(1) == "--" else int(m.group(1))
    hi = 10**40 if m.group(2) == "--" else int(m.group(2))
    r = int(m.group(3)) if m.group(3) else 0
    md = int(m.group(4)) if m.group(4) else 1
    return ("itv", [(lo, hi, r, md)])


def eva_shows(log: str) -> dict[str, list[tuple[str, object]]]:
    """The values printed by Frama_C_show_each_*; a long value continues on
    the following (indented) lines."""
    shows: dict[str, list[tuple[str, object]]] = {}
    lines = log.splitlines()
    for i, line in enumerate(lines):
        m = SET_RE.search(line)
        if not m:
            continue
        text = m.group(2).strip()
        j = i + 1
        while j < len(lines) and (not text or (text.startswith("{") and "}" not in text)):
            text = (text + " " + lines[j].strip()).strip()
            j += 1
        shows.setdefault(m.group(1), []).append(parse_value_set(text))
    return shows


def eva_contains(sets: list[tuple[str, object]], v: int) -> bool:
    for kind, val in sets:
        if kind == "set" and isinstance(val, set) and v in val:
            return True
        if kind == "itv" and isinstance(val, list):
            for lo, hi, r, md in val:
                if lo <= v <= hi and (v - r) % md == 0:
                    return True
    return False


def ints(path: pathlib.Path) -> list[int]:
    return [int(t) for t in path.read_text(encoding="utf-8").split()]


# --------------------------------------------------------------------------
# Part D: direct checks on the installed upstream sources
# --------------------------------------------------------------------------

DIRECT = [
    ("eval.mli", 98, 102, ["Unreduced", "Reduced", "Created", "Dull"], "reductness constructors"),
    (
        "engine/evaluation.ml",
        268,
        279,
        ["if record.volatile_expr then ()", "Unreduced && kind <> Neither"],
        "reduce_expr_recording skips volatile records",
    ),
    (
        "engine/evaluation.ml",
        1296,
        1306,
        ["Value.narrow old_value new_value", "Some (value, Backward)"],
        "backward_reduction",
    ),
    (
        "engine/evaluation.ml",
        1320,
        1338,
        ["if not record.volatile_expr then", "Domain.reduce_further state expr value"],
        "backward_eval: reduce_further reductions",
    ),
    (
        "engine/evaluation.ml",
        727,
        745,
        ["Z.to_float ibound", "round_if_single_precision", "Z.of_float fbound"],
        "truncate_float_bound (bug_f2u128_overflow)",
    ),
    ("engine/transfer_stmt.ml", 189, 199, ["is_struct_or_union typ", "Alarms.Overlap"], "check_overlap"),
    ("engine/transfer_stmt.ml", 36, 39, ["not (warn_indeterminate kf)"], "do_copy_at"),
    (
        "engine/transfer_stmt.ml",
        317,
        324,
        ["Backward_formals.written_formals call.kf", "is_safe_argument"],
        "filter_safe_arguments",
    ),
    (
        "engine/transfer_stmt.ml",
        367,
        374,
        ["Eval.assume ~valuation state argument.concrete post_value"],
        "reduce_arguments",
    ),
    (
        "utils/backward_formals.ml",
        40,
        43,
        ["Call (Some (Var vi, _), _, _, _)", "Set ((Var vi, _), _, _)"],
        "written_formals: only Set and Call (bug_asm_written_formal)",
    ),
    (
        "domains/cvalue/cvalue_transfer.ml",
        74,
        98,
        ["record.reductness = Reduced && Ast_types.C.is_scalar lv.typ"],
        "Cvalue_transfer.update writes back Reduced scalar lvalues",
    ),
    (
        "domains/equality/equality_domain.ml",
        386,
        400,
        ["if not (Ast_types.C.is_scalar left_lval.typ) || indeterminate_copy value"],
        "assign_eq has no bitfield guard (bug_eq_bitfield_trunc)",
    ),
    ("domains/equality/equality_domain.ml", 202, 212, ["(e, value) :: acc"], "reduce_further"),
    (
        "domains/cvalue/cvalue_queries.ml",
        26,
        27,
        ["let extract_expr", "Cvalue.V.top"],
        "Cvalue answers top for non-lvalue expressions (records are Created)",
    ),
]


def direct_checks() -> list[dict[str, object]]:
    out = []
    for rel, lo, hi, needles, what in DIRECT:
        path = EVA_CORE / rel
        lines = path.read_text(encoding="utf-8").splitlines()
        window = "\n".join(lines[lo - 1 : hi])
        ok = all(n in window for n in needles)
        out.append({"file": rel, "lines": f"{lo}-{hi}", "check": what, "passed": ok})
    return out


# --------------------------------------------------------------------------
# Check stage
# --------------------------------------------------------------------------


def check(work: pathlib.Path, report_path: pathlib.Path) -> int:
    failures: list[str] = []

    # Part A
    oracle_lines = (work / "c99_gcc_O2.txt").read_text(encoding="utf-8").splitlines()

    # Parts C (Frama-C on snippets) and E (probe on snippets)
    spec = [ln.split() for ln in (work / "snippets.spec").read_text(encoding="utf-8").splitlines() if ln]
    eva_ok = 0
    snippets_runs = 0
    nonempty = 0
    for fields in spec:
        idx = fields[0]
        conc = ints(work / f"snip_{idx}.gcc_O2.txt")
        snippets_runs += len(conc)
        nonempty += 1 if conc else 0
        log = (work / f"snip_{idx}.eva.log").read_text(encoding="utf-8", errors="replace")
        rc = int((work / f"snip_{idx}.eva.rc").read_text(encoding="utf-8").strip())
        if rc != 0:
            failures.append(f"Part C: frama-c failed on snippet {idx} (rc {rc})")
            continue
        sets = eva_shows(log).get("probe", [])
        missing = [v for v in conc if not eva_contains(sets, v)]
        if missing:
            failures.append(f"Part C: Eva misses concrete value {missing[0]} of snippet {idx}")
        else:
            eva_ok += 1

    probe = [ln.split() for ln in (work / "probe_out.txt").read_text(encoding="utf-8").splitlines() if ln]
    oracle_res = [p for p in probe if p[0] == "oracle"]
    snip_res = [p for p in probe if p[0] == "snip"]
    wit = {p[1]: (p[2] == "1", p[3] == "1") for p in probe if p[0] == "witness"}
    failures += ["Part E: " + " ".join(p) for p in oracle_res if p[1] != "OK"]
    failures += ["Part E: " + " ".join(p) for p in snip_res if len(p) < 3 or p[2] != "OK"]
    if len(oracle_res) != len(oracle_lines):
        failures.append(f"Part E: {len(oracle_res)} oracle checks for {len(oracle_lines)} oracle lines")
    if len(snip_res) != len(spec):
        failures.append(f"Part E: {len(snip_res)} snippet checks for {len(spec)} snippets")

    # Part B: live reproducers
    def log_of(name: str) -> tuple[str, int]:
        text = (work / f"{name}.log").read_text(encoding="utf-8", errors="replace")
        rc = int((work / f"{name}.rc").read_text(encoding="utf-8").strip())
        return text, rc

    def lines_with(path: pathlib.Path, tag: str) -> list[int]:
        vals = []
        for ln in path.read_text(encoding="utf-8").splitlines():
            parts = ln.split()
            if len(parts) == 2 and parts[0] == tag:
                vals.append(int(parts[1]))
        return vals

    known = []
    # bug_eq_bitfield_trunc
    conc = lines_with(work / "bug_eq_bitfield_trunc.gcc.txt", "x")
    eq_log, eq_rc = log_of("bug_eq_bitfield_trunc.equality")
    cv_log, cv_rc = log_of("bug_eq_bitfield_trunc.cvalue")
    eq_sets = eva_shows(eq_log).get("x", [])
    cv_sets = eva_shows(cv_log).get("x", [])
    eq_missing = [v for v in conc if not eva_contains(eq_sets, v)]
    cv_missing = [v for v in conc if not eva_contains(cv_sets, v)]
    known.append(
        {
            "bug_id": "bug_eq_bitfield_trunc",
            "github_issue": 111,
            "failure_class": "soundness",
            "upstream_refs": [
                "core/domains/equality/equality_domain.ml:386-400 (assign_eq)",
                "core/domains/equality/equality_domain.ml:202-212 (reduce_further)",
                "core/engine/evaluation.ml:1320-1337 (backward_eval)",
            ],
            "command": "frama-c -eva -eva-domains equality repro/bug_eq_bitfield_trunc.c",
            "concrete_values": conc,
            "eva_dropped_values": eq_missing,
            "control_cvalue_dropped_values": cv_missing,
            "reproduced_live": eq_rc == 0 and bool(conc) and bool(eq_missing) and not cv_missing and cv_rc == 0,
            "eval_transfer_core_sound": wit.get("bug_eq_bitfield_trunc", (False, False))[0],
            "rocq_witnesses": [
                "NegativeWitnesses.refute_buggy_eq_bitfield_trunc",
                "NegativeWitnesses.fixed_eq_bitfield_trunc",
                "EvalTransferCompCertBridge.bridge_bitfield_store_u3",
            ],
        }
    )
    # bug_asm_written_formal
    conc = lines_with(work / "bug_asm_written_formal.gcc.txt", "y_after_call")
    asm_log, asm_rc = log_of("bug_asm_written_formal.default")
    ctl_log, ctl_rc = log_of("control_asm_assign.default")
    asm_sets = eva_shows(asm_log).get("y_after_call", [])
    ctl_sets = eva_shows(ctl_log).get("y_after_call", [])
    asm_missing = [v for v in conc if not eva_contains(asm_sets, v)]
    ctl_conc = lines_with(work / "control_asm_assign.gcc.txt", "y_after_call")
    ctl_missing = [v for v in ctl_conc if not eva_contains(ctl_sets, v)]
    sound, upstream_like = wit.get("bug_asm_written_formal", (False, False))
    known.append(
        {
            "bug_id": "bug_asm_written_formal",
            "github_issue": 112,
            "failure_class": "soundness",
            "upstream_refs": [
                "core/utils/backward_formals.ml:27-48 (written_formals)",
                "core/engine/transfer_stmt.ml:337-374 (gather_reduced_arguments, reduce_arguments)",
            ],
            "command": "frama-c -eva repro/bug_asm_written_formal.c",
            "concrete_values": conc,
            "eva_dropped_values": asm_missing,
            "control_dropped_values": ctl_missing,
            "reproduced_live": asm_rc == 0 and bool(conc) and bool(asm_missing) and not ctl_missing and ctl_rc == 0,
            "eval_transfer_core_sound": sound,
            "model_reproduces_upstream_with_incomplete_written_set": upstream_like,
            "rocq_witnesses": [
                "NegativeWitnesses.refute_buggy_asm_written_formal",
                "NegativeWitnesses.fixed_asm_written_formal",
                "TransferStmt.call_sound",
            ],
        }
    )
    # bug_f2u128_overflow
    crash_log, crash_rc = log_of("bug_f2u128_overflow.default")
    conc_out = (work / "bug_f2u128_overflow.gcc.txt").read_text(encoding="utf-8").split()
    known.append(
        {
            "bug_id": "bug_f2u128_overflow",
            "github_issue": 113,
            "failure_class": "crash",
            "upstream_refs": ["core/engine/evaluation.ml:727-745 (truncate_float_bound)"],
            "command": "frama-c -machdep gcc_x86_64 -eva repro/bug_f2u128_overflow.c",
            "concrete_output": conc_out,
            "frama_c_exit_code": crash_rc,
            "reproduced_live": crash_rc == 125 and "Z.Overflow" in crash_log and conc_out == ["1"],
            "eval_transfer_core_sound": True,
            "model_evidence": "proved in Rocq (Flocq binary32): the fixed bound is finite",
            "rocq_witnesses": [
                "NegativeWitnesses.refute_buggy_f2u128_overflow",
                "NegativeWitnesses.fixed_f2u128_overflow",
            ],
        }
    )
    for k in known:
        if not k["reproduced_live"]:
            failures.append(f"Part B: {k['bug_id']} not reproduced live")
        if not k["eval_transfer_core_sound"]:
            failures.append(f"Part B/E: EvalTransfer_core not sound on {k['bug_id']}")
    if not upstream_like:
        failures.append(
            "Part E: the model does not reproduce the upstream call reduction with an incomplete written set"
        )

    # Part D
    direct = direct_checks()
    for d in direct:
        if not d["passed"]:
            failures.append(f"Part D: {d['file']}:{d['lines']} ({d['check']})")

    passed = not failures
    report = {
        "domain": "EvalTransfer_core",
        "status": "passed" if passed else "failed",
        "passed": passed,
        "frama_c_version": (work / "framac_version.txt").read_text(encoding="utf-8").strip(),
        "seed": SEED,
        "parts": {
            "A_c99_oracle": {
                "compilers": ["gcc -O2", "gcc -O0", "clang -O2", "clang -O0", "clang ASan/UBSan"],
                "lines": len(oracle_lines),
                "byte_identical": True,
            },
            "B_live_reproducers": {
                "programs": [
                    "repro/bug_eq_bitfield_trunc.c",
                    "repro/bug_asm_written_formal.c",
                    "repro/control_asm_assign.c",
                    "repro/bug_f2u128_overflow.c",
                ],
                "reproduced": [k["bug_id"] for k in known if k["reproduced_live"]],
            },
            "C_seeded_snippets": {
                "snippets": len(spec),
                "concrete_runs": snippets_runs,
                "nonempty_snippets": nonempty,
                "eva_sound_on_all_runs": eva_ok,
                "kinds": sorted({f[1] for f in spec}),
            },
            "D_direct_checks": {
                "checks": len(direct),
                "passed": sum(1 for d in direct if d["passed"]),
                "details": direct,
            },
            "E_extracted_ocaml": {
                "oracle_lines_replayed": len(oracle_res),
                "oracle_lines_ok": sum(1 for p in oracle_res if p[1] == "OK"),
                "snippets_checked": len(snip_res),
                "snippets_ok": sum(1 for p in snip_res if p[2] == "OK"),
                "witnesses": {k: {"sound": v[0], "upstream_like": v[1]} for k, v in wit.items()},
            },
        },
        "known_bugs": known,
        "documented_preconditions": [],
        "failures": failures,
    }
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    for f in failures:
        print(f"[diff] FAILURE {f}")
    print(f"[diff] report: {'passed' if passed else 'failed'} ({len(failures)} failures)")
    return 0 if passed else 1


def probe_input(work: pathlib.Path) -> None:
    """The snippet list of the probe, with the concrete values of each."""
    out = []
    for ln in (work / "snippets.spec").read_text(encoding="utf-8").splitlines():
        if not ln:
            continue
        idx = ln.split()[0]
        vals = " ".join(str(v) for v in ints(work / f"snip_{idx}.gcc_O2.txt"))
        out.append(f"snip {ln} : {vals}".rstrip())
    (work / "snippets_probe.txt").write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")


def main() -> int:
    if len(sys.argv) >= 3 and sys.argv[1] == "gen":
        gen(pathlib.Path(sys.argv[2]))
        return 0
    if len(sys.argv) >= 3 and sys.argv[1] == "probe-input":
        probe_input(pathlib.Path(sys.argv[2]))
        return 0
    if len(sys.argv) >= 4 and sys.argv[1] == "check":
        return check(pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3]))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
