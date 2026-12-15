#!/usr/bin/env python3
"""Mutants of the extracted taint module the probe links, for the per-operation checks of diff_probe.ml.

The probe says, per exported operation, which assertions its result reaches.  This script tests that statement:
it changes the extracted code and looks at which assertions then fail.

    op_check_mutants.py generate OUT   writes, for an offline container: Part E of the probe as a standalone
                                       program, one changed copy of taint_diff_rocq.ml per mutant, and run.sh
                                       which builds and runs each (needs ocamlfind and zarith, not Frama-C)
    op_check_mutants.py check LOG      reads what run.sh printed; exit code 1 when an expectation is not met

Two families of mutants:

- body: one function of the module is changed.  Expected: an assertion of the named operation fails (a property,
  a reference or a twin check).
- result: an exported operation is replaced, at the end of the module, by one that returns a wrong value of its
  result type.  One or two such mutants exist per operation the probe names in a suite list (lattice_law_ops,
  non_interference_ops, defect_contrast_ops).  Expected: for each operation and each suite that names it, at
  least one of them makes that suite fail.

Nothing here is part of run_diff.sh: the mutated copies exist only in OUT. The module is taint_diff_rocq
(rocq/ExtractDiff.v), the one diff_probe.ml links: it holds every definition of taint_core_rocq (rocq/Extract.v,
the module Frama-C links) and the operations no Frama-C file names.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

STAGE = Path(__file__).resolve().parent.parent
PROBE = STAGE / "diff" / "diff_probe.ml"
EXTRACTED_ML = STAGE / "rocq" / "extracted" / "taint_diff_rocq.ml"
EXTRACTED_MLI = STAGE / "rocq" / "extracted" / "taint_diff_rocq.mli"
ZARITH_SHIM = STAGE / "rocq" / "zarith_shim.ml"

SUITES = ("lattice_law", "non_interference", "defect_contrast")
OWN_KINDS = ("property", "reference", "twin")

# (mutant, function of the module that is changed, text, replacement, operation whose assertion must fail)
BODY_MUTANTS: tuple[tuple[str, str, str, str, str], ...] = (
    ("rename_identity", "ts_rename_bases", "(z_rename_bases subst st.ts_data)", "st.ts_data", "api_ts_rename_bases"),
    (
        "start_rec_no_formals",
        "ts_start_recursive_call",
        "ts_bind_evaled_args tc evaled st2",
        "st2",
        "api_ts_start_recursive_call",
    ),
    (
        "start_rec_keep_assumes",
        "ts_start_recursive_call",
        "ts_assumes = ss_empty",
        "ts_assumes = st1.ts_assumes",
        "api_ts_start_recursive_call",
    ),
    (
        "finalize_rec_swap",
        "ts_finalize_recursive_call",
        "ts_finalize_call pre post2",
        "ts_finalize_call post2 pre",
        "api_ts_finalize_recursive_call",
    ),
    (
        "finalize_rec_no_rename",
        "ts_finalize_recursive_call",
        "ts_rename_bases subst post",
        "post",
        "api_ts_finalize_recursive_call",
    ),
    (
        "mt_start_rec_identity",
        "mt_start_recursive_call",
        "ts_start_recursive_call postdom call_stmt callee_zone subst args ts",
        "ts",
        "api_mt_start_recursive_call",
    ),
    (
        "mt_finalize_rec_swap",
        "mt_finalize_recursive_call",
        "ts_finalize_recursive_call subst withdrawal s1 s2 in",
        "ts_finalize_recursive_call subst withdrawal s2 s1 in",
        "api_mt_finalize_recursive_call",
    ),
    ("mt_auto_buf_indirect", "mt_auto_taint_buf", "ATDirect z0 st", "ATIndirect z0 st", "api_mt_auto_taint_buf"),
    ("memexec_drop_c", "memexec_extend_bases", "app c_bases (filter", "app [] (filter", "api_memexec_extend_bases"),
    (
        "ss_scope_false",
        "ss_scope_closes_at",
        "ss_scope_closes_at_list postdom cur (ss_elements assumes)",
        "false",
        "api_ss_scope_closes_at",
    ),
    (
        "ts_scope_false",
        "ts_scope_closes_at",
        "ss_scope_closes_at postdom cur st.ts_assumes",
        "false",
        "api_ts_scope_closes_at",
    ),
    ("mt_scope_top", "mt_scope_closes_at", "| MTTop -> false", "| MTTop -> true", "api_mt_scope_closes_at"),
    (
        "partitions_false",
        "partitions_must_merge",
        "existsb (ss_scope_closes_at_list postdom cur) partitions",
        "false",
        "api_partitions_must_merge",
    ),
    (
        "merge_empty",
        "ts_merge_partitions",
        "fold_right ts_join ts_empty partitions",
        "ts_empty",
        "api_ts_merge_partitions",
    ),
    (
        "partition_assign_no_merge",
        "ts_partition_merge_assign",
        "(ts_merge_partitions partitions)",
        "ts_empty",
        "api_ts_partition_merge_assign",
    ),
    (
        "slevel_one_branch",
        "ts_slevel_postdom_fixed",
        "let st_merged = ts_join st_f st_t in",
        "let st_merged = st_f in",
        "api_ts_slevel_postdom_fixed",
    ),
    (
        "slevel_strong",
        "ts_slevel_postdom_fixed",
        "lv_is_singleton = false",
        "lv_is_singleton = true",
        "api_ts_slevel_postdom_fixed",
    ),
    (
        "tz_to_list_empty",
        "api_tz_to_list",
        "| TZMap m -> Some (pt_to_list m)",
        "| TZMap _ -> Some []",
        "api_tz_to_list",
    ),
    ("ss_elements_empty", "api_ss_elements", "= ss_elements", "= (fun _ -> [])", "api_ss_elements"),
    (
        "all_assumes_empty",
        "mt_all_assumes",
        "map (fun kv -> ss_elements (snd kv).ts_assumes) (pt_to_list m)",
        "[]",
        "api_mt_all_assumes",
    ),
    ("bindings_empty", "mt_bindings", "| MTMap m -> Some (pt_to_list m)", "| MTMap _ -> Some []", "api_mt_bindings"),
    ("find_ns_top_empty", "mt_find_ns", "| MTTop -> ts_top", "| MTTop -> ts_empty", "api_mt_find_ns"),
    ("find_ns_always_empty", "mt_find_ns", "mt_find_or_empty ns m", "ts_empty", "api_mt_find_ns"),
    ("join_auto_drop", "join_auto_target", "AutoBases (app b1 b2)", "AutoBases b1", "api_join_auto_target"),
    (
        "hooks_drop_feq",
        "api_mk_taint_hc_hooks",
        "thc_fast_eq_tz = feq_tz",
        "thc_fast_eq_tz = (fun _ _ -> false)",
        "api_mk_taint_hc_hooks",
    ),
    ("of_map_keep_bottom", "tzone_of_map_hc", "(negb (itv_is_bottom (snd kv)))", "true", "api_tzone_of_map_hc"),
    (
        "apply_auto_none",
        "mt_apply_auto_taint_hc",
        "| AutoNone -> st",
        "| AutoNone -> mt_acsl_taint_hc h (ns :: []) ATDirect tz_top st",
        "api_mt_apply_auto_taint_hc",
    ),
    (
        "eval_pred_not",
        "eval_taint_pred_hc",
        "| TPNot p1 -> inv_taint_truth (eval_taint_pred_hc h st p1)",
        "| TPNot p1 -> eval_taint_pred_hc h st p1",
        "api_eval_taint_pred_hc",
    ),
    (
        "eval_leaf_true",
        "eval_taint_leaf_hc",
        "if hits then TUnknown else TFalse",
        "if hits then TTrue else TFalse",
        "api_eval_taint_pred_hc",
    ),
    (
        "reduce_pred_not",
        "reduce_taint_pred_hc",
        "| TPNot p1 -> reduce_taint_pred_hc h (negb pos) p1 st",
        "| TPNot p1 -> reduce_taint_pred_hc h pos p1 st",
        "api_reduce_taint_pred_hc",
    ),
    (
        "assign_interf_bottom",
        "mt_assign_interference_hc",
        "then (false, false)",
        "then (true, false)",
        "api_mt_assign_interference_hc",
    ),
    (
        "assign_interf_scope",
        "mt_assign_interference_hc",
        "(ts_is_in_tainted_scope priv)",
        "false",
        "api_mt_assign_interference_hc",
    ),
    (
        "assume_interf_false",
        "mt_assume_interference_hc",
        "ts_intersects_hc h priv exp_zone",
        "false",
        "api_mt_assume_interference_hc",
    ),
    (
        "logic_deps_top",
        "mt_logic_assign_deps_hc",
        "| None -> tz_bottom",
        "| None -> tz_top",
        "api_mt_logic_assign_deps_hc",
    ),
    ("logic_deps_drop_direct", "collect_logic_deps_hc", "(z0 :: from_acc)", "from_acc", "api_mt_logic_assign_deps_hc"),
    ("mt_join_hc_left", "mt_join_hc", "MTMap (mt_join_map_hc h m1 m2)", "MTMap m1", "api_mt_join_hc"),
    (
        "tz_join_hc_left",
        "tz_join_hc",
        "TZMap (pt_join_hc intern feq veq (fun _ -> itv_join_op) m1 m2)",
        "TZMap m1",
        "api_tz_join_hc",
    ),
    ("tz_narrow_self", "api_tz_narrow_hc", "h.thc_val_eq_itv z1 z2", "h.thc_val_eq_itv z1 z1", "api_tz_narrow_hc"),
    ("tz_diff_swapped", "tz_diff_hc", "itv_diff_op s1 s2", "itv_diff_op s2 s1", "api_tz_diff_hc"),
    (
        "tz_included_swapped",
        "tz_is_included_hc",
        "(itv_is_included s1 s2)",
        "(itv_is_included s2 s1)",
        "api_tz_is_included_hc",
    ),
    (
        "tz_intersects_self",
        "api_tz_intersects_hc",
        "h.thc_val_eq_itv z1 z2",
        "h.thc_val_eq_itv z1 z1",
        "api_tz_intersects_hc",
    ),
    ("tz_add_ignored", "tz_add_hc", "TZMap (pt_add_hc intern b s m)", "TZMap m", "api_tz_add_hc"),
    ("zone_memb_false", "tzone_memb", "| Some s -> itv_memb p s", "| Some _ -> false", "api_zone_memb"),
)

# result type of an operation -> (label, wrong value); `{orig}` is the operation applied to its arguments
WRONG_RESULTS: dict[str, tuple[tuple[str, str], ...]] = {
    "bool": (("negated", "not ({orig})"),),
    "taint_kind": (("flipped", "(match {orig} with Untainted -> Direct | _ -> Untainted)"),),
    "single_taint_state": (("empty", "(ignore ({orig}); ts_empty)"), ("top", "(ignore ({orig}); ts_top)")),
    "multi_taint_state": (("empty", "(ignore ({orig}); MTMap Empty)"), ("top", "(ignore ({orig}); MTTop)")),
    "tzone": (("bottom", "(ignore ({orig}); tz_bottom)"), ("top", "(ignore ({orig}); tz_top)")),
    "stmt_set": (
        ("empty", "(ignore ({orig}); ss_empty)"),
        ("one", "(ignore ({orig}); ss_add Zarith_shim.z_one ss_empty)"),
    ),
    "taint_lmb": (
        ("bottom", "(ignore ({orig}); api_tlmb_bottom)"),
        ("top", "(ignore ({orig}); api_tlmb_top)"),
    ),
}

STANDALONE_MAIN = r"""
let () =
  let cases = int_of_string (try Sys.getenv "CASES" with Not_found -> "200") in
  let seed = int_of_string (try Sys.getenv "SEED" with Not_found -> "42") in
  let (_, lat_fails, _, ni_fails) = run_taint_core_lattice_and_ni ~seed ~cases in
  let contrasts = run_part_e_bug_contrasts () in
  let contrast_fails = List.length (List.filter (fun (_, _, up, fx) -> not (up && fx)) contrasts) in
  ignore (run_part_e_operation_checks ~seed ~cases);
  Printf.printf "SUITES lattice_law=%d non_interference=%d defect_contrast=%d\n" lat_fails ni_fails contrast_fails;
  Hashtbl.iter (fun (op, kind) (_, f) -> if !f > 0 then Printf.printf "FAIL %s %s\n" op kind) op_checks
"""

RUN_SH = r"""set -u
cd "$(dirname "$0")"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || exit 3
while read -r name; do
  [ -n "$name" ] || continue
  rm -rf b && mkdir b && cp zarith_shim.* taint_diff_rocq.mli standalone.ml "mut/$name/taint_diff_rocq.ml" b/
  if ! (cd b && ocamlfind ocamlopt -package zarith -w -a -c taint_diff_rocq.mli taint_diff_rocq.ml \
        && ocamlfind ocamlopt -package zarith -w -a -c standalone.ml \
        && ocamlfind ocamlopt -package zarith -linkpkg zarith_shim.cmx taint_diff_rocq.cmx standalone.cmx \
             -o standalone) > b/build.log 2>&1; then
    echo "MUTANT $name does_not_compile"
    continue
  fi
  (cd b && timeout 300 ./standalone > run.log 2>&1); rc=$?
  suites=$(grep -m1 '^SUITES ' b/run.log | cut -d' ' -f2-)
  failing=$(grep '^FAIL ' b/run.log | awk '{print $2 ":" $3}' | sort -u | tr '\n' ',')
  echo "MUTANT $name rc=$rc ${suites:-no_summary} failing=$failing"
done < mutants.txt
"""


def probe_definition(src: str, name: str) -> str:
    start = src.index(f"\nlet {name} ")
    end = src.find("\nlet ", start + 1)
    return src[start : end if end != -1 else len(src)]


def suite_lists(probe: str) -> dict[str, list[str]]:
    return {suite: re.findall(r'"(api_[A-Za-z0-9_]+)"', probe_definition(probe, f"{suite}_ops")) for suite in SUITES}


def standalone_program(probe: str) -> str:
    start = probe.index("(* Part E: Extracted verified Taint_diff_rocq")
    start = probe.rindex("(* ====", 0, start)
    end = probe.index("(* Main entry point")
    end = probe.rindex("(* ====", 0, end)
    header = "module T = Taint_diff_rocq\nmodule ZS = Zarith_shim\n\nlet z_of_int n = Z.of_int n\n\n"
    return header + probe[start:end] + STANDALONE_MAIN


def signatures(mli: str) -> dict[str, str]:
    found = re.finditer(r"^val (api_\w+) :(.*?)(?=^\(\*\*|^val |^type |\Z)", mli, re.S | re.M)
    return {m.group(1): " ".join(m.group(2).split()) for m in found}


def split_arrows(sig: str) -> list[str]:
    parts, depth, cur, i = [], 0, "", 0
    while i < len(sig):
        if sig[i] == "(":
            depth += 1
        elif sig[i] == ")":
            depth -= 1
        if depth == 0 and sig.startswith("->", i):
            parts.append(cur.strip())
            cur, i = "", i + 2
            continue
        cur += sig[i]
        i += 1
    parts.append(cur.strip())
    return parts


def body_mutant(core: str, function: str, old: str, new: str) -> str:
    m = re.search(rf"^let (?:rec )?{re.escape(function)}\b", core, re.M)
    if m is None:
        raise SystemExit(f"no definition of {function} in the extracted module")
    nxt = core.find("\n(** val ", m.start())
    end = nxt if nxt != -1 else len(core)
    # the text is matched on one line: the extraction wraps where it likes
    body = " ".join(core[m.start() : end].split())
    wanted = " ".join(old.split())
    if wanted not in body:
        raise SystemExit(f"{function}: text to change not found: {old!r}")
    return core[: m.start()] + body.replace(wanted, new, 1) + "\n" + core[end:]


def result_mutants(core: str, sigs: dict[str, str], op: str) -> list[tuple[str, str]]:
    parts = split_arrows(sigs[op])
    args = " ".join(f"a{i}" for i in range(len(parts) - 1))
    orig = f"{op} {args}".strip()
    mutants = []
    for label, wrong in WRONG_RESULTS.get(parts[-1], ()):
        value = wrong.format(orig=orig)
        definition = f"\nlet {op} = fun {args} -> {value}\n" if args else f"\nlet {op} = {value}\n"
        mutants.append((f"{op}__{label}", core + definition))
    return mutants


def generate(out: Path) -> int:
    probe = PROBE.read_text(encoding="utf-8")
    core = EXTRACTED_ML.read_text(encoding="utf-8")
    sigs = signatures(EXTRACTED_MLI.read_text(encoding="utf-8"))
    out.mkdir(parents=True, exist_ok=True)
    (out / "standalone.ml").write_text(standalone_program(probe), encoding="utf-8", newline="\n")
    (out / "zarith_shim.ml").write_text(ZARITH_SHIM.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    (out / "taint_diff_rocq.mli").write_text(EXTRACTED_MLI.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    (out / "run.sh").write_text(RUN_SH, encoding="utf-8", newline="\n")
    names = []

    def write(name: str, text: str) -> None:
        (out / "mut" / name).mkdir(parents=True, exist_ok=True)
        (out / "mut" / name / "taint_diff_rocq.ml").write_text(text, encoding="utf-8", newline="\n")
        names.append(name)

    for name, function, old, new, _ in BODY_MUTANTS:
        write(f"body__{name}", body_mutant(core, function, old, new))
    listed = sorted({op for ops in suite_lists(probe).values() for op in ops})
    without = [op for op in listed if not result_mutants(core, sigs, op)]
    if without:
        raise SystemExit(f"no wrong result is defined for the result type of: {without}")
    for op in listed:
        for name, text in result_mutants(core, sigs, op):
            write(f"result__{name}", text)
    (out / "mutants.txt").write_text("\n".join(names) + "\n", encoding="utf-8", newline="\n")
    print(f"{len(names)} mutants written to {out} ({len(BODY_MUTANTS)} body, {len(names) - len(BODY_MUTANTS)} result)")
    return 0


def check(log: Path) -> int:
    probe = PROBE.read_text(encoding="utf-8")
    runs: dict[str, dict[str, object]] = {}
    for line in log.read_text(encoding="utf-8", errors="replace").splitlines():
        if not line.startswith("MUTANT "):
            continue
        fields = line.split()
        name = fields[1]
        if "does_not_compile" in fields or "no_summary" in fields:
            runs[name] = {"compiled": "does_not_compile" not in fields, "suites": {}, "failing": set()}
            continue
        suites = {k: int(v) for k, v in (f.split("=") for f in fields if f.split("=")[0] in SUITES)}
        failing = next((f[len("failing=") :] for f in fields if f.startswith("failing=")), "")
        pairs = {tuple(item.split(":")) for item in failing.split(",") if item}
        runs[name] = {"compiled": True, "suites": suites, "failing": pairs}

    unmet: list[str] = []
    for name, _, _, _, op in BODY_MUTANTS:
        run = runs.get(f"body__{name}")
        if run is None or not run["compiled"]:
            unmet.append(f"body mutant {name}: not run")
        elif not any((op, kind) in run["failing"] for kind in OWN_KINDS):  # type: ignore[operator]
            unmet.append(f"body mutant {name}: no assertion of {op} fails")
    pairs_checked = 0
    for suite, ops in suite_lists(probe).items():
        for op in ops:
            pairs_checked += 1
            mine = [run for name, run in runs.items() if name.startswith(f"result__{op}__")]
            if not mine:
                unmet.append(f"{op} in {suite}_ops: no result mutant was run")
            elif not any(run["suites"].get(suite, 0) > 0 for run in mine):  # type: ignore[union-attr]
                unmet.append(f"{op} in {suite}_ops: no wrong result of {op} makes the suite fail")
    summary = {
        "mutants_run": len(runs),
        "not_compiled": sorted(name for name, run in runs.items() if not run["compiled"]),
        "body_mutants": len(BODY_MUTANTS),
        "suite_list_entries": pairs_checked,
        "unmet": unmet,
    }
    print(json.dumps(summary, indent=2))
    return 1 if unmet or summary["not_compiled"] else 0


def main(argv: list[str]) -> int:
    if len(argv) == 3 and argv[1] == "generate":
        return generate(Path(argv[2]))
    if len(argv) == 3 and argv[1] == "check":
        return check(Path(argv[2]))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
