#!/usr/bin/env python3
"""Wrong-result mutants of the extracted Model_core, for the checks diff_probe.ml runs on fifty operations.

The probe checks each exported operation through run_case.  For the fifty operations listed in MUTANTS (the
extended locations, the bit offsetmaps and the per-base steps of Lmap_bitwise and Lmap), this script tests that
those checks can fail: it replaces the operation by one that returns a wrong value of its result type and looks at
whether the probe then reports a failure of the extraction track on that operation.

    op_check_mutants.py generate OUT   writes, for an offline container with Frama-C: the probe, the extraction,
                                       one changed copy of model_core_rocq.ml per mutant, and run.sh, which runs the
                                       unchanged extraction first and then each mutant, one report per run in
                                       reports/ (NAME.json)
    op_check_mutants.py check DIR      reads the reports; exit code 1 when the unchanged run is not clean or a
                                       mutant leaves its operation without a failure

A mutant is appended at the end of the module: the later binding is the one the interface exports.  Nothing here
is part of run_diff.sh: the changed copies exist only in OUT.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

STAGE = Path(__file__).resolve().parent.parent
DIFF = STAGE / "diff"
CORE_ML = STAGE / "rocq" / "extracted" / "model_diff_rocq.ml"
CORE_MLI = STAGE / "rocq" / "extracted" / "model_diff_rocq.mli"
ZARITH_SHIM = STAGE / "rocq" / "zarith_shim.ml"
INPUTS = (DIFF / "diff_probe.ml", DIFF / "c99_model_oracle.c")
BASELINE = "baseline"

# operation -> (label, wrong value).  {orig} is the operation applied to its arguments a0, a1, ...
MUTANTS: dict[str, tuple[tuple[str, str], ...]] = {
    # extended locations
    "api_addr_to_ext": (("empty", "(ignore ({orig}); ABExtMap [])"),),
    "api_loc_to_ext": (("empty", "{{ ({orig}) with loc_ext_addr = ABExtMap [] }}"),),
    "api_loc_is_valid_ext": (("negated", "not ({orig})"),),
    "api_loc_valid_part_ext": (("empty", "{{ ({orig}) with loc_ext_addr = ABExtMap [] }}"),),
    "api_loc_cardinal_zero_or_one_ext": (("negated", "not ({orig})"),),
    "api_loc_valid_cardinal_zero_or_one_ext": (("negated", "not ({orig})"),),
    "api_loc_filter_base_ext": (("empty", "{{ ({orig}) with loc_ext_addr = ABExtMap [] }}"),),
    "api_loc_overlaps_ext": (("negated", "not ({orig})"),),
    "api_loc_enumerate_bits_ext": (("empty", "(ignore ({orig}); ZMap [])"),),
    "api_loc_enumerate_bits_under_ext": (("over", "(ignore ({orig}); api_loc_enumerate_bits_ext a0 a2)"),),
    "api_loc_enumerate_valid_bits_ext": (("empty", "(ignore ({orig}); ZMap [])"),),
    "api_loc_enumerate_valid_bits_under_ext": (
        ("over", "(ignore ({orig}); api_loc_enumerate_valid_bits_ext a0 a1 a2 a3)"),
    ),
    # bit offsetmaps
    "api_bo_add_binding_ival": (("bottom", "(ignore ({orig}); Bottom)"),),
    "api_bo_is_single_interval": (("negated", "not ({orig})"),),
    "api_bo_single_interval_value": (("none", "(ignore ({orig}); None)"),),
    "api_bo_is_same_value": (("negated", "not ({orig})"),),
    # Lmap_bitwise: per-base steps and Top/Bottom wrappers
    "api_lmb_join_base_step": (("left", "(ignore ({orig}); a2)"),),
    "api_lmb_is_included_base_step": (("negated", "not ({orig})"),),
    "api_lmb_add_binding_base_step": (("unchanged", "(ignore ({orig}); a4)"),),
    "api_lmb_find_base_step": (("acc", "(ignore ({orig}); a3)"),),
    "api_lmb_top_bot_is_bottom": (("negated", "not ({orig})"),),
    "api_lmb_top_bot_is_empty": (("negated", "not ({orig})"),),
    "api_lmb_top_bot_join": (("top", "(ignore ({orig}); LMTop)"),),
    "api_lmb_top_bot_is_included": (("negated", "not ({orig})"),),
    "api_lmb_top_bot_add_base": (("unchanged", "(ignore ({orig}); a1)"),),
    "api_lmb_top_bot_remove_base": (("unchanged", "(ignore ({orig}); a1)"),),
    "api_lmb_top_bot_filter_base": (("unchanged", "(ignore ({orig}); a1)"),),
    "api_lmb_top_bot_map": (("unchanged", "(ignore ({orig}); a1)"),),
    # Lmap: Top/Bottom wrappers, per-base decisions and steps
    "api_lm_is_top": (("negated", "not ({orig})"),),
    "api_lm_is_bottom": (("negated", "not ({orig})"),),
    "api_lm_is_reachable": (("negated", "not ({orig})"),),
    "api_lm_is_empty_map": (("negated", "not ({orig})"),),
    "api_lm_join_top_bot": (("left", "(ignore ({orig}); a2)"),),
    "api_lm_is_included_top_bot": (("negated", "not ({orig})"),),
    "api_lm_narrow_top_bot": (("left", "(ignore ({orig}); a2)"),),
    "api_lm_widen_top_bot": (("right", "(ignore ({orig}); a2)"),),
    "api_lm_merge_top_bot": (("into", "(ignore ({orig}); a1)"),),
    "api_lm_find_base_or_default": (("top", "(ignore ({orig}); LMLTop)"),),
    "api_lm_decide_join_base": (("left", "(ignore ({orig}); a5)"),),
    "api_lm_decide_widen_base": (("left", "(ignore ({orig}); a5)"),),
    "api_lm_decide_is_included_base": (("negated", "not ({orig})"),),
    "api_lm_decide_narrow_base": (("bottom", "(ignore ({orig}); LMNBottom)"),),
    "api_lm_add_base_step": (("remove", "(ignore ({orig}); LMRemove)"),),
    "api_lm_remove_base_step": (("unchanged", "(ignore ({orig}); a1)"),),
    "api_lm_filter_base_step": (("unchanged", "(ignore ({orig}); a1)"),),
    "api_lm_find_step": (("acc", "(ignore ({orig}); a3)"),),
    "api_lm_copy_offsetmap_step": (("acc", "(ignore ({orig}); a3)"),),
    "api_lm_add_binding_step": (("keep", "(let (h, _) = {orig} in (h, LMKeep))"),),
    "api_lm_paste_offsetmap_step": (("keep", "(let (h, _) = {orig} in (h, LMKeep))"),),
    "api_lm_finalize_binding": (
        ("reachable", "(ignore ({orig}); LMMap a1)"),
        ("swapped", "(ignore ({orig}); if a0 then LMBottom else LMMap a1)"),
    ),
}

RUN_SH = r"""set -u
cd "$(dirname "$0")"
export DIFF_SEED="${DIFF_SEED:-42}" DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-60}"
PKGS="frama-c.kernel,zarith,unix"
mkdir -p b reports
gcc -std=c99 -O2 -Wall -Wextra -Werror c99_model_oracle.c -o b/c99 && ./b/c99 > b/c99.txt || exit 3
export C99_ORACLE_FILE="$PWD/b/c99.txt"
grep -oE '^val api_[A-Za-z0-9_]+' model_core_rocq.mli | sed 's/^val //' | grep -v '^api_exported_ops$' > b/api_ops.txt
export DIFF_API_OPS_FILE="$PWD/b/api_ops.txt"
cp zarith_shim.ml model_core_rocq.mli diff_probe.ml b/
printf 'int model_diff_dummy(void) { return 0; }\n' > b/dummy.c
# the interface is opaque: the probe is compiled once and linked with each changed implementation
if ! (cd b && ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
      && ocamlfind ocamlopt -package zarith -opaque -c model_core_rocq.mli \
      && ocamlfind ocamlopt -package "$PKGS" -c diff_probe.ml) > b/build.log 2>&1; then
  tail -n 30 b/build.log
  exit 3
fi
run_one() {
  cp "$2" b/model_core_rocq.ml
  if ! (cd b && ocamlfind ocamlopt -package zarith -opaque -w -a -c model_core_rocq.ml \
        && ocamlfind ocamlopt -package "$PKGS" -shared zarith_shim.cmx model_core_rocq.cmx diff_probe.cmx \
             -o probe.cmxs) > b/mutant.log 2>&1; then
    echo "MUTANT $1 does_not_compile"
    tail -n 10 b/mutant.log
    return
  fi
  DIFF_OUT="$PWD/reports/$1.json" timeout 600 frama-c -load-module b/probe.cmxs b/dummy.c > b/run.log 2>&1
  echo "MUTANT $1 rc=$?"
}
run_one baseline model_core_rocq.ml
while read -r name; do
  [ -n "$name" ] || continue
  run_one "$name" "mut/$name/model_core_rocq.ml"
done < mutants.txt
"""


def signatures(mli: str) -> dict[str, str]:
    found = re.finditer(r"^val (api_\w+) :(.*?)(?=^\(\*\*|^val |^type |\Z)", mli, re.S | re.M)
    return {m.group(1): " ".join(m.group(2).split()) for m in found}


def arity(sig: str) -> int:
    depth, arrows, i = 0, 0, 0
    while i < len(sig):
        if sig[i] == "(":
            depth += 1
        elif sig[i] == ")":
            depth -= 1
        elif depth == 0 and sig.startswith("->", i):
            arrows += 1
            i += 2
            continue
        i += 1
    return arrows


def mutants(sigs: dict[str, str]) -> list[tuple[str, str, str]]:
    """(name, operation, definition appended to the core)"""
    out = []
    for op, wrongs in MUTANTS.items():
        if op not in sigs:
            raise SystemExit(f"{op} is not exported by the extraction")
        args = " ".join(f"a{i}" for i in range(arity(sigs[op])))
        orig = f"{op} {args}"
        for label, wrong in wrongs:
            out.append((f"result__{op}__{label}", op, f"\nlet {op} = fun {args} -> {wrong.format(orig=orig)}\n"))
    return out


def generate(out: Path) -> int:
    core = CORE_ML.read_text(encoding="utf-8")
    mli = CORE_MLI.read_text(encoding="utf-8")
    out.mkdir(parents=True, exist_ok=True)
    for src in (*INPUTS, ZARITH_SHIM):
        (out / src.name).write_text(src.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    (out / "model_core_rocq.ml").write_text(core, encoding="utf-8", newline="\n")
    (out / "model_core_rocq.mli").write_text(mli, encoding="utf-8", newline="\n")
    (out / "run.sh").write_text(RUN_SH, encoding="utf-8", newline="\n")
    names = []
    for name, _, definition in mutants(signatures(mli)):
        (out / "mut" / name).mkdir(parents=True, exist_ok=True)
        (out / "mut" / name / "model_core_rocq.ml").write_text(core + definition, encoding="utf-8", newline="\n")
        names.append(name)
    (out / "mutants.txt").write_text("\n".join(names) + "\n", encoding="utf-8", newline="\n")
    print(f"{len(names)} mutants of {len(MUTANTS)} operations written to {out}")
    return 0


def extraction_failures(report: dict[str, object], op: str) -> int | None:
    for entry in report.get("per_op", []):  # type: ignore[union-attr]
        if entry["op"] == op:
            mc = entry["model_core"]
            return int(mc["wf_failures"]) + int(mc["soundness_failures"]) + int(mc["crashes"])
    return None


def check(reports: Path) -> int:
    sigs = signatures(CORE_MLI.read_text(encoding="utf-8"))
    unmet: list[str] = []
    base_path = reports / f"{BASELINE}.json"
    if not base_path.is_file():
        unmet.append("the unchanged extraction produced no report")
    else:
        base = json.loads(base_path.read_text(encoding="utf-8"))
        if base.get("passed") is not True:
            unmet.append("the unchanged extraction does not pass")
        for op in MUTANTS:
            if extraction_failures(base, op) != 0:
                unmet.append(f"{op}: not clean on the unchanged extraction")
    detected = 0
    runs = mutants(sigs)
    for name, op, _ in runs:
        path = reports / f"{name}.json"
        if not path.is_file():
            unmet.append(f"{name}: no report (not compiled or not run)")
            continue
        failures = extraction_failures(json.loads(path.read_text(encoding="utf-8")), op)
        if not failures:
            unmet.append(f"{name}: no failure of {op}")
        else:
            detected += 1
    summary = {"operations": len(MUTANTS), "mutants": len(runs), "detected": detected, "unmet": unmet}
    print(json.dumps(summary, indent=2))
    return 1 if unmet else 0


def main(argv: list[str]) -> int:
    if len(argv) == 3 and argv[1] == "generate":
        return generate(Path(argv[2]))
    if len(argv) == 3 and argv[1] == "check":
        return check(Path(argv[2]))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
