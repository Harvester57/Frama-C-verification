#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

mkdir -p extracted

ROCQ_FILES=(
  FvalFloat.v
  FvalSpec.v
  FvalLattice.v
  FvalArith.v
  FvalBackward.v
  FvalCast.v
  FvalExt.v
  FvalBits.v
  NegativeWitnesses.v
  FvalApi.v
  FvalCompCertBridge.v
  Extract.v
  ExtractDiff.v
)

echo "[1/6] Checking for forbidden proof holes (Admitted, Axiom, Parameter, Conjecture, Variable)..."
python3 - "${ROCQ_FILES[@]}" <<'PY'
import pathlib, re, sys

def strip_coq_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == chr(10):
                out.append(chr(10))
            i += 1
    return "".join(out)

pat = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable)\b")
hits = []
for fname in sys.argv[1:]:
    text = strip_coq_comments(pathlib.Path(fname).read_text(encoding="utf-8"))
    for lineno, line in enumerate(text.splitlines(), 1):
        m = pat.search(line)
        if m:
            hits.append(f"{fname}:{lineno}: {line.strip()}")
if hits:
    print("ERROR: Found forbidden proof hole or axiom declaration:")
    for h in hits:
        print("  " + h)
    sys.exit(1)
print(f"  Verified: 0 forbidden proof holes across {len(sys.argv) - 1} .v files.")
PY

echo "[2/6] Running clean offline Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 build and extraction via dune in isolated workspace..."
WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
ASSUMP_JSON="$(mktemp)"
cleanup() {
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$ASSUMP_JSON" "${PARITY_JSON:-}"
}
trap cleanup EXIT

cp -f dune dune-project "${ROCQ_FILES[@]}" "$WORK_DIR/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  dune build --build-dir "$BUILD_DIR"
) >"$BUILD_LOG" 2>&1 || {
  cat "$BUILD_LOG"
  exit 1
}
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round(($END_NS - $START_NS) / 1e9, 3))")"
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

echo "[3/6] Verifying Print Assumptions outputs..."
python3 - Extract.v "$BUILD_LOG" "$ASSUMP_JSON" <<'PY'
import json, pathlib, re, sys

extract_text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
log_lines = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8").splitlines()
out_path = pathlib.Path(sys.argv[3])

expected_thms = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.]+)\.\s*$", extract_text, re.M)
if not expected_thms:
    sys.exit("ERROR: No Print Assumptions directives found in Extract.v")

ALLOWED_REALS_AXIOMS = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}

MUST_BE_CLOSED = {
    # All 32 FvalSpec theorems
    "FvalSpec.nan_wf", "FvalSpec.nan_sound",
    "FvalSpec.pos_infinity_wf", "FvalSpec.pos_infinity_sound",
    "FvalSpec.neg_infinity_wf", "FvalSpec.neg_infinity_sound",
    "FvalSpec.singleton_wf", "FvalSpec.singleton_sound",
    "FvalSpec.inject_wf", "FvalSpec.inject_sound", "FvalSpec.inject_bottom_spec",
    "FvalSpec.top_wf", "FvalSpec.top_sound",
    "FvalSpec.top_finite_wf", "FvalSpec.top_finite_sound",
    "FvalSpec.add_nan_wf", "FvalSpec.add_nan_sound",
    "FvalSpec.add_pos_infinity_wf", "FvalSpec.add_pos_infinity_sound",
    "FvalSpec.add_neg_infinity_wf", "FvalSpec.add_neg_infinity_sound",
    "FvalSpec.is_finite_sound", "FvalSpec.is_infinite_sound",
    "FvalSpec.is_not_nan_sound", "FvalSpec.is_negative_sound",
    "FvalSpec.contains_pos_zero_sound", "FvalSpec.contains_neg_zero_sound",
    "FvalSpec.contains_a_zero_sound", "FvalSpec.contains_non_zero_sound",
    "FvalSpec.contains_pos_infinity_sound", "FvalSpec.contains_neg_infinity_sound",
    "FvalSpec.contains_nan_sound",
    # All 9 FvalLattice theorems
    "FvalLattice.is_included_sound", "FvalLattice.is_included_complete",
    "FvalLattice.join_wf", "FvalLattice.join_sound",
    "FvalLattice.narrow_wf", "FvalLattice.narrow_sound", "FvalLattice.narrow_complete",
    "FvalLattice.widen_wf", "FvalLattice.widen_sound",
    # 12 discrete FvalArith theorems
    "FvalArith.neg_wf", "FvalArith.neg_sound",
    "FvalArith.abs_wf", "FvalArith.abs_sound",
    "FvalArith.floor_wf", "FvalArith.floor_sound",
    "FvalArith.ceil_wf", "FvalArith.ceil_sound",
    "FvalArith.trunc_wf", "FvalArith.trunc_sound",
    "FvalArith.round_wf", "FvalArith.round_sound",
    # 11 discrete FvalBackward theorems
    "FvalBackward.forward_comp_sound",
    "FvalBackward.backward_comp_left_true_wf", "FvalBackward.backward_comp_left_false_wf",
    "FvalBackward.backward_comp_left_true_sound", "FvalBackward.backward_comp_left_false_sound",
    "FvalBackward.backward_is_nan_wf", "FvalBackward.backward_is_nan_sound",
    "FvalBackward.backward_is_infinite_wf", "FvalBackward.backward_is_infinite_sound",
    "FvalBackward.backward_is_finite_wf", "FvalBackward.backward_is_finite_sound",
    # 6 discrete FvalCast theorems
    "FvalCast.forward_cast_id_wf", "FvalCast.forward_cast_id_sound",
    "FvalCast.backward_cast_id_wf", "FvalCast.backward_cast_id_sound",
    "FvalCast.cast_float_to_int_wf", "FvalCast.cast_float_to_int_sound",
    # 4 discrete core NegativeWitnesses refutations
    "NegativeWitnesses.refute_buggy_backward_cast_d2s",
    "NegativeWitnesses.refute_buggy_backward_cast_d2s_pos_inf",
    "NegativeWitnesses.refute_buggy_backward_add",
    "NegativeWitnesses.refute_buggy_backward_sub",
    # 17 discrete FvalExt theorems (predicates + flt_next_frama / flt_prev_frama)
    "FvalExt.is_singleton_sound",
    "FvalExt.has_greater_min_bound_spec",
    "FvalExt.has_greater_min_bound_antisym",
    "FvalExt.has_smaller_max_bound_spec",
    "FvalExt.has_smaller_max_bound_antisym",
    "FvalExt.flt_next_frama_pos_inf",
    "FvalExt.flt_next_frama_neg_inf",
    "FvalExt.flt_prev_frama_pos_inf",
    "FvalExt.flt_prev_frama_neg_inf",
    "FvalExt.flt_next_frama_neg_zero",
    "FvalExt.flt_next_frama_pos_zero",
    "FvalExt.flt_prev_frama_pos_zero",
    "FvalExt.flt_prev_frama_neg_zero",
    "FvalExt.flt_next_frama_finite_gt",
    "FvalExt.flt_next_frama_adjacent",
    "FvalExt.flt_prev_frama_finite_lt",
    "FvalExt.flt_prev_frama_adjacent",
    # 4 discrete FvalBits theorems (wf + disjointness)
    "FvalBits.bits_of_float32_list_wf",
    "FvalBits.bits_of_float32_list_disjoint",
    "FvalBits.bits_of_float64_list_wf",
    "FvalBits.bits_of_float64_list_disjoint",
    # 18 discrete FvalCompCertBridge theorems (neg, abs, comparisons, float-to-int)
    "FvalCompCertBridge.compcert_float_neg_sound",
    "FvalCompCertBridge.compcert_float_abs_sound",
    "FvalCompCertBridge.compcert_float32_neg_sound",
    "FvalCompCertBridge.compcert_float32_abs_sound",
    "FvalCompCertBridge.compcert_float_forward_comp_sound",
    "FvalCompCertBridge.compcert_float_backward_comp_left_true_sound",
    "FvalCompCertBridge.compcert_float_backward_comp_left_false_sound",
    "FvalCompCertBridge.compcert_float32_forward_comp_sound",
    "FvalCompCertBridge.compcert_float32_backward_comp_left_true_sound",
    "FvalCompCertBridge.compcert_float32_backward_comp_left_false_sound",
    "FvalCompCertBridge.compcert_float_to_int_sound",
    "FvalCompCertBridge.compcert_float_to_intu_sound",
    "FvalCompCertBridge.compcert_float_to_long_sound",
    "FvalCompCertBridge.compcert_float_to_longu_sound",
    "FvalCompCertBridge.compcert_float32_to_int_sound",
    "FvalCompCertBridge.compcert_float32_to_intu_sound",
    "FvalCompCertBridge.compcert_float32_to_long_sound",
    "FvalCompCertBridge.compcert_float32_to_longu_sound",
}

blocks = []
i = 0
n = len(log_lines)
ax_pat = re.compile(r"^([A-Za-z0-9_.']+)\s*:")
while i < n:
    line = log_lines[i]
    if line == "Closed under the global context":
        blocks.append(("closed", []))
        i += 1
    elif line == "Axioms:":
        axioms = []
        i += 1
        while i < n:
            cur = log_lines[i]
            if cur == "Closed under the global context" or cur == "Axioms:":
                break
            if cur.startswith("File ") or cur.startswith("Warning:"):
                break
            if cur and not cur[0].isspace():
                m = ax_pat.match(cur)
                if m:
                    axioms.append(m.group(1))
                else:
                    break
            i += 1
        blocks.append(("axioms", axioms))
    else:
        i += 1

if len(blocks) != len(expected_thms):
    sys.exit(
        f"ERROR: Expected {len(expected_thms)} Print Assumptions blocks, parsed {len(blocks)}"
    )

closed_count = 0
reals_only_count = 0
unexpected = []
non_closed_discrete = []

for thm, (kind, axioms) in zip(expected_thms, blocks):
    if kind == "closed":
        closed_count += 1
    else:
        if thm in MUST_BE_CLOSED:
            non_closed_discrete.append((thm, axioms))
        bad = [a for a in axioms if a not in ALLOWED_REALS_AXIOMS]
        if bad:
            unexpected.append({"theorem": thm, "axioms": bad})
        else:
            reals_only_count += 1

if non_closed_discrete:
    print("ERROR: Discrete theorems unexpectedly depend on axioms:")
    for thm, axs in non_closed_discrete:
        print(f"  {thm}: {axs}")
    sys.exit(1)

if unexpected:
    print("ERROR: Unexpected axioms detected outside Stdlib.Reals allowlist:")
    for item in unexpected:
        print(f"  {item}")
    sys.exit(1)

summary = {
    "assumptions_checked": len(expected_thms),
    "closed_under_global_context_count": closed_count,
    "stdlib_reals_only_count": reals_only_count,
    "allowed_stdlib_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(expected_thms)} theorems: "
    f"{closed_count} Closed under the global context, "
    f"{reals_only_count} Stdlib.Reals-only (4 standard axioms), 0 unexpected axioms."
)
PY

echo "[4/6] Copying extracted OCaml files, checking zero Obj.magic / zero assert false and Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (fval_core_rocq); ExtractDiff.v extracts what the
# differential harness links (fval_diff_rocq): the same operations and those no Frama-C file calls.
python3 - "$BUILD_DIR/default" <<'PY'
import pathlib, sys

for name in ("fval_core_rocq.ml", "fval_core_rocq.mli", "fval_diff_rocq.ml", "fval_diff_rocq.mli"):
    src_s, dst_s = f"{sys.argv[1]}/{name}", f"extracted/{name}"
    if not pathlib.Path(src_s).is_file():
        sys.exit(f"ERROR: extraction did not produce {name}")
    text = pathlib.Path(src_s).read_text(encoding="utf-8").replace(chr(13) + chr(10), chr(10))
    pathlib.Path(dst_s).write_text(text, encoding="utf-8", newline=chr(10))
    if "Obj.magic" in text:
        sys.exit(f"ERROR: Found Obj.magic in {dst_s}")
    if dst_s.endswith(".ml") and "assert false" in text:
        sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
print("  Verified: 0 Obj.magic and 0 assert false in extracted/fval_{core,diff}_rocq.{ml,mli} (LF).")
PY
EXTRA_EXTRACTED="$(ls extracted | grep -Ev '^fval_(core|diff)_rocq\.mli?$' || true)"
if [ -n "$EXTRA_EXTRACTED" ]; then
  echo "ERROR: unexpected files in extracted/: $EXTRA_EXTRACTED" >&2
  exit 1
fi
PARITY_JSON="$(mktemp)"
python3 - "$PARITY_JSON" <<'PARITY'
import json, pathlib, re, sys

def strip_coq_comments(text):
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)

def directives(name):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    sentences = [" ".join(s.split()) for s in re.split(r"\.\s*\n", text)]
    return [s for s in sentences if s.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

for name in ("Extract.v", "ExtractDiff.v"):
    text = pathlib.Path(name).read_text(encoding="utf-8")
    if re.search(r"^\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s", text, re.M):
        sys.exit(f"ERROR: {name} must not state theorems or lemmas")
if re.search(r"^\s*Print\s+Assumptions\b", pathlib.Path("ExtractDiff.v").read_text(encoding="utf-8"), re.M):
    sys.exit("ERROR: the axiom audit (Print Assumptions) belongs to Extract.v")
core_directives = directives("Extract.v")
if not core_directives or core_directives != directives("ExtractDiff.v"):
    sys.exit("ERROR: Extract.v and ExtractDiff.v state different extraction directives")

def blocks(text):
    return [b.strip("\n") for b in text.split("\n\n") if b.strip()]

shared = {}
for ext in ("ml", "mli"):
    core = blocks(pathlib.Path(f"extracted/fval_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(blocks(pathlib.Path(f"extracted/fval_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of fval_core_rocq.{ext} are not in fval_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

def roots(name):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    body = re.search(r'Extraction\s+"[^"]+"(.*)$', text, re.S).group(1).strip()
    assert body.endswith("."), name
    return body[:-1].split()

pathlib.Path(sys.argv[1]).write_text(json.dumps({
    "directives": len(core_directives),
    "core_blocks_in_diff_module": shared,
    "core_operations": len(roots("Extract.v")),
    "diff_operations": len(roots("ExtractDiff.v")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of fval_core_rocq found verbatim in fval_diff_rocq.")
PARITY

echo "[5/6] Compiling C99 shim + Zarith/Float shims + both extractions + 55-op FVAL_CORE / 58-op FVAL_DIFF signatures & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f extracted/fval_core_rocq.ml "$TMP_COMPILE/fval_core_rocq.ml"
cp -f extracted/fval_core_rocq.mli "$TMP_COMPILE/fval_core_rocq.mli"
cp -f extracted/fval_diff_rocq.ml "$TMP_COMPILE/fval_diff_rocq.ml"
cp -f extracted/fval_diff_rocq.mli "$TMP_COMPILE/fval_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" <<'PY'
import pathlib, sys

code = """module type FVAL_CORE = sig
  type fprec = Single | Double
  type fval = FNaN | FItv of float * float * bool
  type 'a or_bottom = Bottom | Value of 'a
  type relation = Lt | Le | Gt | Ge | Eq | Ne
  type truth = True | False | Unknown

  (* 22 lattice & predicate ops *)
  val nan : fval
  val pos_infinity : fprec -> fval
  val neg_infinity : fprec -> fval
  val singleton : fprec -> float -> fval
  val inject : fprec -> bool -> float -> float -> fval or_bottom
  val top : fprec -> fval
  val top_finite : fprec -> fval
  val is_included : fval -> fval -> bool
  val join : fval -> fval -> fval
  val narrow : fval -> fval -> fval or_bottom
  val is_finite : fval -> truth
  val is_infinite : fval -> truth
  val is_not_nan : fval -> truth
  val is_negative : fval -> truth
  val contains_a_zero : fval -> bool
  val contains_pos_zero : fval -> bool
  val contains_neg_zero : fval -> bool
  val contains_non_zero : fval -> bool
  val contains_pos_infinity : fval -> bool
  val contains_neg_infinity : fval -> bool
  val contains_nan : fval -> bool

  (* 11 forward arithmetic & unary ops *)
  val neg : fval -> fval
  val abs : fprec -> fval -> fval
  val add : fprec -> fval -> fval -> fval
  val sub : fprec -> fval -> fval -> fval
  val mul : fprec -> fval -> fval -> fval
  val div : fprec -> fval -> fval -> fval
  val sqrt : fprec -> fval -> fval
  val floor : fprec -> fval -> fval
  val ceil : fprec -> fval -> fval
  val trunc : fprec -> fval -> fval
  val round : fprec -> fval -> fval

  (* 8 comparison & backward ops *)
  val forward_comp : relation -> fval -> fval -> truth
  val backward_comp_left_true : relation -> fprec -> fval -> fval -> fval or_bottom
  val backward_comp_left_false : relation -> fprec -> fval -> fval -> fval or_bottom
  val backward_is_finite : fprec -> bool -> fval -> fval or_bottom
  val backward_is_infinite : fprec -> bool -> fval -> fval or_bottom
  val backward_is_nan : bool -> fval -> fval or_bottom
  val backward_add : fprec -> fval -> fval -> fval -> (fval * fval) or_bottom
  val backward_sub : fprec -> fval -> fval -> fval -> (fval * fval) or_bottom

  (* 4 cast ops *)
  val backward_cast : fprec -> fprec -> fval -> fval or_bottom
  val cast_int_to_float : fprec -> Z.t option -> Z.t option -> fval

  (* 9 Wave 1 Track 2 closure ops -> 54 total *)
  val is_singleton : fval -> bool
  val has_greater_min_bound : fval -> fval -> int
  val has_smaller_max_bound : fval -> fval -> int
  val next_float_frama : fprec -> float -> float
  val prev_float_frama : fprec -> float -> float
  val widen_hints : fprec -> float list -> fval -> fval -> fval
  val subdivide : fprec -> fval -> (fval * fval) option
  val bits_of_float32_list : fval -> (Z.t * Z.t) list
  val bits_of_float64_list : fval -> (Z.t * Z.t) list

  (* the casts and binary64 parameters Fc_verified.forward_cast applies *)
  val forward_cast_d2s : fval -> fval
  val forward_cast_id : Z.t -> Z.t -> fval -> fval
  val default_prec : Z.t
  val default_emax : Z.t
end

module type FVAL_DIFF = sig
  type fprec = Single | Double
  type fval = FNaN | FItv of float * float * bool
  type 'a or_bottom = Bottom | Value of 'a
  type relation = Lt | Le | Gt | Ge | Eq | Ne
  type truth = True | False | Unknown

  (* 22 lattice & predicate ops *)
  val nan : fval
  val pos_infinity : fprec -> fval
  val neg_infinity : fprec -> fval
  val singleton : fprec -> float -> fval
  val inject : fprec -> bool -> float -> float -> fval or_bottom
  val top : fprec -> fval
  val top_finite : fprec -> fval
  val is_included : fval -> fval -> bool
  val join : fval -> fval -> fval
  val narrow : fval -> fval -> fval or_bottom
  val widen : fprec -> float list -> fval -> fval -> fval
  val is_finite : fval -> truth
  val is_infinite : fval -> truth
  val is_not_nan : fval -> truth
  val is_negative : fval -> truth
  val contains_a_zero : fval -> bool
  val contains_pos_zero : fval -> bool
  val contains_neg_zero : fval -> bool
  val contains_non_zero : fval -> bool
  val contains_pos_infinity : fval -> bool
  val contains_neg_infinity : fval -> bool
  val contains_nan : fval -> bool

  (* 11 forward arithmetic & unary ops *)
  val neg : fval -> fval
  val abs : fprec -> fval -> fval
  val add : fprec -> fval -> fval -> fval
  val sub : fprec -> fval -> fval -> fval
  val mul : fprec -> fval -> fval -> fval
  val div : fprec -> fval -> fval -> fval
  val sqrt : fprec -> fval -> fval
  val floor : fprec -> fval -> fval
  val ceil : fprec -> fval -> fval
  val trunc : fprec -> fval -> fval
  val round : fprec -> fval -> fval

  (* 8 comparison & backward ops *)
  val forward_comp : relation -> fval -> fval -> truth
  val backward_comp_left_true : relation -> fprec -> fval -> fval -> fval or_bottom
  val backward_comp_left_false : relation -> fprec -> fval -> fval -> fval or_bottom
  val backward_is_finite : fprec -> bool -> fval -> fval or_bottom
  val backward_is_infinite : fprec -> bool -> fval -> fval or_bottom
  val backward_is_nan : bool -> fval -> fval or_bottom
  val backward_add : fprec -> fval -> fval -> fval -> (fval * fval) or_bottom
  val backward_sub : fprec -> fval -> fval -> fval -> (fval * fval) or_bottom

  (* 4 cast ops *)
  val forward_cast : fprec -> fprec -> fval -> fval
  val backward_cast : fprec -> fprec -> fval -> fval or_bottom
  val cast_int_to_float : fprec -> Z.t option -> Z.t option -> fval
  val cast_float_to_int : fprec -> bool -> Z.t -> fval -> (Z.t * Z.t) or_bottom

  (* 9 Wave 1 Track 2 closure ops -> 54 total *)
  val is_singleton : fval -> bool
  val has_greater_min_bound : fval -> fval -> int
  val has_smaller_max_bound : fval -> fval -> int
  val next_float_frama : fprec -> float -> float
  val prev_float_frama : fprec -> float -> float
  val widen_hints : fprec -> float list -> fval -> fval -> fval
  val subdivide : fprec -> fval -> (fval * fval) option
  val bits_of_float32_list : fval -> (Z.t * Z.t) list
  val bits_of_float64_list : fval -> (Z.t * Z.t) list

  (* the casts and binary64 parameters Fc_verified.forward_cast applies *)
  val forward_cast_d2s : fval -> fval
  val forward_cast_id : Z.t -> Z.t -> fval -> fval
  val default_prec : Z.t
  val default_emax : Z.t
end

(* What Frama-C links: the 55 operations of Extract.v. *)
module Core_check : FVAL_CORE = Fval_core_rocq

(* What the differential harness links: those and widen, forward_cast, cast_float_to_int. *)
module Check : FVAL_DIFF = Fval_diff_rocq

let neg_zero = Int64.float_of_bits Int64.min_int
let is_neg_zero x = Int64.equal (Int64.bits_of_float x) Int64.min_int
let is_pos_zero x = Int64.equal (Int64.bits_of_float x) 0L

let () =
  (* 1. Bug 1: backward_cast Double -> Single must preserve -inf and +inf *)
  let all_single = Check.FItv (neg_infinity, infinity, false) in
  (match Check.backward_cast Check.Double Check.Single all_single with
   | Check.Value (Check.FItv (lo, hi, false)) ->
     assert (lo = neg_infinity);
     assert (hi = infinity)
   | _ -> assert false);

  (* 2. Bug 2: backward_add Double l={-inf} r=[1..2] res=[-DBL_MAX..1] must not crash or emit NaN *)
  let dbl_max = Int64.float_of_bits 0x7fefffffffffffffL in
  let l_b2 = Check.singleton Check.Double neg_infinity in
  let r_b2 = Check.FItv (1.0, 2.0, false) in
  let res_b2 = Check.FItv (-.dbl_max, 1.0, false) in
  (match Check.backward_add Check.Double l_b2 r_b2 res_b2 with
   | Check.Bottom -> ()
   | Check.Value (Check.FItv (a, b, _), Check.FItv (c, d, _)) ->
     assert (not (Float.is_nan a || Float.is_nan b || Float.is_nan c || Float.is_nan d))
   | _ -> assert false);

  (* 3. Bug 3: backward_sub Double l=[1..2] r={+inf} res=[-DBL_MAX..1] must not crash or emit NaN *)
  let l_b3 = Check.FItv (1.0, 2.0, false) in
  let r_b3 = Check.singleton Check.Double infinity in
  (match Check.backward_sub Check.Double l_b3 r_b3 res_b2 with
   | Check.Bottom -> ()
   | Check.Value (Check.FItv (a, b, _), Check.FItv (c, d, _)) ->
     assert (not (Float.is_nan a || Float.is_nan b || Float.is_nan c || Float.is_nan d))
   | _ -> assert false);

  (* 4. Signed-zero preservation: sqrt(-0.0)=-0.0, abs(-0.0)=+0.0, round-to-integral(-0.x)=-0.0 *)
  (match Check.sqrt Check.Double (Check.singleton Check.Double neg_zero) with
   | Check.FItv (lo, hi, false) -> assert (is_neg_zero lo && is_neg_zero hi)
   | _ -> assert false);
  (match Check.abs Check.Double (Check.singleton Check.Double neg_zero) with
   | Check.FItv (lo, hi, false) -> assert (is_pos_zero lo && is_pos_zero hi)
   | _ -> assert false);
  (match Check.ceil Check.Double (Check.singleton Check.Double (-0.5)) with
   | Check.FItv (lo, hi, false) -> assert (is_neg_zero lo && is_neg_zero hi)
   | _ -> assert false);
  (match Check.trunc Check.Double (Check.singleton Check.Double (-0.5)) with
   | Check.FItv (lo, hi, false) -> assert (is_neg_zero lo && is_neg_zero hi)
   | _ -> assert false);
  (match Check.round Check.Double (Check.singleton Check.Double (-0.25)) with
   | Check.FItv (lo, hi, false) -> assert (is_neg_zero lo && is_neg_zero hi)
   | _ -> assert false);
  (match Check.floor Check.Double (Check.singleton Check.Double neg_zero) with
   | Check.FItv (lo, hi, false) -> assert (is_neg_zero lo && is_neg_zero hi)
   | _ -> assert false);

  (* 5. IEEE-754 comparisons & NaN *)
  assert (Check.forward_comp Check.Eq
            (Check.singleton Check.Double neg_zero)
            (Check.singleton Check.Double 0.0) = Check.True);
  assert (Check.forward_comp Check.Ne Check.nan Check.nan = Check.True);

  (* 6. Quadrant mul/div edge cases *)
  (match Check.mul Check.Double (Check.singleton Check.Double 0.0) (Check.pos_infinity Check.Double) with
   | Check.FNaN -> ()
   | _ -> assert false);
  (match Check.div Check.Double (Check.singleton Check.Double 1.0) (Check.singleton Check.Double neg_zero) with
   | Check.FItv (lo, hi, false) -> assert (lo = neg_infinity && hi = neg_infinity)
   | _ -> assert false);

  (* 7. Integer <-> float casts *)
  (match Check.cast_int_to_float Check.Single (Some (Z.of_int (-3))) (Some (Z.of_int 5)) with
   | Check.FItv (lo, hi, false) -> assert (lo = -3.0 && hi = 5.0)
   | _ -> assert false);
  (match Check.cast_float_to_int Check.Double true (Z.of_int 8) (Check.FItv (-200.5, 50.9, false)) with
   | Check.Value (lo, hi) ->
     assert (Z.equal lo (Z.of_int (-128)));
     assert (Z.equal hi (Z.of_int 50))
   | Check.Bottom -> assert false);
  (match Check.cast_float_to_int Check.Double true (Z.of_int 8) Check.nan with
   | Check.Bottom -> ()
   | Check.Value _ -> assert false);

  (* 8. Bug 4: cast_int_to_float Single avoids binary64->binary32 double rounding *)
  let z_dr = Z.of_string "9007200865353727" in
  (match Check.cast_int_to_float Check.Single (Some z_dr) (Some z_dr) with
   | Check.FItv (lo, hi, false) ->
     assert (Int32.bits_of_float lo = 0x5a000001l);
     assert (Int32.bits_of_float hi = 0x5a000001l)
   | _ -> assert false);

  (* 9. Predicates: is_singleton, has_greater_min_bound, has_smaller_max_bound *)
  assert (Check.is_singleton Check.nan = true);
  assert (Check.is_singleton (Check.singleton Check.Double neg_zero) = true);
  assert (Check.is_singleton (Check.FItv (neg_zero, 0.0, false)) = false);
  assert (Check.is_singleton (Check.FItv (1.0, 1.0, true)) = false);
  assert (Check.has_greater_min_bound Check.nan (Check.FItv (1.0, 2.0, false)) = 1);
  assert (Check.has_greater_min_bound (Check.FItv (0.0, 1.0, false)) (Check.FItv (neg_zero, 1.0, false)) = 1);
  assert (Check.has_smaller_max_bound (Check.FItv (0.0, 1.0, false)) (Check.FItv (0.0, 2.0, false)) = 1);
  assert (Check.has_smaller_max_bound Check.nan (Check.FItv (0.0, 1.0, false)) = 1);

  (* 10. Frama-C-exact next_float_frama / prev_float_frama *)
  assert (Check.next_float_frama Check.Double neg_infinity = neg_infinity);
  assert (Check.next_float_frama Check.Double infinity = infinity);
  assert (Check.prev_float_frama Check.Double neg_infinity = neg_infinity);
  assert (Check.prev_float_frama Check.Double infinity = infinity);
  assert (Check.next_float_frama Check.Single neg_infinity = neg_infinity);
  assert (Check.prev_float_frama Check.Single infinity = infinity);
  assert (Check.next_float_frama Check.Double neg_zero = Int64.float_of_bits 1L);
  assert (Check.next_float_frama Check.Double 0.0 = Int64.float_of_bits 1L);
  assert (Check.prev_float_frama Check.Double 0.0 = Int64.float_of_bits 0x8000000000000001L);
  assert (Check.next_float_frama Check.Single neg_zero = Int32.float_of_bits 1l);
  assert (Check.prev_float_frama Check.Single 0.0 = Int32.float_of_bits 0x80000001l);

  (* 11. widen_hints Single with non-Single binary64 hints *)
  let hint_non_single = 1.0 +. 1e-12 in
  (match Check.widen_hints Check.Single [hint_non_single]
           (Check.FItv (0.0, 0.5, false)) (Check.FItv (0.0, 1.0, false)) with
   | Check.FItv (lo, hi, false) ->
     assert (lo = 0.0);
     assert (hi = Int32.float_of_bits (Int32.succ (Int32.bits_of_float 1.0)));
     assert (Int32.float_of_bits (Int32.bits_of_float hi) = hi)
   | _ -> assert false);

  (* 12. subdivide: NaN, infinities, adjacent, sign-crossing, overflow-safe large bounds *)
  assert (Check.subdivide Check.Double Check.nan = None);
  assert (Check.subdivide Check.Double (Check.singleton Check.Double 1.0) = None);
  (match Check.subdivide Check.Double (Check.FItv (0.0, 1.0, true)) with
   | Some (Check.FItv (0.0, 1.0, false), Check.FNaN) -> ()
   | _ -> assert false);
  (match Check.subdivide Check.Double (Check.FItv (neg_infinity, infinity, false)) with
   | Some (Check.FItv (a, b, false), Check.FItv (c, d, false)) ->
     assert (a = neg_infinity && b = neg_infinity && c = -.dbl_max && d = infinity)
   | _ -> assert false);
  (match Check.subdivide Check.Double (Check.FItv (-1.0, 1.0, false)) with
   | Some (Check.FItv (a, b, false), Check.FItv (c, d, false)) ->
     assert (a = -1.0 && is_neg_zero b && is_pos_zero c && d = 1.0)
   | _ -> assert false);
  (match Check.subdivide Check.Double (Check.FItv (0.7 *. dbl_max, 0.9 *. dbl_max, false)) with
   | Some (Check.FItv (a, b, false), Check.FItv (c, d, false)) ->
     assert (a = 0.7 *. dbl_max && b < d && c > a && d = 0.9 *. dbl_max)
   | _ -> assert false);

  (* 13. bits_of_float32_list & bits_of_float64_list *)
  let b32_nan = Check.bits_of_float32_list Check.nan in
  assert (List.length b32_nan = 2);
  (match b32_nan with
   | [(a, b); (c, d)] ->
     assert (Z.equal a (Z.of_int (-8388607)) && Z.equal b Z.minus_one);
     assert (Z.equal c (Z.of_int32 0x7f800001l) && Z.equal d (Z.of_int32 Int32.max_int))
   | _ -> assert false);
  let b32_top = Check.bits_of_float32_list (Check.top Check.Single) in
  assert (List.length b32_top = 4);
  (match b32_top with
   | [(p0, p1); (n0, n1); (nn0, nn1); (pn0, pn1)] ->
     assert (Z.equal p0 Z.zero && Z.equal p1 (Z.of_int32 0x7f800000l));
     assert (Z.equal n0 (Z.of_int32 Int32.min_int) && Z.equal n1 (Z.of_int (-8388608)));
     assert (Z.equal nn0 (Z.of_int (-8388607)) && Z.equal nn1 Z.minus_one);
     assert (Z.equal pn0 (Z.of_int32 0x7f800001l) && Z.equal pn1 (Z.of_int32 Int32.max_int))
   | _ -> assert false);
  let b64_top = Check.bits_of_float64_list (Check.top Check.Double) in
  assert (List.length b64_top = 4);
  (match b64_top with
   | [(p0, p1); (n0, n1); (nn0, nn1); (pn0, pn1)] ->
     assert (Z.equal p0 Z.zero && Z.equal p1 (Z.of_int64 0x7ff0000000000000L));
     assert (Z.equal n0 (Z.of_int64 Int64.min_int) && Z.equal n1 (Z.of_int64 0xfff0000000000000L));
     assert (Z.equal nn0 (Z.succ (Z.of_int64 0xfff0000000000000L)) && Z.equal nn1 Z.minus_one);
     assert (Z.equal pn0 (Z.succ (Z.of_int64 0x7ff0000000000000L)) && Z.equal pn1 (Z.of_int64 Int64.max_int))
   | _ -> assert false);

  ignore Core_check.nan;
  print_endline "OCaml FVAL_CORE 55-op and FVAL_DIFF 58-op signatures + smoke check passed."
"""

pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml fval_core_rocq.mli fval_core_rocq.ml fval_diff_rocq.mli fval_diff_rocq.ml sig_check.ml \
    float_shim_stubs.o -cclib -lm -o sig_check
  ./sig_check
)

echo "[6/6] Writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$ASSUMP_JSON" "$PARITY_JSON" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, subprocess, sys

build_seconds = float(sys.argv[1])
assump = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
parity = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
rocq_files = sys.argv[4:]

loc_by_file = {}
theorems_by_file = {}
lemmas_by_file = {}
for fname in rocq_files:
    text = pathlib.Path(fname).read_text(encoding="utf-8")
    loc_by_file[fname] = len(text.splitlines())
    theorems_by_file[fname] = len(re.findall(r"^\s*Theorem\s+", text, re.M))
    lemmas_by_file[fname] = len(re.findall(r"^\s*Lemma\s+", text, re.M))

ocaml_loc = {}
for fname in [
    "zarith_shim.ml",
    "float_shim.ml",
    "float_shim_stubs.c",
    "extracted/fval_core_rocq.ml",
    "extracted/fval_core_rocq.mli",
    "extracted/fval_diff_rocq.ml",
    "extracted/fval_diff_rocq.mli",
]:
    ocaml_loc[fname] = len(pathlib.Path(fname).read_text(encoding="utf-8").splitlines())

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "admitted_count": 0,
    "zero_custom_axioms": True,
    "zero_obj_magic": True,
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "stdlib_reals_only_count": assump["stdlib_reals_only_count"],
    "allowed_stdlib_reals_axioms": assump["allowed_stdlib_reals_axioms"],
    "unexpected_axioms": assump["unexpected_axioms"],
    "theorem_count": total_theorems,
    "lemma_count": total_lemmas,
    "total_proved_statements": total_theorems + total_lemmas,
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "rocq_loc_total": sum(loc_by_file.values()),
    "rocq_loc_by_file": loc_by_file,
    "ocaml_loc": ocaml_loc,
    "negative_witnesses": {
        "refute_buggy_backward_cast_d2s": "refuted",
        "refute_buggy_backward_cast_d2s_pos_inf": "refuted",
        "refute_buggy_backward_add": "refuted",
        "refute_buggy_backward_sub": "refuted",
        "refute_buggy_double_round_int_to_single": "refuted",
    },
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_floats",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.Floats & compcert.lib.IEEE754_extra: Float binary64 & Float32 binary32 over Flocq 4.2.2 IEEE754.Binary)",
        "formats_covered": [
            "Float32 (binary32)",
            "Float (binary64)",
        ],
        "bridge_theorem_count": theorems_by_file["FvalCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["FvalCompCertBridge.v"],
        "zero_custom_axioms": True,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "extraction_directives_identical": True,
    "extraction_directive_count": parity["directives"],
    "core_blocks_in_diff_module": parity["core_blocks_in_diff_module"],
    "frama_c_facing_operations": parity["core_operations"],
    "diff_harness_operations": parity["diff_operations"],
    "extracted_files": [
        "extracted/fval_core_rocq.ml",
        "extracted/fval_core_rocq.mli",
        "extracted/fval_diff_rocq.ml",
        "extracted/fval_diff_rocq.mli",
        "zarith_shim.ml",
        "float_shim.ml",
        "float_shim_stubs.c",
    ],
}

pathlib.Path("rocq_report.json").write_text(
    json.dumps(report, indent=2) + chr(10),
    encoding="utf-8",
    newline=chr(10),
)
print(json.dumps(report, indent=2))
PY
