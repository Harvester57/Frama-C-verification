#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

mkdir -p extracted

ROCQ_FILES=(
  CvalTypes.v
  IntSet.v
  IvalUnified.v
  CvalSpec.v
  CvalLattice.v
  CvalPointerArith.v
  CvalForwardBackward.v
  CvalApi.v
  CvalCompCertBridge.v
  CvalOffsetmapBridge.v
  IntValExt.v
  IntValBitwise.v
  IvalExt.v
  CvalExt.v
  CvalApiExt.v
  NegativeWitnesses.v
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

echo "[2/6] Running clean offline Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 multi-theory build via dune..."
WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
ASSUMP_JSON="$(mktemp)"
PARITY_JSON="$(mktemp)"
cleanup() {
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$ASSUMP_JSON" "$PARITY_JSON"
}
trap cleanup EXIT

cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue"

copy_theory_no_extract() {
  local src="$1"
  local dst="$2"
  cp -f "$src/dune" "$dst/dune"
  for f in "$src"/*.v; do
    local base
    base="$(basename "$f")"
    if [ "$base" != "Extract.v" ] && [ "$base" != "ExtractDiff.v" ]; then
      cp -f "$f" "$dst/$base"
    fi
  done
}

copy_theory_no_extract "$IVAL_ROCQ_DIR" "$WORK_DIR/ival"
copy_theory_no_extract "$FVAL_ROCQ_DIR" "$WORK_DIR/fval"
copy_theory_no_extract "$OFFSETMAP_ROCQ_DIR" "$WORK_DIR/offsetmap"
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/cvalue/"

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

echo "[3/6] Verifying Print Assumptions outputs (0 custom axioms; 100% discrete theorems Closed under the global context)..."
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

ALLOWED_REALS_THMS = {
    # IvalUnified Flocq-backed IEEE-754 bit reinterpretation & int<->float rounding theorems
    "IvalUnified.flt32_of_to_bits",
    "IvalUnified.flt64_of_to_bits",
    "IvalUnified.flt32_to_of_bits_non_nan",
    "IvalUnified.flt64_to_of_bits_non_nan",
    "IvalUnified.flt32_of_bits_is_nan_iff",
    "IvalUnified.flt64_of_bits_is_nan_iff",
    "IvalUnified.flt32_of_bits_pos_mono",
    "IvalUnified.flt32_of_bits_neg_antimono",
    "IvalUnified.flt64_of_bits_pos_mono",
    "IvalUnified.flt64_of_bits_neg_antimono",
    "IvalUnified.iv_reinterpret_as_float_wf",
    "IvalUnified.iv_reinterpret_as_float32_sound",
    "IvalUnified.iv_reinterpret_as_float64_sound",
    "IvalUnified.iv_reinterpret_as_int_sound_f32",
    "IvalUnified.iv_reinterpret_as_int_sound_f64",
    "IvalUnified.iv_cast_float_to_int_sound_f32",
    "IvalUnified.iv_cast_float_to_int_sound_f64",
    "IvalUnified.iv_cast_int_to_float_wf",
    "IvalUnified.iv_cast_int_to_float_sound_f32",
    "IvalUnified.iv_cast_int_to_float_sound_f64",
    "IvalUnified.iv_cast_float_to_int_inverse_wf",
    "IvalUnified.iv_cast_float_to_int_inverse_sound_f32",
    "IvalUnified.iv_cast_float_to_int_inverse_sound_f64",
    "IvalUnified.iv_cast_int_to_float_inverse_wf",
    "IvalUnified.iv_cast_int_to_float_inverse_sound_f32",
    "IvalUnified.iv_cast_int_to_float_inverse_sound_f64",
    # CvalForwardBackward Flocq-backed float arithmetic/cast/reinterpret/backward theorems
    "CvalForwardBackward.forward_binop_float_wf",
    "CvalForwardBackward.forward_binop_float_sound_f32",
    "CvalForwardBackward.forward_binop_float_sound_f64",
    "CvalForwardBackward.forward_binop_float_comp_sound_f32",
    "CvalForwardBackward.forward_binop_float_comp_sound_f64",
    "CvalForwardBackward.forward_cast_wf",
    "CvalForwardBackward.forward_cast_sound_int_to_int",
    "CvalForwardBackward.forward_cast_sound_s2d",
    "CvalForwardBackward.forward_cast_sound_d2s",
    "CvalForwardBackward.forward_cast_sound_int_to_f32",
    "CvalForwardBackward.forward_cast_sound_int_to_f64",
    "CvalForwardBackward.forward_cast_sound_f32_to_int",
    "CvalForwardBackward.forward_cast_sound_f64_to_int",
    "CvalForwardBackward.reinterpret_wf",
    "CvalForwardBackward.reinterpret_sound_int_to_f32",
    "CvalForwardBackward.reinterpret_sound_int_to_f64",
    "CvalForwardBackward.reinterpret_sound_f32_to_int",
    "CvalForwardBackward.reinterpret_sound_f64_to_int",
    "CvalForwardBackward.reinterpret_sound_ptr",
    "CvalForwardBackward.backward_binop_wf",
    "CvalForwardBackward.backward_binop_sound_int",
    "CvalForwardBackward.backward_binop_sound_add_f32",
    "CvalForwardBackward.backward_binop_sound_sub_f32",
    "CvalForwardBackward.backward_binop_sound_add_f64",
    "CvalForwardBackward.backward_binop_sound_sub_f64",
    "CvalForwardBackward.backward_binop_sound_comp_f32",
    "CvalForwardBackward.backward_binop_sound_comp_f64",
    "CvalForwardBackward.backward_cast_wf",
    "CvalForwardBackward.backward_cast_sound_int_to_int",
    "CvalForwardBackward.backward_cast_sound_f32_to_int",
    "CvalForwardBackward.backward_cast_sound_f64_to_int",
    "CvalForwardBackward.backward_cast_sound_int_to_f32",
    "CvalForwardBackward.backward_cast_sound_int_to_f64",
    "CvalForwardBackward.backward_cast_sound_s2d",
    "CvalForwardBackward.backward_cast_sound_d2s",
    # CvalApi Flocq-backed corollaries
    "CvalApi.api_reinterpret_sound_f32",
    "CvalApi.api_backward_binop_sound_int",
    "CvalApi.api_backward_cast_sound_f32_to_int",
    "CvalApi.api_backward_cast_sound_int_to_f32",
    # CvalCompCertBridge Flocq/CompCert real-valued float & bit-reinterpretation theorems
    "CvalCompCertBridge.compcert_val_addf_sound",
    "CvalCompCertBridge.compcert_val_subf_sound",
    "CvalCompCertBridge.compcert_val_mulf_sound",
    "CvalCompCertBridge.compcert_val_divf_sound",
    "CvalCompCertBridge.compcert_val_cmpf_sound",
    "CvalCompCertBridge.compcert_val_addfs_sound",
    "CvalCompCertBridge.compcert_val_subfs_sound",
    "CvalCompCertBridge.compcert_val_mulfs_sound",
    "CvalCompCertBridge.compcert_val_divfs_sound",
    "CvalCompCertBridge.compcert_val_cmpfs_sound",
    "CvalCompCertBridge.compcert_val_bits_of_single_sound",
    "CvalCompCertBridge.compcert_val_single_of_bits_sound",
    "CvalCompCertBridge.compcert_val_bits_of_float_sound",
    "CvalCompCertBridge.compcert_val_float_of_bits_sound",
    "CvalCompCertBridge.compcert_val_singleoffloat_sound",
    "CvalCompCertBridge.compcert_val_floatofsingle_sound",
    "CvalCompCertBridge.compcert_val_intoffloat_sound",
    "CvalCompCertBridge.compcert_val_intuoffloat_sound",
    "CvalCompCertBridge.compcert_val_floatofint_sound",
    "CvalCompCertBridge.compcert_val_floatofintu_sound",
    "CvalCompCertBridge.compcert_val_intofsingle_sound",
    "CvalCompCertBridge.compcert_val_intuofsingle_sound",
    "CvalCompCertBridge.compcert_val_singleofint_sound",
    "CvalCompCertBridge.compcert_val_singleofintu_sound",
    # IvalExt Flocq-backed IEEE-754 float bit-reinterpretation & subdivision theorems
    "IvalExt.ival_reinterpret_as_int_v2_sound_f32",
    "IvalExt.ival_reinterpret_as_int_v2_sound_f64",
    "IvalExt.compcert_ival_reinterpret_f32_signed_sound",
    "IvalExt.compcert_ival_reinterpret_f32_unsigned_sound",
    "IvalExt.compcert_ival_reinterpret_f64_signed_sound",
    "IvalExt.compcert_ival_reinterpret_f64_unsigned_sound",
    "IvalExt.ival_extract_bits_v2_sound_f32",
    "IvalExt.ival_extract_bits_v2_sound_f64",
    "IvalExt.ival_subdivide_spec",
    "CvalApiExt.api_ival_subdivide_spec",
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
non_closed_discrete = []
unexpected = []
for thm, (kind, axioms) in zip(expected_thms, blocks):
    if kind == "closed":
        closed_count += 1
    else:
        if thm not in ALLOWED_REALS_THMS:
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
    f"  Verified {len(expected_thms)}/{len(expected_thms)} theorems: "
    f"{closed_count} Closed under the global context, "
    f"{reals_only_count} Stdlib.Reals-only (Flocq/CompCert real-valued float ops), 0 unexpected axioms."
)
PY

echo "[4/6] Copying extracted OCaml files, checking zero Obj.magic / assert false / == / mutable refs and Extract.v/ExtractDiff.v parity..."
EXTRACTED_DIR="$BUILD_DIR/default"
if [ -f "$BUILD_DIR/default/cvalue/cvalue_core_rocq.ml" ]; then
  EXTRACTED_DIR="$BUILD_DIR/default/cvalue"
fi
python3 - "$EXTRACTED_DIR" <<'PY'
import pathlib, re, sys

for name in ("cvalue_core_rocq.ml", "cvalue_core_rocq.mli", "cvalue_diff_rocq.ml", "cvalue_diff_rocq.mli"):
    src_s, dst_s = f"{sys.argv[1]}/{name}", f"extracted/{name}"
    if not pathlib.Path(src_s).is_file():
        sys.exit(f"ERROR: extraction did not produce {name}")
    text = pathlib.Path(src_s).read_text(encoding="utf-8").replace(chr(13) + chr(10), chr(10))
    pathlib.Path(dst_s).write_text(text, encoding="utf-8", newline=chr(10))
    if "Obj.magic" in text:
        sys.exit(f"ERROR: Found Obj.magic in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs in extracted/cvalue_{core,diff}_rocq.{ml,mli} (LF).")
PY
EXTRA_EXTRACTED="$(ls extracted | grep -Ev '^cvalue_(core|diff)_rocq\.mli?$' || true)"
if [ -n "$EXTRA_EXTRACTED" ]; then
  echo "ERROR: unexpected files in extracted/: $EXTRA_EXTRACTED" >&2
  exit 1
fi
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

OCAML_KEYWORDS = set("""and as assert begin class constraint do done downto else end exception external false for
fun function functor if in include inherit initializer lazy let match method module mutable new nonrec object of
open or private rec sig struct then to true try type val virtual when while with""".split())
TOKEN = re.compile(r"[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+|[A-Za-z_][A-Za-z0-9_']*|\d[\d_]*|\(\*\*.*?\*\*\)|\"(?:[^\"\\]|\\.)*\"|\S", re.S)

def split_blocks(text):
    lines = []
    for line in text.split("\n"):
        if re.match(r"^\s*(module \w+ [=:]|struct|sig|end)\s*$", line):
            lines += ["", line, ""]
        else:
            lines.append(line)
    return [b.strip("\n") for b in "\n".join(lines).split("\n\n") if b.strip()]

def globals_of(text):
    names = set(re.findall(r"^\s*(?:let(?: rec)?|and|type(?: '\w+| \([^)]*\))?)\s+([a-z_][\w']*)", text, re.M))
    names |= set(re.findall(r"[{;]\s*([a-z_][\w']*)\s*:", text))
    return names

def alpha_equivalent(core_block, diff_block, core_globals, diff_globals):
    a, b = TOKEN.findall(core_block), TOKEN.findall(diff_block)
    if len(a) != len(b):
        return False
    fwd, bwd = {}, {}
    for x, y in zip(a, b):
        if x == y and not re.match(r"[a-z_]", x):
            continue
        if not (re.fullmatch(r"[a-z_][\w']*", x) and re.fullmatch(r"[a-z_][\w']*", y)):
            return False
        if x in OCAML_KEYWORDS or y in OCAML_KEYWORDS:
            if x != y:
                return False
            continue
        if x != y and (x in core_globals or y in diff_globals):
            return False
        if fwd.setdefault(x, y) != y or bwd.setdefault(y, x) != x:
            return False
    return True

shared, renamed = {}, {}
for ext in ("ml", "mli"):
    core_text = pathlib.Path(f"extracted/cvalue_core_rocq.{ext}").read_text(encoding="utf-8")
    diff_text = pathlib.Path(f"extracted/cvalue_diff_rocq.{ext}").read_text(encoding="utf-8")
    core, diff = split_blocks(core_text), split_blocks(diff_text)
    diff_set = set(diff)
    core_globals, diff_globals = globals_of(core_text), globals_of(diff_text)
    missing, alpha = [], 0
    for block in core:
        if block in diff_set:
            continue
        if any(alpha_equivalent(block, d, core_globals, diff_globals) for d in diff):
            alpha += 1
        else:
            missing.append(block.splitlines()[0])
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of cvalue_core_rocq.{ext} are not in cvalue_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)
    renamed[ext] = alpha

def roots(name):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    body = re.search(r'Extraction\s+"[^"]+"(.*)$', text, re.S).group(1).strip()
    assert body.endswith("."), name
    return body[:-1].split()

pathlib.Path(sys.argv[1]).write_text(json.dumps({
    "directives": len(core_directives),
    "core_blocks_in_diff_module": shared,
    "core_blocks_alpha_renamed": renamed,
    "core_operations": len(roots("Extract.v")),
    "diff_operations": len(roots("ExtractDiff.v")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of cvalue_core_rocq found in cvalue_diff_rocq "
      f"({renamed['ml'] + renamed['mli']} of them with local binders renamed).")
PARITY

echo "[5/6] Compiling C99 shim + Zarith/Float shims + both extractions + CVALUE_CORE / CVALUE_DIFF signatures & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f extracted/cvalue_core_rocq.ml "$TMP_COMPILE/cvalue_core_rocq.ml"
cp -f extracted/cvalue_core_rocq.mli "$TMP_COMPILE/cvalue_core_rocq.mli"
cp -f extracted/cvalue_diff_rocq.ml "$TMP_COMPILE/cvalue_diff_rocq.ml"
cp -f extracted/cvalue_diff_rocq.mli "$TMP_COMPILE/cvalue_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" <<'PY'
import pathlib, sys

code = r"""module type CVALUE_CORE = sig
  type itv = { min : Z.t option; max : Z.t option; rem : Z.t; modu : Z.t }
  type fprec = Single | Double
  type flt = float
  type fval = FNaN | FItv of flt * flt * bool
  type base_validity =
    | VInvalid
    | VEmpty
    | VKnown of Z.t * Z.t
    | VUnknown of Z.t * Z.t * Z.t
    | VVariable of bool * Z.t * Z.t
  type 'a cval_or_bottom = CVBot | CVVal of 'a
  type crel = CLt | CLe | CGt | CGe | CEq | CNe
  type ctruth = CTTrue | CTFalse | CTUnknown
  type 'a atruth = TTrue | TFalse | TUnknown of 'a
  type int_set = Z.t list
  type ival =
    | ISet of int_set
    | IFloat32 of fval
    | IFloat64 of fval
    | ITop of itv
  type base_id = Z.t
  type base_env = base_id -> base_validity
  type base_set = BSTop | BSFin of base_id list
  type origin = Z.t
  type cval =
    | CVTop of base_set * origin
    | CVMap of (base_id * ival) list
  type unop = UNeg | UBNot | ULNot
  type binop =
    | BPlusA | BMinusA | BMult | BDiv | BMod
    | BShiftlt | BShiftrt | BBAnd | BBOr | BBXor
    | BLt | BGt | BLe | BGe | BEq | BNe
    | BPlusPI of Z.t | BMinusPI of Z.t | BMinusPP of Z.t
  type ikind = { ik_size : Z.t; ik_signed : bool }
  type ctype = CTInt of ikind | CTFloat of fprec | CTPtr of Z.t

  (* Section 1: Unified Ival operations (43 operations) *)
  val api_iv_bottom : ival
  val api_iv_zero : ival
  val api_iv_one : ival
  val api_iv_top : ival
  val api_iv_inject_singleton : Z.t -> ival
  val api_iv_inject_set : Z.t list -> ival
  val api_iv_inject_range : Z.t option -> Z.t option -> ival
  val api_iv_inject_interval : Z.t option -> Z.t option -> Z.t -> Z.t -> ival
  val api_iv_inject_float32 : fval -> ival
  val api_iv_inject_float64 : fval -> ival
  val api_iv_is_bottom : ival -> bool
  val api_iv_is_zero : ival -> bool
  val api_iv_is_int : ival -> bool
  val api_iv_is_float : ival -> bool
  val api_iv_contains_zero : ival -> bool
  val api_iv_contains_non_zero : ival -> bool
  val api_iv_cardinal_zero_or_one : ival -> bool
  val api_iv_project_small_set : ival -> int_set option
  val api_iv_is_included : ival -> ival -> bool
  val api_iv_join : ival -> ival -> ival option
  val api_iv_narrow : ival -> ival -> ival
  val api_iv_widen : Z.t list -> ival -> ival -> ival option
  val api_iv_add_int : ival -> ival -> ival
  val api_iv_sub_int : ival -> ival -> ival
  val api_iv_mul : ival -> ival -> ival
  val api_iv_div : ival -> ival -> ival
  val api_iv_c_rem : ival -> ival -> ival
  val api_iv_cast_int_to_int : Z.t -> bool -> ival -> ival
  val api_iv_bitwise_and : ival -> ival -> ival
  val api_iv_bitwise_or : ival -> ival -> ival
  val api_iv_bitwise_xor : ival -> ival -> ival
  val api_iv_bitwise_not : Z.t -> bool -> ival -> ival
  val api_iv_shift_left : ival -> ival -> ival
  val api_iv_shift_right : ival -> ival -> ival
  val api_iv_forward_comp_int : crel -> ival -> ival -> ctruth
  val api_iv_backward_comp_int_left : crel -> ival -> ival -> ival
  val api_iv_backward_mult_int_left : ival -> ival -> ival option cval_or_bottom
  val api_iv_reinterpret_as_float : fprec -> ival -> ival
  val api_iv_reinterpret_as_int : bool -> Z.t -> ival -> ival
  val api_iv_cast_float_to_int : bool -> Z.t -> ival -> ival
  val api_iv_cast_int_to_float : fprec -> ival -> ival
  val api_iv_cast_float_to_int_inverse : fprec -> ival -> ival option
  val api_iv_cast_int_to_float_inverse : fprec -> ival -> ival option

  (* Section 2: Cvalue.V operations (48 operations) *)
  val api_cv_bottom : cval
  val api_cv_top : cval
  val api_cv_top_int : cval
  val api_cv_singleton_zero : cval
  val api_cv_inject_int : Z.t -> cval
  val api_cv_inject_ival : ival -> cval
  val api_cv_inject_float32 : fval -> cval
  val api_cv_inject_float64 : fval -> cval
  val api_cv_inject_ptr : base_id -> ival -> cval
  val api_cv_is_bottom : cval -> bool
  val api_cv_is_arithmetic : cval -> bool
  val api_cv_is_isotropic : cval -> bool
  val api_cv_contains_zero : cval -> bool
  val api_cv_contains_non_zero : cval -> bool
  val api_cv_cardinal_zero_or_one : cval -> bool
  val api_cv_may_reach : base_id -> cval -> bool
  val api_cv_topify_with_origin : origin -> cval -> cval
  val api_cv_filter_base : (base_id -> bool) -> cval -> cval
  val api_cv_remove_escaping_locals : (base_id -> bool) -> cval -> cval
  val api_cv_replace_base : base_id -> base_id -> cval -> cval
  val api_cv_is_included : cval -> cval -> bool
  val api_cv_join : cval -> cval -> cval
  val api_cv_narrow : cval -> cval -> cval
  val api_cv_widen : Z.t list -> cval -> cval -> cval
  val api_cv_anisotropic_cast : Z.t -> cval -> cval
  val api_cv_extract_bits : bool -> Z.t -> Z.t -> Z.t -> cval -> cval
  val api_cv_shift_bits : Z.t -> cval -> cval
  val api_cv_merge_neutral_element : cval
  val api_cv_merge_distinct_bits : bool -> cval -> cval -> cval
  val api_cv_add_untyped : Z.t -> cval -> cval -> cval
  val api_cv_sub_untyped_pointwise : Z.t -> cval -> cval -> cval
  val api_cv_cast_int_to_int : Z.t -> bool -> cval -> cval
  val api_cv_mul : cval -> cval -> cval
  val api_cv_div : cval -> cval -> cval
  val api_cv_c_rem : cval -> cval -> cval
  val api_cv_shift_left : cval -> cval -> cval
  val api_cv_shift_right : cval -> cval -> cval
  val api_cv_bitwise_and : cval -> cval -> cval
  val api_cv_bitwise_or : cval -> cval -> cval
  val api_cv_bitwise_xor : cval -> cval -> cval
  val api_cv_bitwise_not : cval -> cval
  val api_cv_forward_comp_int : crel -> cval -> cval -> ctruth
  val api_cv_backward_comp_int_left : crel -> cval -> cval -> cval
  val api_cv_backward_comp_float32_left_true : crel -> cval -> cval -> cval
  val api_cv_backward_comp_float32_left_false : crel -> cval -> cval -> cval
  val api_cv_backward_comp_float64_left_true : crel -> cval -> cval -> cval
  val api_cv_backward_comp_float64_left_false : crel -> cval -> cval -> cval
  val api_cv_backward_mult_int_left : cval -> cval -> cval option cval_or_bottom

  (* Section 3: Cvalue_forward & Cvalue_backward operations (15 operations) *)
  val api_assume_non_zero : cval -> cval atruth
  val api_assume_bounded : Z.t -> Z.t -> cval -> cval atruth
  val api_assume_not_nan : fprec -> cval -> cval atruth
  val api_assume_pointer : cval -> cval atruth
  val api_assume_aligned : Z.t -> cval -> cval atruth
  val api_assume_comparable : base_env -> crel -> cval -> cval -> (cval * cval) atruth
  val api_forward_unop : unop -> ctype -> cval -> cval
  val api_forward_binop_int : binop -> ikind -> cval -> cval -> cval
  val api_forward_binop_float : fprec -> binop -> cval -> cval -> cval
  val api_forward_cast : ctype -> ctype -> cval -> cval
  val api_rewrap_integer : ikind -> cval -> cval
  val api_reinterpret : ctype -> cval -> cval
  val api_backward_unop : unop -> ctype -> cval -> cval -> cval option
  val api_backward_binop : binop -> ctype -> cval -> cval -> cval -> (cval * cval) option
  val api_backward_cast : ctype -> ctype -> cval -> cval -> cval option

  (* Section 4: Wave 2 extended Int_val operations (33 operations) *)
  val api_iv_join_v2 : Z.t -> ival -> ival -> ival option
  val api_iv_join_int_v2 : Z.t -> ival -> ival -> ival
  val api_iv_diff_if_one : Z.t -> ival -> ival -> ival
  val api_iv_diff : Z.t -> ival -> ival -> ival
  val api_iv_backward_comp_int_left_full : Z.t -> crel -> ival -> ival -> ival
  val api_iv_widen_full : Z.t -> Z.t option -> Z.t list -> ival -> ival -> ival option
  val api_iv_cardinal : ival -> Z.t option
  val api_iv_intersects : ival -> ival -> bool
  val api_iv_link : Z.t -> ival -> ival -> ival
  val api_iv_add_under : Z.t -> ival -> ival -> ival
  val api_iv_add_singleton : Z.t -> Z.t -> ival -> ival
  val api_iv_neg : Z.t -> ival -> ival
  val api_iv_abs : Z.t -> ival -> ival
  val api_iv_scale : Z.t -> Z.t -> ival -> ival
  val api_iv_scale_div : Z.t -> bool -> Z.t -> ival -> ival
  val api_iv_scale_div_under : Z.t -> bool -> Z.t -> ival -> ival
  val api_iv_scale_rem : Z.t -> bool -> Z.t -> ival -> ival
  val api_iv_subdivide : Z.t -> ival -> (ival * ival) option
  val api_iv_extract_bits : Z.t -> Z.t -> Z.t -> ival -> ival
  val api_iv_create_all_values : Z.t -> bool -> Z.t -> ival
  val api_iv_all_values : Z.t -> Z.t -> ival -> bool
  val api_iv_complement_under : Z.t -> Z.t -> bool -> ival -> ival
  val api_iv_add_int_v2 : Z.t -> ival -> ival -> ival
  val api_iv_sub_int_v2 : Z.t -> ival -> ival -> ival
  val api_iv_mul_v2 : Z.t -> ival -> ival -> ival
  val api_iv_div_v2 : Z.t -> ival -> ival -> ival
  val api_iv_ediv_v2 : Z.t -> ival -> ival -> ival
  val api_iv_c_rem_v2 : Z.t -> ival -> ival -> ival
  val api_iv_shift_left_v2 : Z.t -> ival -> ival -> ival
  val api_iv_shift_right_v2 : Z.t -> ival -> ival -> ival
  val api_iv_bitwise_and_precise : Z.t -> ival -> ival -> ival
  val api_iv_bitwise_or_precise : Z.t -> ival -> ival -> ival
  val api_iv_bitwise_xor_precise : Z.t -> ival -> ival -> ival

  (* Section 5: Wave 2 extended Ival operations (7 operations) *)
  val api_ival_narrow_full : Z.t -> ival -> ival -> ival
  val api_ival_intersects_v2 : ival -> ival -> bool
  val api_ival_reinterpret_as_int_v2 : Z.t -> bool -> Z.t -> ival -> ival
  val api_ival_extract_bits_v2 : Z.t -> Z.t -> Z.t -> Z.t -> ival -> ival
  val api_ival_subdivide : Z.t -> ival -> (ival * ival) option
  val api_ival_cardinal : ival -> Z.t option
  val api_ival_cardinal_zero_or_one : ival -> bool

  (* Section 6: Wave 2 extended Cvalue.V operations (19 operations) *)
  val api_cv_contains_zero_v2 : (base_id -> ival -> bool) -> cval -> bool
  val api_cv_cardinal_zero_or_one_v2 : cval -> bool
  val api_cv_intersects_v2 : cval -> cval -> bool
  val api_cv_forward_comp_int_v2 : bool -> crel -> cval -> cval -> ctruth
  val api_cv_diff_if_one : Z.t -> cval -> cval -> cval
  val api_cv_backward_comp_int_left_v2 : Z.t -> crel -> cval -> cval -> cval
  val api_cv_cast_int_to_int_v2 : Z.t -> origin -> Z.t -> Z.t -> bool -> cval -> cval
  val api_cv_reinterpret_as_int_v2 : Z.t -> origin -> Z.t -> Z.t -> bool -> cval -> cval
  val api_cv_add_untyped_v2 : Z.t -> origin -> Z.t -> cval -> cval -> cval
  val api_cv_add_untyped_under : Z.t -> Z.t -> cval -> cval -> cval
  val api_cv_sub_untyped_pointwise_v2 : Z.t -> cval -> cval -> ival
  val api_cv_bitwise_or_v2 : Z.t -> origin -> cval -> cval -> cval
  val api_cv_bitwise_and_v2 : Z.t -> origin -> cval -> cval -> cval
  val api_cv_bitwise_xor_v2 : Z.t -> origin -> cval -> cval -> cval
  val api_cv_extract_bits_v2 : Z.t -> origin -> bool -> Z.t -> Z.t -> Z.t -> Z.t -> cval -> bool * cval
  val api_cv_shift_bits_v2 : Z.t -> origin -> Z.t -> Z.t -> cval -> cval
  val api_cv_merge_distinct_bits_v2 : Z.t -> origin -> bool -> cval -> cval -> cval
  val api_cv_all_values_v2 : Z.t -> Z.t -> cval -> bool
  val api_cv_anisotropic_cast_v2 : Z.t -> Z.t -> cval -> cval
end

module Check : CVALUE_CORE = Cvalue_core_rocq

let zi = Z.of_int
let neg_zero = Int64.float_of_bits Int64.min_int
let ik_sint32 = { Check.ik_size = zi 32; ik_signed = true }
let iv_one_f32 = Check.api_iv_inject_float32 (Check.FItv (1.0, 1.0, false))
let iv_neg_zero_f32 = Check.api_iv_inject_float32 (Check.FItv (neg_zero, neg_zero, false))
let cv_one_f32 = Check.api_cv_inject_float32 (Check.FItv (1.0, 1.0, false))
let cv_0_10 = Check.api_cv_inject_ival (Check.api_iv_inject_range (Some (zi 0)) (Some (zi 10)))

let () =
  (* 1. Bug 1 fixed: int_val.ml:549 disjoint congruences *)
  let ev = Check.api_iv_inject_interval (Some (zi 0)) (Some (zi 20)) (zi 0) (zi 2) in
  let od = Check.api_iv_inject_interval (Some (zi 1)) (Some (zi 21)) (zi 1) (zi 2) in
  assert (Check.api_iv_forward_comp_int Check.CEq ev od = Check.CTFalse);
  assert (Check.api_iv_forward_comp_int Check.CNe ev od = Check.CTTrue);

  (* 2. Bug 2 fixed: Ival.narrow {0} {-0.0} = Bottom and [0..1] /\ {-0.0} = Bottom *)
  assert (Check.api_iv_is_bottom (Check.api_iv_narrow Check.api_iv_zero iv_neg_zero_f32));
  let iv01 = Check.api_iv_inject_range (Some (zi 0)) (Some (zi 1)) in
  assert (Check.api_iv_is_bottom (Check.api_iv_narrow iv01 iv_neg_zero_f32));

  (* 3. Bug 3 fixed: cast_int_to_float_inverse on {5} returns None without crash *)
  assert (Check.api_iv_cast_int_to_float_inverse Check.Single (Check.api_iv_inject_singleton (zi 5)) = None);

  (* 4. Bug 4 fixed: merge_distinct_bits on {1.0} + {1} returns CVTop without crash *)
  assert (Check.api_cv_merge_distinct_bits true cv_one_f32 (Check.api_cv_inject_int (zi 1))
          = Check.CVTop (Check.BSFin [], zi 0));

  (* 5. Bug 5 fixed: cast_int_to_int ~size:8 ~signed:false on {1.0} returns [0..255] *)
  let c8 = Check.api_cv_cast_int_to_int (zi 8) false cv_one_f32 in
  assert (Check.api_cv_is_included (Check.api_cv_inject_int (zi 0)) c8);
  assert (Check.api_cv_is_included (Check.api_cv_inject_int (zi 255)) c8);
  assert (not (Check.api_cv_is_included (Check.api_cv_inject_int (zi 256)) c8));

  (* 6. Bug 6 fixed: assume_pointer {1.0} returns TFalse *)
  assert (Check.api_assume_pointer cv_one_f32 = Check.TFalse);

  (* 7. Bug 7 fixed: forward_binop_int PlusA on {1.0} + [0..10] returns CVTop without crash *)
  assert (Check.api_forward_binop_int Check.BPlusA ik_sint32 cv_one_f32 cv_0_10
          = Check.CVTop (Check.BSFin [], zi 0));

  (* 8. Bug 8 fixed: backward_binop Eq with res={1.0} returns Some(v1, v2) without crash *)
  assert (Check.api_backward_binop Check.BEq (Check.CTInt ik_sint32) cv_0_10 cv_0_10 cv_one_f32
          = Some (cv_0_10, cv_0_10));

  (* 9. Bug 9 fixed: iv_widen on [0..8] vs {1.0} returns None without crash *)
  let iv08 = Check.api_iv_inject_range (Some (zi 0)) (Some (zi 8)) in
  assert (Check.api_iv_widen [] iv08 iv_one_f32 = None);

  (* 10. Bug 10 fixed (Trap #4): Ival.intersects on Bottom, NaN, and -0.0/+0.0 *)
  let iv_nan_f32 = Check.api_iv_inject_float32 Check.FNaN in
  let iv_pos_zero_f32 = Check.api_iv_inject_float32 (Check.FItv (0.0, 0.0, false)) in
  assert (not (Check.api_ival_intersects_v2 Check.api_iv_bottom Check.api_iv_bottom));
  assert (Check.api_ival_intersects_v2 iv_nan_f32 iv_nan_f32);
  assert (not (Check.api_ival_intersects_v2 iv_neg_zero_f32 iv_pos_zero_f32));

  (* 11. Wave 2 Trap #6: congruence-preserving Set U Itv join *)
  let sc = zi 8 in
  let ev2_10 = Check.api_iv_inject_interval (Some (zi 2)) (Some (zi 20)) (zi 0) (zi 2) in
  (match Check.api_iv_join_v2 sc Check.api_iv_zero ev2_10 with
   | Some (Check.ITop t) ->
       assert (t.Check.min = Some (zi 0) && t.Check.max = Some (zi 20) &&
               t.Check.rem = zi 0 && t.Check.modu = zi 2)
   | _ -> assert false);

  (* 12. Wave 2 Trap #7: diff_if_one Itv->Set demotion when cardinal = sc + 1 *)
  let d4 = Check.api_iv_diff_if_one sc iv08 (Check.api_iv_inject_singleton (zi 4)) in
  assert (d4 = Check.ISet (List.map zi [0; 1; 2; 3; 5; 6; 7; 8]));
  let ne4 = Check.api_iv_backward_comp_int_left_full sc Check.CNe iv08 (Check.api_iv_inject_singleton (zi 4)) in
  assert (ne4 = d4);

  (* 13. Wave 2 Trap #8: precise bit-by-bit Int_val bitwise ops *)
  let ev0_20 = Check.api_iv_inject_interval (Some (zi 0)) (Some (zi 20)) (zi 0) (zi 2) in
  let bw_and = Check.api_iv_bitwise_and_precise sc ev0_20 (Check.api_iv_inject_singleton (zi 3)) in
  assert (bw_and = Check.ISet [zi 0; zi 2]);

  (* 14. Wave 2 Trap #9: ival_narrow_full on ill-typed Float /\ non-zero Int -> Top *)
  assert (Check.api_ival_narrow_full sc iv_one_f32 (Check.api_iv_inject_singleton (zi 5)) = Check.api_iv_top);
  assert (Check.api_ival_narrow_full sc Check.api_iv_zero iv_pos_zero_f32 = Check.api_iv_zero);
  assert (Check.api_iv_is_bottom (Check.api_ival_narrow_full sc Check.api_iv_zero iv_neg_zero_f32));

  (* 15. Wave 2 float bit reinterpretation via FvalBits *)
  let f1_bits = Check.api_ival_reinterpret_as_int_v2 sc true (zi 32) iv_one_f32 in
  assert (f1_bits = Check.ISet [zi 0x3f800000]);

  (* 16. Wave 2 Trap #14 & Cvalue.V upgrades *)
  let ptr_b1 = Check.api_cv_inject_ptr (zi 1) (Check.api_iv_inject_singleton (zi 16)) in
  assert (not (Check.api_cv_contains_zero_v2 (fun _ _ -> true) ptr_b1));
  assert (Check.api_cv_contains_zero_v2 (fun b _ -> not (Z.equal b (zi 1))) ptr_b1);
  assert (Check.api_cv_bitwise_or_v2 sc (zi 0) Check.api_cv_singleton_zero ptr_b1 = ptr_b1);
  let (g_full, ex_full) = Check.api_cv_extract_bits_v2 sc (zi 0) true (zi 0) (zi 63) (zi 64) (zi 64) ptr_b1 in
  assert (not g_full && ex_full = ptr_b1);
  assert (Check.api_cv_all_values_v2 sc (zi 0) Check.api_cv_bottom);
  let m_nc = Check.api_cv_merge_distinct_bits_v2 sc (zi 7) false Check.api_cv_bottom ptr_b1 in
  assert (m_nc = Check.CVTop (Check.BSFin [zi 1], zi 7));

  print_endline "OCaml CVALUE_CORE + CVALUE_DIFF signature + smoke check passed."
"""

code = code.replace("module Check : CVALUE_CORE = Cvalue_core_rocq", "module Check : CVALUE_CORE = Cvalue_diff_rocq\nlet _ = Cvalue_core_rocq.api_cv_add_untyped_v2\nlet _ = Cvalue_core_rocq.api_assume_pointer\nlet _ = Cvalue_core_rocq.api_backward_binop\nlet _ = Cvalue_core_rocq.iv_narrow")
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml cvalue_core_rocq.mli cvalue_core_rocq.ml \
    cvalue_diff_rocq.mli cvalue_diff_rocq.ml sig_check.ml \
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
    "extracted/cvalue_core_rocq.ml",
    "extracted/cvalue_core_rocq.mli",
    "extracted/cvalue_diff_rocq.ml",
    "extracted/cvalue_diff_rocq.mli",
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
    "zero_axioms_core": True,
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "exported_operations_count": 165,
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
        "refute_buggy_int_val_forward_comp": "refuted",
        "refute_buggy_ival_narrow_zero_neg_zero": "refuted",
        "refute_buggy_cast_int_to_float_inverse_int": "refuted",
        "refute_buggy_merge_distinct_bits_float": "refuted",
        "refute_buggy_cast_int_to_int_float": "refuted",
        "refute_buggy_assume_pointer_float": "refuted",
        "refute_buggy_forward_binop_int_float": "refuted",
        "refute_buggy_backward_binop_float": "refuted",
        "refute_buggy_ival_widen_int_float": "refuted",
        "refute_buggy_ival_intersects_bottom": "refuted",
        "refute_buggy_ival_intersects_nan_unsound": "refuted",
        "refute_buggy_ival_intersects_signed_zeros": "refuted",
    },
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_values",
        "upstream_reference": "coq-compcert 3.18 (compcert.common.Values, compcert.common.Memory, compcert.lib.Integers, compcert.lib.Floats, compcert.lib.IEEE754_extra)",
        "value_kinds_covered": [
            "Vint",
            "Vlong",
            "Vsingle",
            "Vfloat",
            "Vptr",
        ],
        "bridge_theorem_count": theorems_by_file["CvalCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["CvalCompCertBridge.v"],
        "zero_custom_axioms": True,
    },
    "offsetmap_bridge": {
        "mode": "direct_composition_offsetmap_core",
        "upstream_reference": "OffsetmapVerified (BitVal, TrOffset, VOrUninit, OffsetmapSpec, OffsetmapRead, OffsetmapWrite)",
        "bridge_theorem_count": theorems_by_file["CvalOffsetmapBridge.v"],
        "bridge_lemma_count": lemmas_by_file["CvalOffsetmapBridge.v"],
        "zero_custom_axioms": True,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "extraction_directives_identical": True,
    "extraction_directive_count": parity["directives"],
    "core_blocks_in_diff_module": parity["core_blocks_in_diff_module"],
    "core_blocks_alpha_renamed": parity["core_blocks_alpha_renamed"],
    "frama_c_facing_operations": parity["core_operations"],
    "diff_harness_operations": parity["diff_operations"],
    "extracted_files": [
        "extracted/cvalue_core_rocq.ml",
        "extracted/cvalue_core_rocq.mli",
        "extracted/cvalue_diff_rocq.ml",
        "extracted/cvalue_diff_rocq.mli",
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
