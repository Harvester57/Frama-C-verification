#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

mkdir -p extracted

ROCQ_FILES=(
  BitVal.v
  IntIntervals.v
  TrOffset.v
  VOrUninit.v
  VOrUninitFlags.v
  IntIntervalsExt.v
  OffsetmapSpec.v
  OffsetmapLattice.v
  OffsetmapRead.v
  OffsetmapWrite.v
  OffsetmapSlice.v
  OffsetmapApi.v
  OffsetmapParam.v
  OffsetmapParamOps.v
  OffsetmapParamInst.v
  NegativeWitnesses.v
  OffsetmapCompCertBridge.v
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

echo "[2/6] Running clean offline Rocq 9.2 + CompCert 3.18 build and extraction via dune in isolated workspace..."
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
    "OffsetmapCompCertBridge.c99_load_bool_sound",
    "OffsetmapCompCertBridge.c99_load_int8unsigned_sound",
    "OffsetmapCompCertBridge.c99_load_int8signed_sound",
    "OffsetmapCompCertBridge.c99_load_int16unsigned_sound",
    "OffsetmapCompCertBridge.c99_load_int16signed_sound",
    "OffsetmapCompCertBridge.c99_load_int32_sound",
    "OffsetmapCompCertBridge.c99_load_int64_sound",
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
    f"{reals_only_count} Stdlib.Reals-only (upstream CompCert Mem.load/decode_val), 0 unexpected axioms."
)
PY

echo "[4/6] Copying extracted OCaml files, checking zero Obj.magic / assert false / == / mutable refs and Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (offsetmap_core_rocq); ExtractDiff.v extracts what the
# differential harness links (offsetmap_diff_rocq): the same operations and those no Frama-C file calls.
python3 - "$BUILD_DIR/default" <<'PY'
import pathlib, re, sys

for name in ("offsetmap_core_rocq.ml", "offsetmap_core_rocq.mli", "offsetmap_diff_rocq.ml", "offsetmap_diff_rocq.mli"):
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
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs in extracted/offsetmap_{core,diff}_rocq.{ml,mli} (LF).")
PY
EXTRA_EXTRACTED="$(ls extracted | grep -Ev '^offsetmap_(core|diff)_rocq\.mli?$' || true)"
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

# Every block of the core module must appear in the diff module, verbatim or alpha-equivalent:
# the same tokens up to a consistent one-to-one renaming of names that are local in both. The
# diff module defines globals the core module does not (abs_rem, a slice accessor of the
# whole-map model), and extraction renames a local binder that would shadow one (abs_rem ->
# abs_rem0 in om_extract_and_stitch_step); a renamed global, literal, constructor or qualified
# name, or two locals merged into one, fails the check.
OCAML_KEYWORDS = set("""and as assert begin class constraint do done downto else end exception external false for
fun function functor if in include inherit initializer lazy let match method module mutable new nonrec object of
open or private rec sig struct then to true try type val virtual when while with""".split())
TOKEN = re.compile(r"[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+|[A-Za-z_][A-Za-z0-9_']*|\d[\d_]*|\(\*\*.*?\*\*\)|\"(?:[^\"\\]|\\.)*\"|\S", re.S)

def split_blocks(text):
    lines = []
    for line in text.split("\n"):
        # A module header and its closing line are blocks of their own: two extractions of
        # the same module keep the items each needs, so they differ in the items they hold.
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
    core_text = pathlib.Path(f"extracted/offsetmap_core_rocq.{ext}").read_text(encoding="utf-8")
    diff_text = pathlib.Path(f"extracted/offsetmap_diff_rocq.{ext}").read_text(encoding="utf-8")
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
        sys.exit(f"ERROR: {len(missing)} blocks of offsetmap_core_rocq.{ext} are not in offsetmap_diff_rocq.{ext}: {missing[:3]}")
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
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of offsetmap_core_rocq found in offsetmap_diff_rocq "
      f"({renamed['ml'] + renamed['mli']} of them with local binders renamed).")
PARITY

echo "[5/6] Compiling Zarith shim + both extractions + 55-op OFFSETMAP_CORE / 117-op OFFSETMAP_DIFF signatures & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f extracted/offsetmap_core_rocq.ml "$TMP_COMPILE/offsetmap_core_rocq.ml"
cp -f extracted/offsetmap_core_rocq.mli "$TMP_COMPILE/offsetmap_core_rocq.mli"
cp -f extracted/offsetmap_diff_rocq.ml "$TMP_COMPILE/offsetmap_diff_rocq.ml"
cp -f extracted/offsetmap_diff_rocq.mli "$TMP_COMPILE/offsetmap_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" <<'PY'
import pathlib, sys

code = """module type OFFSETMAP_CORE = sig
  type 'a or_bottom = Bottom | Value of 'a
  type int_intervals = IItvBot | IItvTop | IItvList of (Z.t * Z.t) list
  type base_validity =
    | VInvalid
    | VEmpty
    | VKnown of Z.t * Z.t
    | VUnknown of Z.t * Z.t * Z.t
    | VVariable of bool * Z.t * Z.t
  type tr_offset =
    | TrInvalid
    | TrSet of Z.t list
    | TrInterval of Z.t * Z.t * Z.t
    | TrOverlap of Z.t * Z.t
  type v_flags = { v_init : bool; v_esc : bool }

  (* 9 Int_Intervals ops *)
  val itv_is_top : int_intervals -> bool
  val itv_inject_bounds : Z.t -> Z.t -> int_intervals
  val itv_inject_list : (Z.t * Z.t) list -> int_intervals
  val itv_is_included : int_intervals -> int_intervals -> bool
  val itv_intersects : int_intervals -> int_intervals -> bool
  val itv_join : int_intervals -> int_intervals -> int_intervals
  val itv_narrow : int_intervals -> int_intervals -> int_intervals
  val itv_diff : int_intervals -> int_intervals -> int_intervals
  val itv_project_singleton : int_intervals -> (Z.t * Z.t) option

  (* 1 Tr_offset op *)
  val size_from_validity : base_validity -> Z.t or_bottom

  (* 23 V_Or_Uninitialized flag-only ops *)
  val vou_flags_make : bool -> bool -> v_flags
  val vou_flags_bottom : v_flags
  val vou_flags_uninitialized : v_flags
  val vou_flags_top : v_flags
  val vou_flags_is_initialized : v_flags -> bool
  val vou_flags_is_noesc : v_flags -> bool
  val vou_flags_is_indeterminate : v_flags -> bool
  val vou_flags_is_bottom : v_flags -> bool -> bool
  val vou_flags_cardinal_zero_or_one : v_flags -> bool -> bool -> bool
  val vou_flags_is_included : v_flags -> v_flags -> bool
  val vou_flags_join : v_flags -> v_flags -> v_flags
  val vou_flags_narrow : v_flags -> v_flags -> v_flags
  val vou_flags_link : v_flags -> v_flags -> v_flags
  val vou_flags_meet : v_flags -> v_flags -> v_flags
  val vou_flags_widen : v_flags -> v_flags -> v_flags
  val vou_flags_reduce_by_initializedness : bool -> v_flags -> v_flags
  val vou_flags_reduce_by_danglingness : bool -> v_flags -> v_flags
  val vou_flags_remove_indeterminateness : v_flags -> v_flags
  val vou_flags_extract_bits : v_flags -> v_flags
  val vou_flags_shift_bits : v_flags -> v_flags
  val vou_flags_merge_distinct_bits : v_flags -> v_flags -> v_flags
  val vou_flags_anisotropic_cast : v_flags -> v_flags
  val vou_flags_unspecify_escaping_locals : bool -> bool -> v_flags -> v_flags * bool

  (* 6 Int_Intervals & Tr_offset extended ops *)
  type ival_in_ext =
    | IExtBot
    | IExtSet of Z.t list
    | IExtItv of Z.t option * Z.t option * Z.t * Z.t
  type tr_offset_plan =
    | TrPlanInvalid
    | TrPlanExactSet of Z.t list
    | TrPlanExactInterval of Z.t * Z.t * Z.t
    | TrPlanImpreciseInterval of Z.t * Z.t * Z.t * Z.t * bool
    | TrPlanOverlap of Z.t * Z.t

  val itv_inject_itv : Z.t * Z.t -> int_intervals
  val itv_link : int_intervals -> int_intervals -> int_intervals
  val itv_meet : int_intervals -> int_intervals -> int_intervals
  val itv_from_ival_size_ext : Z.t -> ival_in_ext -> Z.t -> int_intervals
  val itv_from_ival_size_under_ext : Z.t -> ival_in_ext -> Z.t -> int_intervals
  val om_trim_by_validity_ext : Z.t -> ival_in_ext -> Z.t -> base_validity -> tr_offset_plan

  (* 16 Parametric Option B Offsetmap.Make slice/node algebra ops *)
  type 'v v_ops = {
    vop_equal : 'v -> 'v -> bool;
    vop_is_isotropic : 'v -> bool;
    vop_cardinal_zero_or_one : 'v -> bool;
    vop_is_included : 'v -> 'v -> bool;
    vop_join : 'v -> 'v -> 'v;
    vop_topify : 'v -> 'v;
    vop_anisotropic_cast : Z.t -> 'v -> 'v;
    vop_extract_bits : Z.t -> Z.t -> Z.t -> 'v -> 'v;
    vop_shift_bits : Z.t -> Z.t -> 'v -> 'v;
    vop_merge_distinct_bits : bool -> 'v -> 'v -> 'v;
    vop_merge_neutral : 'v;
  }
  type merge_mode =
    | MergeGeneric
    | MergeJoin
    | MergeNarrowReinterpret
  type copy_slice_plan =
    | CopyBottom
    | CopyEmpty
    | CopyOffsets of tr_offset
  type paste_slice_plan =
    | PasteBottom
    | PasteNoop
    | PasteFastSingleUpdate
    | PasteExactOffsets of bool * Z.t list
    | PasteExactStride of bool * Z.t * Z.t * Z.t
    | PasteApproxFind of bool

  val om_extract_bits_bounds : bool -> Z.t -> Z.t -> Z.t -> Z.t * Z.t
  val om_merge_bits_offset : bool -> Z.t -> Z.t -> Z.t -> Z.t
  val om_realign : Z.t -> Z.t -> Z.t -> Z.t -> Z.t
  val om_is_above : Z.t -> Z.t -> Z.t -> Z.t -> bool
  val om_normalize_rem_modu : ('v -> bool) -> Z.t -> Z.t -> 'v -> Z.t * Z.t
  val om_copy_node_params : Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> (Z.t * Z.t) * Z.t
  val om_are_mergeable_nodes : ('v -> 'v -> bool) -> ('v -> bool) -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> Z.t -> 'v -> bool
  val om_is_included_node_step : ('v -> bool) -> ('v -> 'v -> bool) -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> bool
  val om_extract_and_stitch : 'v v_ops -> bool -> bool -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> 'v -> 'v
  val om_merge_node_decision : 'v v_ops -> bool -> merge_mode -> (Z.t -> 'v -> 'v -> 'v) -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> 'v -> (Z.t * Z.t) * 'v
  val om_widen_node_step : 'v v_ops -> bool -> (Z.t -> 'v -> 'v -> 'v) -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> 'v -> (Z.t * Z.t) * 'v
  val om_weak_update_node_step : 'v v_ops -> bool -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> (((Z.t * Z.t) * Z.t) * Z.t) * 'v
  val om_tr_offset_approximates : Z.t -> tr_offset -> Z.t -> bool
  val om_update_under_approx : base_validity -> tr_offset_plan -> bool
  val om_copy_slice_plan : base_validity -> ival_in_ext -> Z.t -> copy_slice_plan
  val om_paste_slice_plan : Z.t -> base_validity -> bool -> bool -> Z.t -> ival_in_ext -> paste_slice_plan
end

module type OFFSETMAP_DIFF = sig
  type 'a or_bottom = Bottom | Value of 'a
  type ival_in = IBot | IRange of Z.t option * Z.t option * Z.t * Z.t
  type int_intervals = IItvBot | IItvTop | IItvList of (Z.t * Z.t) list
  type base_validity =
    | VInvalid
    | VEmpty
    | VKnown of Z.t * Z.t
    | VUnknown of Z.t * Z.t * Z.t
    | VVariable of bool * Z.t * Z.t
  type tr_offset =
    | TrInvalid
    | TrSet of Z.t list
    | TrInterval of Z.t * Z.t * Z.t
    | TrOverlap of Z.t * Z.t
  type v_flags = { v_init : bool; v_esc : bool }
  type v_scalar =
    | VBot
    | VZero
    | VInt of Z.t option * Z.t option * Z.t * Z.t
    | VTop
  type v_or_uninit = { vou_flags : v_flags; vou_val : v_scalar }
  type slice = {
    sl_lo : Z.t;
    sl_hi : Z.t;
    sl_rem : Z.t;
    sl_modu : Z.t;
    sl_val : v_or_uninit;
  }
  type offsetmap = slice list

  (* 15 Int_Intervals ops *)
  val itv_bottom : int_intervals
  val itv_top : int_intervals
  val itv_is_top : int_intervals -> bool
  val itv_is_bottom : int_intervals -> bool
  val itv_mem : Z.t -> int_intervals -> bool
  val itv_inject_bounds : Z.t -> Z.t -> int_intervals
  val itv_inject_list : (Z.t * Z.t) list -> int_intervals
  val itv_is_included : int_intervals -> int_intervals -> bool
  val itv_intersects : int_intervals -> int_intervals -> bool
  val itv_join : int_intervals -> int_intervals -> int_intervals
  val itv_narrow : int_intervals -> int_intervals -> int_intervals
  val itv_diff : int_intervals -> int_intervals -> int_intervals
  val itv_project_singleton : int_intervals -> (Z.t * Z.t) option
  val itv_from_ival_size : ival_in -> Z.t -> int_intervals
  val itv_from_ival_size_under : ival_in -> Z.t -> int_intervals

  (* 3 Tr_offset ops *)
  val is_weak_validity : base_validity -> bool
  val size_from_validity : base_validity -> Z.t or_bottom
  val trim_by_validity : ival_in -> Z.t -> base_validity -> tr_offset

  (* 23 V_Or_Uninitialized ops *)
  val vou_bottom : v_or_uninit
  val vou_uninitialized : v_or_uninit
  val vou_zero : v_or_uninit
  val vou_top : v_or_uninit
  val vou_singleton : Z.t -> v_or_uninit
  val vou_of_ival : ival_in -> v_or_uninit
  val vou_is_bottom : v_or_uninit -> bool
  val vou_is_isotropic : v_or_uninit -> bool
  val vou_topify : v_or_uninit -> v_or_uninit
  val vou_anisotropic_cast : Z.t -> v_or_uninit -> v_or_uninit
  val vou_extract_bits : bool -> Z.t -> Z.t -> Z.t -> v_or_uninit -> v_or_uninit
  val vou_shift_bits : Z.t -> v_or_uninit -> v_or_uninit
  val vou_merge_distinct_bits : bool -> v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_merge_neutral_element : v_or_uninit
  val vou_is_included : v_or_uninit -> v_or_uninit -> bool
  val vou_join : v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_narrow : v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_narrow_reinterpret : bool -> Z.t -> v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_widen : v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_cardinal_zero_or_one : v_or_uninit -> bool
  val vou_reduce_by_initializedness : bool -> v_or_uninit -> v_or_uninit
  val vou_reduce_by_danglingness : bool -> v_or_uninit -> v_or_uninit
  val vou_remove_indeterminateness : v_or_uninit -> v_or_uninit

  (* 25 Offsetmap ops *)
  val om_empty : offsetmap
  val om_create : Z.t -> v_or_uninit -> Z.t -> offsetmap
  val om_create_isotropic : Z.t -> v_or_uninit -> offsetmap
  val om_size : offsetmap -> Z.t
  val om_bounds : offsetmap -> (Z.t * Z.t) option
  val om_is_single_interval : offsetmap -> bool
  val om_single_interval_value : offsetmap -> v_or_uninit option
  val om_is_same_value : offsetmap -> v_or_uninit -> bool
  val om_cardinal_zero_or_one : offsetmap -> bool
  val om_is_included : offsetmap -> offsetmap -> bool
  val om_join : offsetmap -> offsetmap -> offsetmap
  val om_narrow : offsetmap -> offsetmap -> offsetmap or_bottom
  val om_narrow_reinterpret : bool -> offsetmap -> offsetmap -> offsetmap or_bottom
  val om_widen : offsetmap -> offsetmap -> offsetmap
  val om_map_on_values : (v_or_uninit -> v_or_uninit) -> offsetmap -> offsetmap
  val om_find : bool -> bool -> base_validity -> ival_in -> Z.t -> offsetmap -> v_or_uninit
  val om_find_single : bool -> bool -> Z.t -> Z.t -> offsetmap -> v_or_uninit
  val om_find_imprecise : int_intervals -> offsetmap -> v_or_uninit
  val om_find_imprecise_everywhere : offsetmap -> v_or_uninit
  val om_add : bool -> Z.t -> Z.t -> Z.t -> Z.t -> v_or_uninit -> offsetmap -> offsetmap
  val om_update : bool -> bool -> base_validity -> ival_in -> Z.t -> v_or_uninit -> Z.t -> offsetmap -> offsetmap or_bottom
  val om_update_under : bool -> bool -> base_validity -> ival_in -> Z.t -> v_or_uninit -> Z.t -> offsetmap -> offsetmap or_bottom
  val om_update_imprecise_everywhere : base_validity -> v_or_uninit -> offsetmap -> offsetmap or_bottom
  val om_copy_slice : Z.t -> Z.t -> offsetmap -> offsetmap or_bottom
  val om_paste_slice : base_validity -> bool -> offsetmap -> Z.t -> ival_in -> offsetmap -> offsetmap or_bottom

  (* 23 V_Or_Uninitialized flag-only ops *)
  val vou_flags_make : bool -> bool -> v_flags
  val vou_flags_bottom : v_flags
  val vou_flags_uninitialized : v_flags
  val vou_flags_top : v_flags
  val vou_flags_is_initialized : v_flags -> bool
  val vou_flags_is_noesc : v_flags -> bool
  val vou_flags_is_indeterminate : v_flags -> bool
  val vou_flags_is_bottom : v_flags -> bool -> bool
  val vou_flags_cardinal_zero_or_one : v_flags -> bool -> bool -> bool
  val vou_flags_is_included : v_flags -> v_flags -> bool
  val vou_flags_join : v_flags -> v_flags -> v_flags
  val vou_flags_narrow : v_flags -> v_flags -> v_flags
  val vou_flags_link : v_flags -> v_flags -> v_flags
  val vou_flags_meet : v_flags -> v_flags -> v_flags
  val vou_flags_widen : v_flags -> v_flags -> v_flags
  val vou_flags_reduce_by_initializedness : bool -> v_flags -> v_flags
  val vou_flags_reduce_by_danglingness : bool -> v_flags -> v_flags
  val vou_flags_remove_indeterminateness : v_flags -> v_flags
  val vou_flags_extract_bits : v_flags -> v_flags
  val vou_flags_shift_bits : v_flags -> v_flags
  val vou_flags_merge_distinct_bits : v_flags -> v_flags -> v_flags
  val vou_flags_anisotropic_cast : v_flags -> v_flags
  val vou_flags_unspecify_escaping_locals : bool -> bool -> v_flags -> v_flags * bool

  (* 8 Int_Intervals & Tr_offset extended ops *)
  type ival_in_ext =
    | IExtBot
    | IExtSet of Z.t list
    | IExtItv of Z.t option * Z.t option * Z.t * Z.t
  type tr_offset_plan =
    | TrPlanInvalid
    | TrPlanExactSet of Z.t list
    | TrPlanExactInterval of Z.t * Z.t * Z.t
    | TrPlanImpreciseInterval of Z.t * Z.t * Z.t * Z.t * bool
    | TrPlanOverlap of Z.t * Z.t

  val ival_in_to_ext : ival_in -> ival_in_ext
  val itv_inject_itv : Z.t * Z.t -> int_intervals
  val itv_link : int_intervals -> int_intervals -> int_intervals
  val itv_meet : int_intervals -> int_intervals -> int_intervals
  val itv_from_ival_size_ext : Z.t -> ival_in_ext -> Z.t -> int_intervals
  val itv_from_ival_size_under_ext : Z.t -> ival_in_ext -> Z.t -> int_intervals
  val trim_by_validity_ext : ival_in_ext -> Z.t -> base_validity -> tr_offset
  val om_trim_by_validity_ext : Z.t -> ival_in_ext -> Z.t -> base_validity -> tr_offset_plan

  (* 20 Parametric Option B Offsetmap.Make slice/node algebra ops *)
  type 'v v_ops = {
    vop_equal : 'v -> 'v -> bool;
    vop_is_isotropic : 'v -> bool;
    vop_cardinal_zero_or_one : 'v -> bool;
    vop_is_included : 'v -> 'v -> bool;
    vop_join : 'v -> 'v -> 'v;
    vop_topify : 'v -> 'v;
    vop_anisotropic_cast : Z.t -> 'v -> 'v;
    vop_extract_bits : Z.t -> Z.t -> Z.t -> 'v -> 'v;
    vop_shift_bits : Z.t -> Z.t -> 'v -> 'v;
    vop_merge_distinct_bits : bool -> 'v -> 'v -> 'v;
    vop_merge_neutral : 'v;
  }
  type merge_mode =
    | MergeGeneric
    | MergeJoin
    | MergeNarrowReinterpret
  type copy_slice_plan =
    | CopyBottom
    | CopyEmpty
    | CopyOffsets of tr_offset
  type paste_slice_plan =
    | PasteBottom
    | PasteNoop
    | PasteFastSingleUpdate
    | PasteExactOffsets of bool * Z.t list
    | PasteExactStride of bool * Z.t * Z.t * Z.t
    | PasteApproxFind of bool

  val om_extract_bits_bounds : bool -> Z.t -> Z.t -> Z.t -> Z.t * Z.t
  val om_merge_bits_offset : bool -> Z.t -> Z.t -> Z.t -> Z.t
  val om_realign : Z.t -> Z.t -> Z.t -> Z.t -> Z.t
  val om_is_above : Z.t -> Z.t -> Z.t -> Z.t -> bool
  val om_normalize_rem_modu : ('v -> bool) -> Z.t -> Z.t -> 'v -> Z.t * Z.t
  val om_copy_node_params : Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> (Z.t * Z.t) * Z.t
  val om_subspan_params : Z.t -> Z.t -> Z.t -> Z.t -> (Z.t * Z.t) * Z.t
  val om_are_mergeable_nodes : ('v -> 'v -> bool) -> ('v -> bool) -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> Z.t -> 'v -> bool
  val om_is_included_node_step : ('v -> bool) -> ('v -> 'v -> bool) -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> bool
  val om_extract_and_stitch_step : 'v v_ops -> bool -> bool -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> 'v -> Z.t * 'v
  val om_extract_and_stitch : 'v v_ops -> bool -> bool -> Z.t -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> 'v -> 'v
  val om_find_slice_fold : 'v v_ops -> bool -> bool -> Z.t -> Z.t -> ((((Z.t * Z.t) * Z.t) * Z.t) * 'v) list -> 'v
  val om_merge_node_generic : 'v v_ops -> bool -> (Z.t -> 'v -> 'v -> 'v) -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> 'v -> (Z.t * Z.t) * 'v
  val om_merge_node_decision : 'v v_ops -> bool -> merge_mode -> (Z.t -> 'v -> 'v -> 'v) -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> 'v -> (Z.t * Z.t) * 'v
  val om_widen_node_step : 'v v_ops -> bool -> (Z.t -> 'v -> 'v -> 'v) -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> 'v -> (Z.t * Z.t) * 'v
  val om_weak_update_node_step : 'v v_ops -> bool -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> Z.t -> Z.t -> Z.t -> Z.t -> 'v -> (((Z.t * Z.t) * Z.t) * Z.t) * 'v
  val om_tr_offset_approximates : Z.t -> tr_offset -> Z.t -> bool
  val om_update_under_approx : base_validity -> tr_offset_plan -> bool
  val om_copy_slice_plan : base_validity -> ival_in_ext -> Z.t -> copy_slice_plan
  val om_paste_slice_plan : Z.t -> base_validity -> bool -> bool -> Z.t -> ival_in_ext -> paste_slice_plan
end

(* What Frama-C links: the 55 operations of Extract.v. *)
module Core_check : OFFSETMAP_CORE = Offsetmap_core_rocq

(* What the differential harness links: those and the 62 operations no Frama-C file calls. *)
module Check : OFFSETMAP_DIFF = Offsetmap_diff_rocq

let zi = Z.of_int

let () =
  (* 1. Bug 1 fixed: paste_slice on IBot returns Bottom (no crash), and VInvalid/size=0 returns Bottom *)
  let src8 = Check.om_create_isotropic (zi 8) Check.vou_zero in
  let dst32 = Check.om_create_isotropic (zi 32) Check.vou_zero in
  assert (Check.om_paste_slice (Check.VKnown (zi 0, zi 31)) true src8 (zi 8) Check.IBot dst32 = Check.Bottom);
  assert (Check.om_paste_slice Check.VInvalid true Check.om_empty (zi 0) (Check.IRange (Some (zi 0), Some (zi 0), zi 0, zi 1)) dst32 = Check.Bottom);

  (* 2. Bug 2 fixed: update_under on TrOverlap returns dst unchanged (no Top_int over-approximation) *)
  let dst72 = Check.om_create_isotropic (zi 72) Check.vou_zero in
  let offs_ov = Check.IRange (Some (zi 0), Some (zi 64), zi 0, zi 4) in
  assert (Check.om_update_under true false (Check.VKnown (zi 0, zi 71)) offs_ov (zi 8) (Check.vou_singleton (zi 1)) (zi 100) dst72 = Check.Value dst72);

  (* 3. Bug 3 fixed: vou_widen preserves uninit/esc flags from v1 *)
  let v1 = { Check.vou_flags = { Check.v_init = false; v_esc = false }; vou_val = Check.VZero } in
  let v2 = Check.vou_singleton (zi 1) in
  let w = Check.vou_widen v1 v2 in
  assert (w.Check.vou_flags.Check.v_init = false);
  assert (Check.vou_is_included (Check.vou_join v1 v2) w);

  (* 4. Bug 4 fixed: weak add of isotropic {0} over [4..11]->{255} includes 240 (topifies instead of keeping {0;255}) *)
  let m16 = Check.om_create_isotropic (zi 16) Check.vou_zero in
  let m16 = Check.om_add true (zi 4) (zi 11) (zi 0) (zi 8) (Check.vou_singleton (zi 255)) m16 in
  let m16_w = Check.om_add false (zi 0) (zi 15) (zi 0) (zi 1) Check.vou_zero m16 in
  let r4 = Check.om_find_single true true (zi 4) (zi 8) m16_w in
  assert (Check.vou_is_included (Check.vou_singleton (zi 240)) r4);

  (* 5. Endianness round-trip: write 0x1234 in 16 bits, read byte 0 and byte 1 in LE and BE *)
  let m_le = Check.om_create (zi 16) (Check.vou_singleton (zi 0x1234)) (zi 16) in
  let b0_le = Check.om_find_single true true (zi 0) (zi 8) m_le in
  let b1_le = Check.om_find_single true true (zi 8) (zi 8) m_le in
  assert (b0_le = Check.vou_singleton (zi 0x34));
  assert (b1_le = Check.vou_singleton (zi 0x12));
  let b0_be = Check.om_find_single false true (zi 0) (zi 8) m_le in
  let b1_be = Check.om_find_single false true (zi 8) (zi 8) m_le in
  assert (b0_be = Check.vou_singleton (zi 0x12));
  assert (b1_be = Check.vou_singleton (zi 0x34));

  (* 6. copy_slice + paste_slice round-trip *)
  (match Check.om_copy_slice (zi 0) (zi 7) m_le with
   | Check.Value sub ->
     (match Check.om_paste_slice (Check.VKnown (zi 0, zi 31)) true sub (zi 8)
              (Check.IRange (Some (zi 16), Some (zi 16), zi 0, zi 1)) dst32 with
      | Check.Value dst32' ->
        let r = Check.om_find_single true true (zi 16) (zi 8) dst32' in
        assert (r = Check.vou_singleton (zi 0x34))
      | Check.Bottom -> assert false)
   | Check.Bottom -> assert false);

  (* 7. Wave 1 V_Or_Uninitialized flag-only smoke tests *)
  let f_uninit = Check.vou_flags_make false false in
  let f_init = Check.vou_flags_make true false in
  let f_w = Check.vou_flags_widen f_uninit f_init in
  assert (not (Check.vou_flags_is_initialized f_w));
  assert (Check.vou_flags_is_noesc f_w);
  assert (Check.vou_flags_is_indeterminate f_w);
  let (f_esc_strong, use_v_strong) = Check.vou_flags_unspecify_escaping_locals true true f_init in
  assert (Check.vou_flags_is_initialized f_esc_strong && not (Check.vou_flags_is_noesc f_esc_strong) && use_v_strong);
  let (f_esc_weak, use_v_weak) = Check.vou_flags_unspecify_escaping_locals false true f_init in
  assert (Check.vou_flags_is_initialized f_esc_weak && not (Check.vou_flags_is_noesc f_esc_weak) && not use_v_weak);

  (* 8. Wave 1 Int_Intervals IExtSet exact precision on {0; 32; 96} + dynamic plevel *)
  let small_set = Check.IExtSet [zi 0; zi 32; zi 96] in
  let itv_over = Check.itv_from_ival_size_ext (zi 200) small_set (zi 8) in
  let itv_under = Check.itv_from_ival_size_under_ext (zi 200) small_set (zi 8) in
  assert (itv_over = itv_under);
  assert (itv_over = Check.IItvList [(zi 0, zi 7); (zi 32, zi 39); (zi 96, zi 103)]);

  (* 9. Wave 1 Parametric Option B: weak update straddling witness + dispatch plans *)
  let vou_ops : Check.v_or_uninit Check.v_ops = {
    vop_equal = (fun a b -> a = b);
    vop_is_isotropic = Check.vou_is_isotropic;
    vop_cardinal_zero_or_one = Check.vou_cardinal_zero_or_one;
    vop_is_included = Check.vou_is_included;
    vop_join = Check.vou_join;
    vop_topify = Check.vou_topify;
    vop_anisotropic_cast = Check.vou_anisotropic_cast;
    vop_extract_bits = (fun s e sz v -> Check.vou_extract_bits true s e sz v);
    vop_shift_bits = (fun off _sz v -> Check.vou_shift_bits off v);
    vop_merge_distinct_bits = Check.vou_merge_distinct_bits;
    vop_merge_neutral = Check.vou_merge_neutral_element;
  } in
  let (((no, wm), nr), nm), nv =
    Check.om_weak_update_node_step vou_ops false (zi 0) (zi 63) (zi 0) (zi 32)
      Check.vou_zero (zi 24) (zi 15) (zi 0) (zi 16) (Check.vou_singleton (zi (-1)))
  in
  assert (Z.equal no (zi 24) && Z.equal wm (zi 39) && Z.equal nr (zi 0) && Z.equal nm (zi 1));
  assert (nv.Check.vou_val = Check.VTop);
  assert (Check.om_update_under_approx (Check.VKnown (zi 0, zi 71)) (Check.TrPlanOverlap (zi 0, zi 71)) = true);
  assert (Check.om_paste_slice_plan (zi 200) (Check.VKnown (zi 0, zi 31)) true false (zi 8) Check.IExtBot = Check.PasteBottom);
  assert (Check.om_paste_slice_plan (zi 200) Check.VInvalid true false (zi 0) (Check.IExtSet [zi 0]) = Check.PasteBottom);

  ignore Core_check.itv_is_top;
  print_endline "OCaml OFFSETMAP_CORE 55-op and OFFSETMAP_DIFF 117-op signatures + smoke check passed."
"""

pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml offsetmap_core_rocq.mli offsetmap_core_rocq.ml offsetmap_diff_rocq.mli offsetmap_diff_rocq.ml sig_check.ml \
    -o sig_check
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
    "extracted/offsetmap_core_rocq.ml",
    "extracted/offsetmap_core_rocq.mli",
    "extracted/offsetmap_diff_rocq.ml",
    "extracted/offsetmap_diff_rocq.mli",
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
    # The roots of every Extraction command of rocq/*.v (tools/ledger counts them so): those of
    # ExtractDiff.v, which name every root of Extract.v (tests/ check the inclusion).
    "exported_operations_count": parity["diff_operations"],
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
        "refute_buggy_paste_slice_bottom": "refuted",
        "refute_buggy_paste_slice_invalid_zero": "refuted",
        "refute_buggy_update_under_overlap": "refuted",
        "refute_buggy_v_or_uninit_widen": "refuted",
        "refute_buggy_update_itv_isotropic": "refuted",
        "refute_buggy_straddling_weak_isotropic_shortcut": "refuted",
    },
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_memdata_memory",
        "upstream_reference": "coq-compcert 3.18 (compcert.common.Memdata, compcert.common.Memory, compcert.common.Values, compcert.lib.Integers)",
        "chunks_covered": [
            "Mbool",
            "Mint8signed",
            "Mint8unsigned",
            "Mint16signed",
            "Mint16unsigned",
            "Mint32",
            "Mint64",
        ],
        "endiannesses_covered": ["little_endian", "big_endian"],
        "bridge_theorem_count": theorems_by_file["OffsetmapCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["OffsetmapCompCertBridge.v"],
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
        "extracted/offsetmap_core_rocq.ml",
        "extracted/offsetmap_core_rocq.mli",
        "extracted/offsetmap_diff_rocq.ml",
        "extracted/offsetmap_diff_rocq.mli",
        "zarith_shim.ml",
    ],
}

pathlib.Path("rocq_report.json").write_text(
    json.dumps(report, indent=2) + chr(10),
    encoding="utf-8",
    newline=chr(10),
)
print(json.dumps(report, indent=2))
PY
