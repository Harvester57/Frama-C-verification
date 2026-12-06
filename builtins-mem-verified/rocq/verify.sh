#!/usr/bin/env bash
# Offline verification of builtins-mem-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva Cvalue memory, string and dynamic-allocation builtins
# (builtins_memory.ml, builtins_string.ml, builtins_malloc.ml), composed on
# IvalVerified, FvalVerified, OffsetmapVerified, CvalueVerified and
# ModelVerified.  Six gates; any failure exits non-zero.  The source tree is
# only written in extracted/ (gate 4) and rocq_report.json (gate 6).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

# The Zarith shim must be byte-identical to the fval-verified one.
if ! cmp -s zarith_shim.ml "$FVAL_ROCQ_DIR/zarith_shim.ml"; then
  echo "ERROR: zarith_shim.ml differs from $FVAL_ROCQ_DIR/zarith_shim.ml" >&2
  exit 1
fi

mkdir -p extracted

ROCQ_FILES=(
  BuiltinsMemTypes.v
  BuiltinsMemory.v
  BuiltinsString.v
  BuiltinsMalloc.v
  BuiltinsCompCertBridge.v
  BuiltinsMemApi.v
  NegativeWitnesses.v
  Extract.v
)

WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
HOLES_JSON="$(mktemp)"
ASSUMP_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
cleanup() {
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" "$SIG_OUT"
}
trap cleanup EXIT

echo "[1/6] Checking for forbidden proof holes and declarations (comment-stripped)..."
python3 - "$HOLES_JSON" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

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

out_path = pathlib.Path(sys.argv[1])
files = sys.argv[2:]

on_disk = sorted(p.name for p in pathlib.Path(".").glob("*.v"))
if sorted(files) != on_disk:
    sys.exit(f"ERROR: .v files on disk {on_disk} differ from the audited list {sorted(files)}")

pat = re.compile(
    r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Variable|Variables|"
    r"Hypothesis|Hypotheses|Context|Abort)\b"
)
hits = []
admitted = 0
for fname in files:
    raw = pathlib.Path(fname).read_bytes()
    if b"\r" in raw:
        hits.append(f"{fname}: CR line ending")
    if b"\t" in raw:
        hits.append(f"{fname}: TAB character")
    if any(c > 127 for c in raw):
        hits.append(f"{fname}: non-ASCII byte")
    text = strip_coq_comments(raw.decode("utf-8"))
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in pat.finditer(line):
            if m.group(1) == "Admitted":
                admitted += 1
            hits.append(f"{fname}:{lineno}: {line.strip()}")
if hits:
    print("ERROR: Found forbidden proof hole, declaration or encoding problem:")
    for h in hits:
        print("  " + h)
    sys.exit(1)
out_path.write_text(json.dumps({"admitted_count": admitted, "files": len(files)}) + chr(10),
                    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files (ASCII, LF, no tabs).")
PY

echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" "$WORK_DIR/model" "$WORK_DIR/builtins_mem"

copy_theory_no_extract() {
  local src="$1"
  local dst="$2"
  cp -f "$src/dune" "$dst/dune"
  for f in "$src"/*.v; do
    local base
    base="$(basename "$f")"
    if [ "$base" != "Extract.v" ]; then
      cp -f "$f" "$dst/$base"
    fi
  done
}

copy_theory_no_extract "$IVAL_ROCQ_DIR" "$WORK_DIR/ival"
copy_theory_no_extract "$FVAL_ROCQ_DIR" "$WORK_DIR/fval"
copy_theory_no_extract "$OFFSETMAP_ROCQ_DIR" "$WORK_DIR/offsetmap"
copy_theory_no_extract "$CVALUE_ROCQ_DIR" "$WORK_DIR/cvalue"
copy_theory_no_extract "$MODEL_ROCQ_DIR" "$WORK_DIR/model"
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/builtins_mem/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  dune build --build-dir "$BUILD_DIR"
) >"$BUILD_LOG" 2>&1 || {
  tail -n 60 "$BUILD_LOG"
  exit 1
}
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round(($END_NS - $START_NS) / 1e9, 3))")"
CACHE_FILES="$(find . .. "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR" \
  \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in the source trees:"
  echo "$CACHE_FILES"
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

echo "[3/6] Verifying Print Assumptions outputs (strict audit against every Theorem)..."
python3 - "$BUILD_LOG" "$ASSUMP_JSON" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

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

log_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
out_path = pathlib.Path(sys.argv[2])
rocq_files = sys.argv[3:]

extract_text = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract_text, re.M)
if not directives:
    sys.exit("ERROR: No Print Assumptions directives found in Extract.v")
dups = sorted({d for d in directives if directives.count(d) > 1})
if dups:
    sys.exit(f"ERROR: duplicate Print Assumptions directives: {dups}")

theorems = []
for fname in rocq_files:
    if fname == "Extract.v":
        continue
    text = strip_coq_comments(pathlib.Path(fname).read_text(encoding="utf-8"))
    mod = fname[:-2]
    theorems += [f"{mod}.{t}" for t in re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", text, re.M)]
missing = sorted(set(theorems) - set(directives))
extra = sorted(set(directives) - set(theorems))
if missing or extra:
    print("ERROR: Print Assumptions directives do not match the Theorem set:")
    for t in missing:
        print(f"  missing directive: {t}")
    for t in extra:
        print(f"  directive without Theorem: {t}")
    sys.exit(1)

ALLOWED_REALS_AXIOMS = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}

# Theorems whose statements go through Memdata.decode_val float branches may
# depend on the 4 standard Stdlib.Reals axioms.  Every entry must be justified
# in TCB_AUDIT.md.  Empty by default: all theorems must be closed.
ALLOWED_REALS_THMS = set()
unknown_allow = sorted(ALLOWED_REALS_THMS - set(directives))
if unknown_allow:
    sys.exit(f"ERROR: allowlisted theorems without directive: {unknown_allow}")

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

if len(blocks) != len(directives):
    sys.exit(f"ERROR: Expected {len(directives)} Print Assumptions blocks, parsed {len(blocks)}")

closed_count = 0
reals_only_count = 0
non_closed = []
unexpected = []
for thm, (kind, axioms) in zip(directives, blocks):
    if kind == "closed":
        closed_count += 1
        continue
    if thm not in ALLOWED_REALS_THMS:
        non_closed.append((thm, axioms))
    bad = [a for a in axioms if a not in ALLOWED_REALS_AXIOMS]
    if bad:
        unexpected.append({"theorem": thm, "axioms": bad})
    else:
        reals_only_count += 1

if non_closed:
    print("ERROR: Theorems unexpectedly depend on axioms:")
    for thm, axs in non_closed:
        print(f"  {thm}: {axs}")
    sys.exit(1)
if unexpected:
    print("ERROR: Unexpected axioms detected outside the Stdlib.Reals allowlist:")
    for item in unexpected:
        print(f"  {item}")
    sys.exit(1)

summary = {
    "assumptions_checked": len(directives),
    "closed_under_global_context_count": closed_count,
    "stdlib_reals_only_count": reals_only_count,
    "allowed_stdlib_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every builtins-mem file): "
    f"{closed_count} Closed under the global context, "
    f"{reals_only_count} Stdlib.Reals-only, 0 unexpected axioms."
)
PY

echo "[4/6] Copying extracted OCaml files and checking zero Obj.magic / assert false / == / mutable refs..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name builtins_mem_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce builtins_mem_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import pathlib, re, sys

for src_s, dst_s in [
    (sys.argv[1], "extracted/builtins_mem_core_rocq.ml"),
    (sys.argv[2], "extracted/builtins_mem_core_rocq.mli"),
]:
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
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs in extracted/builtins_mem_core_rocq.{ml,mli} (LF).")
PY

echo "[5/6] Compiling Zarith shim + extracted OCaml + BUILTINS_MEM_CORE signature & witness smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f extracted/builtins_mem_core_rocq.ml "$TMP_COMPILE/builtins_mem_core_rocq.ml"
cp -f extracted/builtins_mem_core_rocq.mli "$TMP_COMPILE/builtins_mem_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" extracted/builtins_mem_core_rocq.mli <<'PY'
import pathlib, re, sys

SIGNATURE = r"""module type BUILTINS_MEM_CORE = sig
  (* Memory builtins *)
  val api_reduce_to_valid_loc : M.model_env -> M.addr_bits -> M.ival_in -> M.access_kind -> M.addr_bits
  val api_char_location : M.addr_bits -> Zarith_shim.z -> Zarith_shim.z -> M.location
  val api_compute_memcpy : M.model_env -> bool -> Zarith_shim.z -> M.addr_bits -> M.addr_bits -> M.ival_in -> M.model -> (M.model * M.zone) * M.zone
  val api_builtin_memcpy : M.model_env -> bool -> Zarith_shim.z -> M.model -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.mem_builtin_res
  val api_builtin_memmove : M.model_env -> bool -> Zarith_shim.z -> M.model -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.mem_builtin_res
  val api_memset_byte_val : M.addr_bytes -> M.v_or_uninit
  val api_compute_memset : M.model_env -> bool -> Zarith_shim.z -> M.addr_bits -> M.v_or_uninit -> M.ival_in -> M.model -> (M.model * M.zone) * M.zone
  val api_builtin_memset : M.model_env -> bool -> Zarith_shim.z -> M.model -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.mem_builtin_res
  val api_builtin_is_base_aligned : (M.base_id0 -> Zarith_shim.z) -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes
  val api_builtin_offset : M.addr_bytes -> M.addr_bytes
  val api_builtin_interval_split : M.addr_bytes -> M.addr_bytes -> Zarith_shim.z -> M.addr_bytes list option
  val api_builtin_ungarble : M.addr_bytes -> M.addr_bytes
  (* String builtins *)
  val api_read_exact_char : M.ival_in -> M.ival_in -> M.ival_in * M.ival_in
  val api_check_limit : M.str_search_kind -> M.ival_in -> M.ival_in -> M.str_search_res -> M.str_search_res
  val api_return_length : M.str_search_kind -> bool -> (M.base_id0 * M.str_search_res) list -> M.addr_bytes
  val api_return_pointer : bool -> (M.base_id0 * M.str_search_res) list -> M.addr_bytes
  val api_return_top : bool -> M.addr_bytes -> M.addr_bytes
  val api_reduce_by_validity : M.model_env -> Zarith_shim.z -> M.addr_bytes -> M.addr_bits * bool
  val api_do_search : M.model_env -> bool -> M.ival_in -> bool -> Zarith_shim.z -> bool -> bool -> M.model -> M.addr_bytes -> M.addr_bytes option -> M.addr_bytes option -> M.str_builtin_res
  val api_builtin_strlen : M.model_env -> bool -> bool -> M.model -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_strnlen : M.model_env -> bool -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_memchr : M.model_env -> bool -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_memchr_off : M.model_env -> bool -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_rawmemchr : M.model_env -> bool -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_strchr : M.model_env -> bool -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_wcslen : M.model_env -> bool -> Zarith_shim.z -> bool -> M.model -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_wcschr : M.model_env -> bool -> Zarith_shim.z -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_wmemchr : M.model_env -> bool -> Zarith_shim.z -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  val api_builtin_wmemchr_off : M.model_env -> bool -> Zarith_shim.z -> bool -> M.model -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.str_builtin_res
  (* Dynamic allocation builtins *)
  val api_heap_model_env : M.heap_env -> M.model_env
  val api_extract_size : Zarith_shim.z -> M.addr_bytes -> Zarith_shim.z * Zarith_shim.z
  val api_zero_to_max_bytes : Zarith_shim.z -> M.ival_in
  val api_alloc_size_ok : Zarith_shim.z -> M.addr_bytes -> M.freeable_truth
  val api_make_escaping_model : M.model -> M.model
  val api_freeable : M.heap_env -> M.addr_bytes -> M.freeable_truth
  val api_resolve_bases_to_free : M.heap_env -> M.addr_bytes -> M.resolved_free
  val api_free_bases : bool -> M.base_id0 list -> M.alloc_state -> M.alloc_state
  val api_builtin_malloc : M.alloc_mode -> Zarith_shim.z -> M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_builtin_vla_alloc : M.alloc_mode -> Zarith_shim.z -> M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_builtin_alloca : M.alloc_mode -> Zarith_shim.z -> M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_builtin_calloc : M.alloc_mode -> Zarith_shim.z -> M.addr_bytes -> M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_builtin_free : M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_builtin_vla_free : M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_builtin_free_automatic_bases : Zarith_shim.z -> M.alloc_state -> M.alloc_state
  val api_builtin_realloc : bool -> M.alloc_mode -> Zarith_shim.z -> M.addr_bytes -> M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_builtin_reallocarray : bool -> M.alloc_mode -> Zarith_shim.z -> M.addr_bytes -> M.addr_bytes -> M.addr_bytes -> M.alloc_state -> M.alloc_builtin_res
  val api_check_if_base_is_leaked : M.base_id0 -> M.model -> bool
  val api_builtin_check_leak : M.alloc_state -> M.base_id0 list * M.alloc_state
  (* Operation count (single source of truth) *)
  val api_exported_ops : Zarith_shim.z
end
"""

SMOKE = r"""
module Check : BUILTINS_MEM_CORE = M

let zi = Z.of_int
let single z = M.IRange (Some z, Some z, Z.zero, Z.one)
let range lo hi = M.IRange (Some lo, Some hi, Z.zero, Z.one)
let ab_int iv = M.ABMap [(Z.zero, iv)]
let ab_ptr b o = M.ABMap [(b, single o)]

let null_info = { M.bi_kind = M.BKNull; bi_validity = M.VInvalid; bi_read_only = false }
let inv_alloc = { M.bi_kind = M.BKAllocated; bi_validity = M.VInvalid; bi_read_only = false }
let env_2b b =
  if Z.equal b Z.zero then null_info
  else if Z.equal b Z.one then { M.bi_kind = M.BKGlobal; bi_validity = M.VKnown (Z.zero, zi 15); bi_read_only = false }
  else inv_alloc
let heap_base b = if Z.equal b Z.zero then null_info else inv_alloc

let () =
  (* 1. BMEM-01 (#49): memset(b[2], 0, [2..4]) must remain reachable. *)
  let uninit = { M.vou_flags = { M.v_init = false; v_esc = false }; vou_val = M.VBot } in
  let st2 = M.MMap [(Z.one, [{ M.sl_lo = Z.zero; sl_hi = zi 15; sl_rem = Z.zero; sl_modu = Z.one; sl_val = uninit }])] in
  let r1 = Check.api_builtin_memset env_2b true (zi 1024) st2 (ab_ptr Z.one Z.zero) (ab_int (single Z.zero)) (ab_int (range (zi 2) (zi 4))) in
  assert (r1.M.mbr_state <> M.MBottom);
  assert (r1.M.mbr_ret <> None);

  (* 2. BMEM-02 (#50): is_base_aligned with alignment=0 or [0..4] must not crash. *)
  let r2a = Check.api_builtin_is_base_aligned (fun _ -> zi 4) (ab_ptr Z.one Z.zero) (ab_int (single Z.zero)) in
  let r2b = Check.api_builtin_is_base_aligned (fun _ -> zi 4) (ab_ptr Z.one Z.zero) (ab_int (range Z.zero (zi 4))) in
  assert (r2a = ab_int (range Z.zero Z.one));
  assert (r2b = ab_int (range Z.zero Z.one));

  (* 3. BMEM-03 (#51): read_exact_char on periodic {64, 96} from [64..88] keeps 96 and length 24. *)
  let off3, len3 = Check.api_read_exact_char (M.IRange (Some (zi 64), Some (zi 96), Z.zero, zi 32))
                                             (M.IRange (Some (zi 64), Some (zi 88), Z.zero, zi 8)) in
  (match off3 with
   | M.IRange (Some lo, Some hi, _, _) -> assert (Z.leq lo (zi 96) && Z.leq (zi 96) hi)
   | _ -> assert (1 = 0));
  (match len3 with
   | M.IRange (Some lo, Some hi, _, _) -> assert (Z.leq lo (zi 24) && Z.leq (zi 24) hi)
   | _ -> assert (1 = 0));

  (* 4. BMEM-04 (#52): return_pointer preserves absolute address 256 alongside NULL 0. *)
  let sr4 = { M.sr_null = true; sr_offset = single (zi 2048); sr_length = single Z.zero; sr_alarm = false } in
  let p4 = Check.api_return_pointer false [(Z.zero, sr4)] in
  (match p4 with
   | M.ABMap [(b, M.IRange (Some lo, Some hi, _, _))] ->
       assert (Z.equal b Z.zero && Z.leq lo Z.zero && Z.leq (zi 256) hi)
   | _ -> assert (1 = 0));

  (* 5. BMEM-05 (#53): return_top on ABTop BSTop is total (no Error_Top crash). *)
  let t5 = Check.api_return_top false (M.ABTop (M.BSTop, Z.zero)) in
  assert (t5 = M.ABTop (M.BSTop, Z.zero));

  (* 6. BMEM-06 (#54): vla_free on weak VLA base keeps the base in the model. *)
  let wvla = { M.am_region = M.AR_VLA; am_weak = true; am_min_alloc = zi (-1); am_max_alloc = zi 255; am_stack_id = Z.zero } in
  let he6 = { M.he_base = heap_base; he_dyn = [(Z.one, wvla)]; he_next_base = zi 2;
              he_weakest_malloc = None; he_weakest_vla = Some Z.one; he_weakest_alloca = None;
              he_max_byte_size = zi 65535; he_mlevel = Z.zero; he_alloc_returns_null = false; he_alignof = fun _ -> Z.one } in
  let st6 = { M.as_heap = he6; as_model = M.MMap [(Z.one, [{ M.sl_lo = Z.zero; sl_hi = zi 255; sl_rem = Z.zero; sl_modu = Z.one; sl_val = uninit }])] } in
  let r6 = Check.api_builtin_vla_free (ab_ptr Z.one Z.zero) st6 in
  (match r6.M.abr_outcomes with
   | [o] -> (match o.M.ao_state.M.as_model with M.MMap ((b, _) :: _) -> assert (Z.equal b Z.one) | _ -> assert (1 = 0))
   | _ -> assert (1 = 0));

  (* 7. BMEM-07 (#55): realloc in AM_Imprecise mode preserves old byte 42 in new base. *)
  let s1b = { M.am_region = M.AR_Malloc; am_weak = false; am_min_alloc = zi 7; am_max_alloc = zi 7; am_stack_id = Z.zero } in
  let he7 = { M.he_base = heap_base; he_dyn = [(Z.one, s1b)]; he_next_base = zi 2;
              he_weakest_malloc = None; he_weakest_vla = None; he_weakest_alloca = None;
              he_max_byte_size = zi 16; he_mlevel = Z.zero; he_alloc_returns_null = false; he_alignof = fun _ -> Z.one } in
  let v42 = { M.vou_flags = { M.v_init = true; v_esc = false }; vou_val = M.VInt (Some (zi 42), Some (zi 42), Z.zero, Z.one) } in
  let om42 = [{ M.sl_lo = Z.zero; sl_hi = zi 7; sl_rem = Z.zero; sl_modu = zi 8; sl_val = v42 }] in
  let st7 = { M.as_heap = he7; as_model = M.MMap [(Z.one, om42)] } in
  let r7 = Check.api_builtin_realloc true M.AM_Imprecise Z.zero (ab_ptr Z.one Z.zero) (ab_int (single (zi 2))) st7 in
  (match r7.M.abr_outcomes with
   | [o] ->
       (match o.M.ao_state.M.as_model with
        | M.MMap [(b, s :: _)] -> assert (Z.equal b (zi 2) && s.M.sl_val.M.vou_val <> M.VBot)
        | _ -> assert (1 = 0))
   | _ -> assert (1 = 0));

  (* 8. BMEM-08 (#56): calloc/reallocarray reject SIZE_MAX + 1 = 2^64. *)
  let size_max_64 = Z.pred (Z.shift_left Z.one 64) in
  let half_p1 = Z.shift_left Z.one 63 in
  let he8 = { M.he_base = heap_base; he_dyn = []; he_next_base = Z.one;
              he_weakest_malloc = None; he_weakest_vla = None; he_weakest_alloca = None;
              he_max_byte_size = size_max_64; he_mlevel = Z.zero; he_alloc_returns_null = false; he_alignof = fun _ -> Z.one } in
  let st8 = { M.as_heap = he8; as_model = M.MMap [] } in
  assert (Check.api_alloc_size_ok size_max_64 (ab_int (single (Z.succ size_max_64))) = M.FT_False);
  let r8c = Check.api_builtin_calloc M.AM_Fresh Z.zero (ab_int (single half_p1)) (ab_int (single (zi 2))) st8 in
  assert r8c.M.abr_alarm;
  (match r8c.M.abr_outcomes with
   | [{ M.ao_ret = Some r; ao_state = s }] ->
       assert (r = ab_int (single Z.zero) && s.M.as_model = M.MMap [] && s.M.as_heap.M.he_dyn = [])
   | _ -> assert (1 = 0));
  let r8r = Check.api_builtin_reallocarray true M.AM_Fresh Z.zero (ab_int (single Z.zero)) (ab_int (single half_p1)) (ab_int (single (zi 2))) st8 in
  assert r8r.M.abr_alarm;
  (match r8r.M.abr_outcomes with
   | [{ M.ao_ret = Some r; ao_state = s }] ->
       assert (r = ab_int (single Z.zero) && s.M.as_model = M.MMap [] && s.M.as_heap.M.he_dyn = [])
   | _ -> assert (1 = 0));

  let n = Z.to_int Check.api_exported_ops in
  assert (n = __API_VALS__ - 1);
  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  print_endline "OCaml BUILTINS_MEM_CORE signature + all 8 witness smoke checks passed."
"""

sig_names = re.findall(r"^\s*val\s+(api_\w+)\s*:", SIGNATURE, re.M)
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in BUILTINS_MEM_CORE")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: BUILTINS_MEM_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
code = "module M = Builtins_mem_core_rocq" + chr(10) + chr(10) + SIGNATURE + SMOKE.replace("__API_VALS__", str(len(sig_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  BUILTINS_MEM_CORE declares {len(sig_names)} api_* values (= extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml builtins_mem_core_rocq.mli builtins_mem_core_rocq.ml sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

echo "[6/6] Writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$SIG_OUT" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, subprocess, sys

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

build_seconds = float(sys.argv[1])
holes = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
assump = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
sig_out = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
rocq_files = sys.argv[5:]

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m:
    sys.exit("ERROR: sig_check did not report api_exported_ops")
exported_ops = int(m.group(1))

loc_by_file = {}
theorems_by_file = {}
lemmas_by_file = {}
stripped = {}
for fname in rocq_files:
    raw = pathlib.Path(fname).read_text(encoding="utf-8")
    loc_by_file[fname] = len(raw.splitlines())
    text = strip_coq_comments(raw)
    stripped[fname] = text
    theorems_by_file[fname] = len(re.findall(r"^\s*Theorem\s+", text, re.M))
    lemmas_by_file[fname] = len(re.findall(r"^\s*Lemma\s+", text, re.M))

ocaml_files = ["zarith_shim.ml", "extracted/builtins_mem_core_rocq.ml", "extracted/builtins_mem_core_rocq.mli"]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())

# Defect ids: the WITNESS lines of NegativeWitnesses.v (inside its header
# comment).  Each refute_buggy_<stem>[_variant] / fixed_<stem>[_variant]_satisfies_spec
# Theorem belongs to the id bug_<stem> with the longest matching stem.
nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witness_ids = re.findall(r"^\s*WITNESS\s+(bug_[A-Za-z0-9_]+)\s+issue=#(\d+)\s*$", nw_raw, re.M)
ids = [w[0] for w in witness_ids]
if not ids or len(set(ids)) != len(ids):
    sys.exit(f"ERROR: missing or duplicate WITNESS ids in NegativeWitnesses.v: {ids}")
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", stripped["NegativeWitnesses.v"], re.M)

def owner(name, prefix, suffix):
    best = None
    for bid in ids:
        stem = prefix + bid[len("bug_"):]
        if name == stem + suffix or (name.startswith(stem + "_") and name.endswith(suffix)):
            if best is None or len(bid) > len(best):
                best = bid
    return best

details = {bid: {"github_issue": int(issue), "refutations": [], "fixed_theorems": []}
           for bid, issue in witness_ids}
for t in nw_thms:
    if t.startswith("refute_buggy_"):
        bid = owner(t, "refute_buggy_", "")
        if bid is None:
            sys.exit(f"ERROR: refutation {t} matches no WITNESS id")
        details[bid]["refutations"].append(t)
    elif t.startswith("fixed_") and t.endswith("_satisfies_spec"):
        bid = owner(t, "fixed_", "_satisfies_spec")
        if bid is None:
            sys.exit(f"ERROR: fixed theorem {t} matches no WITNESS id")
        details[bid]["fixed_theorems"].append(t)
for bid, d in details.items():
    if not d["refutations"] or not d["fixed_theorems"]:
        sys.exit(f"ERROR: {bid} needs at least one refute_buggy_* and one fixed_*_satisfies_spec Theorem")

bridge = stripped["BuiltinsCompCertBridge.v"]
statements = re.findall(r"^\s*Theorem\s+[A-Za-z0-9_']+\s*:(.*?)^\s*Proof\.", bridge, re.M | re.S)
ops = sorted({op for st in statements for op in re.findall(r"\bMem\.([a-z_]+)\b", st)
              if not op.startswith("mem_")})
endian_generic = any(re.search(r"\bforall\s+\(?\s*le\b", st) for st in statements)
endiannesses = ["big_endian", "little_endian"] if endian_generic else ["compcert_archi"]

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_axioms_core": True,
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "zarith_shim_identical_to_fval": True,
    "exported_operations_count": exported_ops,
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
    "negative_witnesses": {bid: "refuted" for bid in ids},
    "negative_witness_details": details,
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_memory_multiblock",
        "upstream_reference": "coq-compcert 3.18 (compcert.common.Memory Mem.mem, compcert.common.Memdata, compcert.common.Values, compcert.lib.Integers)",
        "operations_covered": ["Mem." + o for o in ops],
        "endiannesses_covered": endiannesses,
        "bridge_theorem_count": theorems_by_file["BuiltinsCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["BuiltinsCompCertBridge.v"],
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "sibling_theories": siblings,
        "external_libraries": externals,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "extracted_files": [
        "extracted/builtins_mem_core_rocq.ml",
        "extracted/builtins_mem_core_rocq.mli",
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
