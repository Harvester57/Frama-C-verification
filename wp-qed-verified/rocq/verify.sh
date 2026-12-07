#!/usr/bin/env bash
# Offline verification of wp-qed-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Qed core simplifier and WP C-model domains (Cint, Cmath, Bitwise,
# Masks, Cfloat, MemBytes, MemAddr, MemTyped, MemMemory, MemLoader, Cstring,
# RefUsage, MemVar, Typed+cast) proved against Flocq 4.2.2 and upstream
# CompCert 3.18 (Integers, Floats, Values, Memory, Clight, Cop, Ctypes).
# Six gates; any failure exits non-zero and leaves rocq_report.json with
# "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
DIFF_REPORT="${WP_QED_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  QedCore.v
  WpArith.v
  WpBitwise.v
  WpFloat.v
  WpMemory.v
  WpQedApi.v
  WpQedCompCertBridge.v
  NegativeWitnesses.v
  Extract.v
)

GATE_NAMES=(
  source_hygiene
  clean_build
  assumption_audit
  extraction_hygiene
  ocaml_compile_and_smoke
  negative_witnesses_and_report
)

rm -f rocq_report.json

WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
HOLES_JSON="$(mktemp)"
ASSUMP_JSON="$(mktemp)"
EXTRACT_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
CURRENT_GATE=0
finish() {
  rc=$?
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" \
    "$EXTRACT_JSON" "$SIG_OUT"
  if [ "$rc" -ne 0 ]; then
    name="setup"
    if [ "$CURRENT_GATE" -ge 1 ]; then
      name="${GATE_NAMES[$((CURRENT_GATE - 1))]}"
    fi
    {
      echo '{'
      echo '  "track": "B",'
      echo '  "tool": "rocq",'
      echo '  "status": "failed",'
      echo "  \"failed_gate\": ${CURRENT_GATE},"
      echo "  \"failed_gate_name\": \"${name}\""
      echo '}'
    } > "$SCRIPT_DIR/rocq_report.json"
    echo "VERIFY FAILED at gate ${CURRENT_GATE}/6 (${name})." >&2
  fi
  exit "$rc"
}
trap finish EXIT

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes and declarations (comment-stripped), encoding, solver caches, shims..."
python3 - "$HOLES_JSON" "$FVAL_ROCQ_DIR" "${ROCQ_FILES[@]}" <<'PY'
import hashlib, json, pathlib, re, sys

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
fval_dir = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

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
    if bytes([13]) in raw:
        hits.append(f"{fname}: CR line ending")
    if bytes([9]) in raw:
        hits.append(f"{fname}: TAB character")
    if any(c > 127 for c in raw):
        hits.append(f"{fname}: non-ASCII byte")
    lines = raw.decode("utf-8", errors="replace").splitlines()
    if len(lines) > 1500:
        hits.append(f"{fname}: exceeds 1,500 lines ({len(lines)})")
    text = strip_coq_comments("\n".join(lines))
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in pat.finditer(line):
            if m.group(1) == "Admitted":
                admitted += 1
            hits.append(f"{fname}:{lineno}: {line.strip()}")

caches = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache"))
)
for c in caches:
    hits.append(f"{c}: solver cache file in the source tree")

outputs = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o"))
    or p.name == "_build"
)
for o in outputs:
    hits.append(f"{o}: build output in the source tree")

SHIMS = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")
shim_sha = {}
shim_ref_checked = fval_dir.is_dir()
for name in SHIMS:
    mine = pathlib.Path(name)
    if not mine.is_file():
        hits.append(f"{name} is missing")
        continue
    raw = mine.read_bytes()
    if bytes([13]) in raw:
        hits.append(f"{name}: CR line ending")
    if any(c > 127 for c in raw):
        hits.append(f"{name}: non-ASCII byte")
    if name.endswith(".ml"):
        txt = raw.decode("utf-8", errors="replace")
        if "Obj.magic" in txt:
            hits.append(f"{name}: contains Obj.magic")
        if "==" in txt:
            hits.append(f"{name}: contains physical equality (==)")
        if re.search(r"\bref\b|:=|\bmutable\b", txt):
            hits.append(f"{name}: contains mutable state")
    if shim_ref_checked:
        ref = fval_dir / name
        if not ref.is_file():
            hits.append(f"reference shim {ref} is missing")
        elif raw != ref.read_bytes():
            hits.append(f"{name} is not byte-identical to {ref}")
    shim_sha[name] = hashlib.sha256(raw).hexdigest()

for script in ("verify.sh",):
    raw = pathlib.Path(script).read_bytes()
    if bytes([13]) in raw or any(c > 127 for c in raw):
        hits.append(f"{script}: CR line ending or non-ASCII byte")

if hits:
    print("ERROR: Found forbidden proof hole, declaration, encoding problem, cache or stray file:")
    for h in hits:
        print("  " + h)
    sys.exit(1)

out_path.write_text(
    json.dumps({
        "admitted_count": admitted,
        "files": len(files),
        "shim_sha256": shim_sha,
        "shim_identical_to_fval": shim_ref_checked,
    }) + chr(10),
    encoding="utf-8", newline=chr(10))
ref_note = "shims byte-identical to fval-verified" if shim_ref_checked else "shims audited locally"
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      f"(<=1500 LoC each, ASCII, LF, no tabs, no solver cache, no build output); {ref_note}.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 build via dune..."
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
CACHE_FILES="$(find . \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in the source tree:"
  echo "$CACHE_FILES"
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

CURRENT_GATE=3
echo "[3/6] Verifying Print Assumptions outputs (strict three-class audit against every Theorem)..."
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

log_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace").splitlines()
out_path = pathlib.Path(sys.argv[2])
rocq_files = sys.argv[3:]

extract_text = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract_text, re.M)
if not directives:
    sys.exit("ERROR: No Print Assumptions directives found in Extract.v")
if len(directives) != len(re.findall(r"\bPrint\s+Assumptions\b", extract_text)):
    sys.exit("ERROR: a Print Assumptions command of Extract.v is not in the audited one-per-line form")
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
if re.search(r"^\s*Theorem\s", extract_text, re.M):
    sys.exit("ERROR: Extract.v must not state theorems")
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
UPSTREAM_COMPCERT_PARAMETERS = {
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
}
FILE_MAX_CLASS = {
    "QedCore": "closed",
    "WpArith": "closed",
    "WpBitwise": "closed",
    "WpFloat": "reals",
    "WpMemory": "closed",
    "WpQedApi": "reals",
    "NegativeWitnesses": "reals",
    "WpQedCompCertBridge": "reals_compcert",
}
RANK = {"closed": 0, "reals": 1, "reals_compcert": 2}
for fname in rocq_files:
    if fname != "Extract.v" and fname[:-2] not in FILE_MAX_CLASS:
        sys.exit(f"ERROR: no assumption class declared for {fname}")

name_pat = re.compile(r"^([A-Za-z_][A-Za-z0-9_.']*)(\s*:.*)?$")
enders = ("File ", "Warning:", "Error:", "[", "(cd ", "Entering ", "Leaving ")
blocks = []
i = 0
n = len(log_lines)
while i < n:
    line = log_lines[i]
    if line == "Closed under the global context":
        blocks.append([])
        i += 1
    elif line == "Axioms:":
        axioms = []
        i += 1
        while i < n:
            cur = log_lines[i]
            if cur in ("Closed under the global context", "Axioms:"):
                break
            if cur == "" or cur[0].isspace():
                i += 1
                continue
            if cur.startswith(enders):
                break
            m = name_pat.match(cur)
            if not m:
                sys.exit(f"ERROR: unparsable line inside a Print Assumptions block (log line {i + 1}): {cur!r}")
            axioms.append(m.group(1))
            i += 1
        if not axioms:
            sys.exit(f"ERROR: empty Axioms block before log line {i + 1}")
        blocks.append(axioms)
    else:
        i += 1

if len(blocks) != len(directives):
    sys.exit(f"ERROR: Expected {len(directives)} Print Assumptions blocks, parsed {len(blocks)}")

classes = {"closed": [], "reals": [], "reals_compcert": []}
unexpected = []
violations = []
for thm, axioms in zip(directives, blocks):
    axs = set(axioms)
    bad = sorted(axs - ALLOWED_REALS_AXIOMS - UPSTREAM_COMPCERT_PARAMETERS)
    if bad:
        unexpected.append({"theorem": thm, "axioms": bad})
        continue
    if not axs:
        cls = "closed"
    elif axs & UPSTREAM_COMPCERT_PARAMETERS:
        cls = "reals_compcert"
    else:
        cls = "reals"
    classes[cls].append(thm)
    mod = thm.split(".", 1)[0]
    if RANK[cls] > RANK[FILE_MAX_CLASS[mod]]:
        violations.append((thm, cls, FILE_MAX_CLASS[mod], sorted(axs)))

if unexpected:
    print("ERROR: Unexpected axioms detected (outside the Stdlib.Reals allowlist and the CompCert parameters):")
    for item in unexpected:
        print(f"  {item}")
    sys.exit(1)
if violations:
    print("ERROR: Theorems depend on assumptions above the class allowed for their file:")
    for thm, cls, allowed, axs in violations:
        print(f"  {thm}: class {cls}, file allows at most {allowed}: {axs}")
    sys.exit(1)

by_file = {}
for cls, names in classes.items():
    for thm in names:
        mod = thm.split(".", 1)[0]
        by_file.setdefault(mod + ".v", {"closed": 0, "reals": 0, "reals_compcert": 0})[cls] += 1

core_not_closed = [t for t in classes["reals_compcert"]
                   if not t.startswith("WpQedCompCertBridge.")]

summary = {
    "assumptions_checked": len(directives),
    "closed_under_global_context_count": len(classes["closed"]),
    "stdlib_reals_only_count": len(classes["reals"]),
    "stdlib_reals_and_compcert_count": len(classes["reals_compcert"]),
    "allowed_stdlib_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "upstream_compcert_parameters": sorted(UPSTREAM_COMPCERT_PARAMETERS),
    "file_max_class": {k + ".v": v for k, v in FILE_MAX_CLASS.items()},
    "classes": classes,
    "class_counts_by_file": by_file,
    "zero_compcert_parameters_core": not core_not_closed,
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every WpQed_core file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking fresh extraction: zero Obj.magic / assert false / == / mutable refs / Rdefinitions / Classical, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name wp_qed_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce wp_qed_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/wp_qed_core_rocq.ml"),
    (sys.argv[3], "extracted/wp_qed_core_rocq.mli"),
]:
    fresh = pathlib.Path(src_s).read_bytes()
    dst = pathlib.Path(dst_s)
    if not dst.is_file():
        sys.exit(f"ERROR: committed file {dst_s} is missing")
    committed = dst.read_bytes()
    if bytes([13]) in fresh or bytes([13]) in committed:
        sys.exit(f"ERROR: CR byte in {dst_s} (fresh or committed)")
    if fresh != committed:
        sys.exit(f"ERROR: the fresh extraction differs from the committed {dst_s} "
                 f"({len(fresh)} bytes against {len(committed)})")
    if any(c > 127 for c in fresh):
        sys.exit(f"ERROR: non-ASCII byte in {dst_s}")
    text = fresh.decode("utf-8")
    if "Obj.magic" in text:
        sys.exit(f"ERROR: Found Obj.magic in {dst_s}")
    if "Rdefinitions" in text:
        sys.exit(f"ERROR: Found Rdefinitions in {dst_s}")
    if "Classical" in text:
        sys.exit(f"ERROR: Found Classical in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()

extras = sorted(p.name for p in pathlib.Path("extracted").iterdir()
                if p.name not in ("wp_qed_core_rocq.ml", "wp_qed_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 Rdefinitions, 0 Classical; "
      "fresh extraction byte-identical to extracted/wp_qed_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith + Float shims + extracted OCaml + 148-op WP_QED_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/wp_qed_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/wp_qed_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/wp_qed_core_rocq.mli" WpQedApi.v <<'PY'
import pathlib, re, sys

WP_QED_CORE = """
api_qed_not api_qed_and api_qed_or api_qed_imply api_qed_if
api_qed_consequence api_qed_consequence_upstream
api_qed_add api_qed_sub api_qed_mul api_qed_times api_qed_div api_qed_mod
api_qed_gcd_cong_eq api_qed_gcd_cong_lt api_qed_ratio_max_le api_qed_ratio_min_le
api_qed_aget api_qed_aset api_qed_eq_acst_aset api_qed_eq_acst_aset_upstream
api_qed_subst_arr api_qed_subst_arr_upstream
api_cint_min api_cint_max api_is_cint api_to_cint
api_simplify_range_comp api_simplify_f_to_bounds
api_simplify_leq_lo api_simplify_leq_hi api_simplify_is_cint_bounds
api_cint_downcast api_cint_downcast_upstream api_cint_overflow
api_cint_cdiv api_cint_cmod api_cmath_iabs
api_cmath_pow_simp api_cmath_pow_simp_upstream
api_z_lnot api_z_land api_z_lor api_z_lxor api_to_uint api_is_uint
api_smp_cmp_with_lsl api_smp_cmp_with_lsl_upstream
api_smp_bitk_lsr api_smp_bitk_lsr_upstream
api_smp_bitk_lsl api_smp_bitk_lsl_upstream
api_smp_bitk_power2 api_smp_bitk_power2_upstream
api_smp_eq_with_lsl_cst api_smp_eq_with_lsl_cst_upstream
api_smp_shift_lsl api_smp_shift_lsr api_smp_shift_lsl_upstream
api_smp_eq_with_land_mask api_smp_leq_with_land
api_smp_leq_with_lsr_lo api_smp_leq_with_lsr_hi api_smp_eq_with_lsr
api_to_uint_land api_to_uint_lor api_to_uint_lnot api_is_uint_lor
api_tac_bitrange_land_leq api_tac_bitrange_land_leq_upstream
api_mask_lnot api_mask_land api_mask_lor api_mask_lxor api_mask_to_uint api_mask_bittest
api_f32_is_finite api_f32_is_nan api_f32_is_inf api_f32_is_neg_zero api_f32_feq
api_f32_neg api_f32_add api_f32_sub api_f32_mul api_f32_div api_f32_fold_upstream
api_f32_round_of_real api_f32_round_of_real_upstream
api_f32_of_Z_rne api_f32_of_Z_rtz api_f32_of_Z_rtn api_f32_of_Z_rtp
api_f32_mlw_overflow_upstream api_f32_mlw_rtz_upstream
api_f32_sign api_f32_sign_upstream api_f32_to_bool api_f32_to_bool_upstream
api_f32_to_f64 api_f64_to_f32 api_z_to_f32_single api_z_to_f32_double_upstream
api_membytes_f32_of_int api_membytes_int_of_f32 api_membytes_codec_upstream
api_addr_shift api_r_eq_shift api_valid_rd api_valid_rw
api_valid_obj api_valid_obj_upstream api_r_invalid api_r_separated api_r_included
api_memaddr_range api_memaddr_range_upstream
api_range_included api_memvar_included_delta_upstream
api_addr_of_int_trunc api_int_of_addr_trunc api_int_of_addr_upstream
api_chunk_rank api_chunk_rank_upstream
api_memloader_2d_get api_memloader_2d_get_rev_upstream api_memloader_oob_get_upstream
api_layout_fits api_layout_fits_upstream
api_layout_fits_typed api_layout_fits_typed_upstream
api_cstring_char_val api_cstring_char_val_upstream
api_refusage_param api_refusage_param_upstream
api_memvar_range_check_2d api_memvar_range_check_2d_upstream
api_memvar_loc_lt api_memvar_loc_lt_upstream
api_memvar_loc_eq_nullable api_memvar_loc_eq_nullable_upstream
api_memvar_cref_init api_memvar_cref_init_upstream
api_memvar_valid_base api_memvar_valid_base_upstream
api_typed_cast_sound api_typed_cast_unsafe_upstream api_byte_heap_u32_to_s32
""".split()

SMOKE = r"""
module BigZ = Z
open Wp_qed_core_rocq

let z = BigZ.of_int
let z_str = BigZ.of_string
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* 1. QedCore: boolean, consequence, array acst/aset, subst_arr, linear arith *)
  let p_var = QBVar (z 1) in
  let q_var = QBVar (z 2) in
  check "qed_not" (api_qed_not QBTrue = QBFalse && api_qed_not QBFalse = QBTrue);
  check "qed_and" (api_qed_and QBTrue p_var = p_var && api_qed_and QBFalse p_var = QBFalse);
  check "qed_or" (api_qed_or QBFalse p_var = p_var && api_qed_or QBTrue p_var = QBTrue);
  check "qed_imply" (api_qed_imply QBFalse p_var = QBTrue && api_qed_imply p_var QBTrue = QBTrue);
  check "qed_if" (api_qed_if QBTrue p_var q_var = p_var && api_qed_if QBFalse p_var q_var = q_var);
  let h_not_a = QBNot p_var in
  let imp_ab = QBImply (p_var, q_var) in
  check "qed_conseq_fx" (api_qed_consequence h_not_a imp_ab = QBTrue);
  check "qed_conseq_up" (api_qed_consequence_upstream h_not_a imp_ab = QBFalse);
  let m0 = QAVar (z 0) in
  let k0 = QIKint (z 0) in
  let v1 = QIKint (z 1) in
  let v2 = QIKint (z 2) in
  check "qed_acst_aset_fx" (api_qed_eq_acst_aset m0 k0 v1 v2 = QBFalse &&
                            api_qed_eq_acst_aset m0 k0 v1 v1 = QBAeq (QAAset (m0, k0, v1), QAAcst v1));
  check "qed_acst_aset_up" (api_qed_eq_acst_aset_upstream m0 k0 v1 v1 = QBAnd (QBEq (v1, v1), QBAeq (m0, QAAcst v1)));
  let arr_c = QAAcst (QIVar (z 1)) in
  check "qed_subst_arr_fx" (api_qed_subst_arr (z 1) (QIKint (z 7)) arr_c = QAAcst (QIKint (z 7)));
  check "qed_subst_arr_up" (api_qed_subst_arr_upstream (z 1) (QIKint (z 7)) arr_c = arr_c);
  check "qed_arith" (
    api_qed_add (QIKint (z 3)) (QIKint (z 4)) = QIKint (z 7) &&
    api_qed_sub (QIKint (z 10)) (QIKint (z 3)) = QIKint (z 7) &&
    api_qed_mul (QIKint (z 6)) (QIKint (z 7)) = QIKint (z 42) &&
    api_qed_times (z 0) (QIVar (z 1)) = QIKint (z 0) &&
    api_qed_div (QIKint (z (-7))) (QIKint (z 2)) = QIKint (z (-3)) &&
    api_qed_mod (QIKint (z (-7))) (QIKint (z 2)) = QIKint (z (-1)) &&
    api_qed_gcd_cong_eq (z 2) (z 1) (QIVar (z 1)) = QBFalse &&
    api_qed_aget (api_qed_aset m0 k0 v2) k0 = v2
  );

  (* 2. WpArith: Cint & Cmath *)
  check "cint_bounds" (BigZ.equal (api_cint_min SInt8) (z (-128)) && BigZ.equal (api_cint_max SInt8) (z 127));
  check "is_to_cint" (api_is_cint UInt8 (z 255) && not (api_is_cint UInt8 (z 256)) &&
                      BigZ.equal (api_to_cint SInt8 (z 128)) (z (-128)));
  check "downcast_bool_fx" (BigZ.equal (api_cint_downcast true CBool (z 2)) (z 1));
  check "downcast_bool_up" (BigZ.equal (api_cint_downcast_upstream true CBool (z 2)) (z 2));
  check "cdiv_cmod" (BigZ.equal (api_cint_cdiv (z (-7)) (z 2)) (z (-3)) &&
                     BigZ.equal (api_cint_cmod (z (-7)) (z 2)) (z (-1)));
  check "iabs" (BigZ.equal (api_cmath_iabs (z (-42))) (z 42));
  check "pow_simp_fx" (api_cmath_pow_simp false (z 0) (z 0) = None &&
                       api_cmath_pow_simp true (z 5) (z 0) = Some (z 1));
  check "pow_simp_up" (api_cmath_pow_simp_upstream (z 0) (z 0) = Some (z 1));

  (* 3. WpBitwise: Cint bitwise/shifts + Bitrange + Masks *)
  check "z_bitwise" (
    BigZ.equal (api_z_land (z 0b1100) (z 0b1010)) (z 0b1000) &&
    BigZ.equal (api_z_lor (z 0b1100) (z 0b1010)) (z 0b1110) &&
    BigZ.equal (api_z_lxor (z 0b1100) (z 0b1010)) (z 0b0110) &&
    BigZ.equal (api_z_lnot (z 0)) (z (-1))
  );
  let s_nz = { sv_neg = true; sv_zero = false; sv_pos = true } in
  check "cmp_lsl" (api_smp_cmp_with_lsl s_nz (z 1) (z 2) = None &&
                   api_smp_cmp_with_lsl_upstream s_nz (z 1) (z 2) = Some true);
  check "bitk_lsr" (api_smp_bitk_lsr (z (-1)) (z 2) = None &&
                    api_smp_bitk_lsr_upstream (z (-1)) (z 2) = Some (z 1));
  check "bitk_lsl" (api_smp_bitk_lsl (z (-1)) (z 2) = None &&
                    api_smp_bitk_lsl_upstream (z (-1)) (z 2) = Some None);
  check "bitk_pow2" (api_smp_bitk_power2 (z 2) (z (-1)) = None &&
                     api_smp_bitk_power2_upstream (z 2) (z (-1)) = Some false);
  check "eq_lsl_cst" (api_smp_eq_with_lsl_cst s_nz (z 4) (z 2) = None &&
                      api_smp_eq_with_lsl_cst_upstream s_nz (z 4) (z 2) = Some false);
  let huge = BigZ.shift_left BigZ.one 62 in
  check "shift_safe" (api_smp_shift_lsl (z 0) huge = Some (z 0) &&
                      api_smp_shift_lsl (z 1) huge = None &&
                      api_smp_shift_lsl_upstream (z 0) huge = ShiftOverflow &&
                      api_smp_shift_lsr (z 42) huge = Some (z 0) &&
                      api_smp_shift_lsr (z (-42)) huge = Some (z (-1)));
  check "bitrange" (not (api_tac_bitrange_land_leq [z (-1); z 1] (z 0)) &&
                    api_tac_bitrange_land_leq_upstream [z (-1); z 1] (z 0));
  let m1 = { bm_set = z 0b0101; bm_unset = z 0b1010 } in
  check "mask_bittest" (api_mask_bittest m1 (z 0) = Some true && api_mask_bittest m1 (z 1) = Some false);
  let m_u8 = api_mask_to_uint (z 8) { bm_set = z 0; bm_unset = z 0 } in
  check "mask_to_uint" (api_mask_bittest m_u8 (z 8) = Some false && api_mask_bittest m_u8 (z 0) = None);

  (* 4. WpFloat: IEEE-754 binary32 & binary64 bit-exact semantics *)
  let pzero = z_str "0x00000000" in
  let nzero = z_str "0x80000000" in
  let one   = z_str "0x3f800000" in
  let two   = z_str "0x40000000" in
  let three = z_str "0x40400000" in
  let pinf  = z_str "0x7f800000" in
  let ninf  = z_str "0xff800000" in
  let qnan  = z_str "0x7fc00000" in
  let fmax  = z_str "0x7f7fffff" in
  let nfmax = z_str "0xff7fffff" in
  check "f32_classify" (
    api_f32_is_finite one && not (api_f32_is_nan one) && not (api_f32_is_inf one) &&
    api_f32_is_nan qnan && api_f32_is_inf pinf && api_f32_is_neg_zero nzero &&
    not (api_f32_is_neg_zero pzero)
  );
  check "f32_feq" (api_f32_feq pzero nzero && not (api_f32_feq qnan qnan));
  check "f32_neg_arith" (
    BigZ.equal (api_f32_neg pzero) nzero &&
    BigZ.equal (api_f32_add one two) three &&
    BigZ.equal (api_f32_sub three two) one &&
    BigZ.equal (api_f32_mul two three) (z_str "0x40c00000") &&
    BigZ.equal (api_f32_div one nzero) ninf &&
    BigZ.equal (api_f32_div one (api_f32_fold_upstream nzero)) pinf
  );
  check "f32_round_of_real" (
    api_f32_round_of_real qnan = None &&
    api_f32_round_of_real pinf = None &&
    api_f32_round_of_real nzero = Some pzero &&
    BigZ.equal (api_f32_round_of_real_upstream nzero) nzero
  );
  let rne_gap = BigZ.(add (mul (sub (shift_left one 24) one) (shift_left one 104)) (shift_left one 102)) in
  let two128 = BigZ.shift_left BigZ.one 128 in
  check "f32_of_Z_modes" (
    BigZ.equal (api_f32_of_Z_rne rne_gap) fmax &&
    api_f32_mlw_overflow_upstream rne_gap &&
    BigZ.equal (api_f32_of_Z_rtz two128) fmax &&
    BigZ.equal (api_f32_mlw_rtz_upstream two128) pinf &&
    BigZ.equal (api_f32_of_Z_rtn two128) fmax &&
    BigZ.equal (api_f32_of_Z_rtp (BigZ.neg two128)) nfmax
  );
  check "f32_sign_bool" (
    api_f32_sign qnan = None &&
    api_f32_sign nzero = Some FNeg &&
    api_f32_sign_upstream qnan = FPos &&
    not (api_f32_to_bool nzero) &&
    api_f32_to_bool_upstream nzero &&
    api_f32_to_bool qnan
  );
  check "f32_f64_dblround" (
    BigZ.equal (api_f64_to_f32 (api_f32_to_f64 three)) three &&
    let dbl_w = BigZ.(add (add (shift_left one 54) (shift_left one 30)) one) in
    not (BigZ.equal (api_z_to_f32_single dbl_w) (api_z_to_f32_double_upstream dbl_w))
  );
  let oob_bits = BigZ.shift_left BigZ.one 32 in
  check "membytes_codec" (
    api_membytes_f32_of_int oob_bits = None &&
    api_membytes_f32_of_int one = Some one &&
    BigZ.equal (api_membytes_int_of_f32 one) one &&
    not (BigZ.equal (api_membytes_codec_upstream oob_bits) oob_bits)
  );

  (* 5. WpMemory: Typed / Typed+ref / Typed+cast *)
  let p1 = { a_base = z 1; a_offset = z 0 } in
  let p2 = api_addr_shift p1 (z 4) in
  check "addr_valid_sep" (
    api_r_eq_shift p2 { a_base = z 1; a_offset = z 4 } &&
    not (api_valid_obj (z 4) { a_base = z 1; a_offset = z 2 } (z 5)) &&
    api_valid_obj_upstream (z 4) { a_base = z 1; a_offset = z 2 } (z 5) &&
    api_valid_rd (z 4) { a_base = z (-1); a_offset = z 0 } (z 4) &&
    not (api_valid_rw (z 4) { a_base = z (-1); a_offset = z 0 } (z 4)) &&
    api_r_separated p1 (z 4) p2 (z 4) &&
    api_r_included { a_base = z 1; a_offset = z 1 } (z 2) p1 (z 4) &&
    api_r_invalid (z 4) { a_base = z 0; a_offset = z 0 } (z 1)
  );
  check "memaddr_range" (
    let p10 = { a_base = z 1; a_offset = z 10 } in
    let (_, lo_fx), hi_fx = api_memaddr_range p10 (z 1) (Some (z 0)) None in
    let (_, lo_up), hi_up = api_memaddr_range_upstream p10 (z 1) (Some (z 0)) None in
    let (_, _), chi_fx = api_memaddr_range p1 (z 4) (Some (z 0)) (Some (z 0)) in
    let (_, _), chi_up = api_memaddr_range_upstream p1 (z 4) (Some (z 0)) (Some (z 0)) in
    lo_fx = Some (z 10) && hi_fx = None && lo_up = Some (z 0) && hi_up = None &&
    chi_fx = Some (z 3) && chi_up = Some (z 4)
  );
  check "range_inc" (
    let r_inf = ((z 1, None), None) in
    let r_fin = ((z 1, Some (z 0)), Some (z 10)) in
    not (api_range_included r_inf r_fin) &&
    api_memvar_included_delta_upstream r_inf r_fin
  );
  check "ptr_trunc_rank" (
    let big = BigZ.shift_left BigZ.one 64 in
    BigZ.equal (api_int_of_addr_trunc (z 64) (api_addr_of_int_trunc (z 64) big)) (z 0) &&
    BigZ.equal (api_int_of_addr_upstream big) big &&
    not (BigZ.equal (api_chunk_rank CM_U128) (api_chunk_rank CM_F32)) &&
    BigZ.equal (api_chunk_rank_upstream CM_U128) (api_chunk_rank_upstream CM_F32)
  );
  let mem_off q = q.a_offset in
  check "memloader_2d" (
    api_memloader_2d_get mem_off p1 (z 2) (z 3) (z 0) (z 1) = Some (z 1) &&
    api_memloader_2d_get_rev_upstream mem_off p1 (z 2) (z 3) (z 0) (z 1) = Some (z 3) &&
    api_memloader_2d_get mem_off p1 (z 2) (z 3) (z 2) (z 0) = None &&
    BigZ.equal (api_memloader_oob_get_upstream mem_off p1 (z 2) (z 3) (z 2) (z 0)) (z 6)
  );
  let fl1 = { fl_byte_off = z 0; fl_size = z 4; fl_chunk = CM_U32 } in
  let fl2 = { fl_byte_off = z 4; fl_size = z 4; fl_chunk = CM_S32 } in
  let tf1 = { tf_layout = { fl_byte_off = z 0; fl_size = z 8; fl_chunk = CM_Ptr }; tf_ptee = Some CM_U32 } in
  let tf2 = { tf_layout = { fl_byte_off = z 0; fl_size = z 8; fl_chunk = CM_Ptr }; tf_ptee = Some CM_S32 } in
  check "layout_cstring_ref" (
    not (api_layout_fits [fl1] [fl1; fl2]) &&
    api_layout_fits_upstream [fl1] [fl1; fl2] &&
    not (api_layout_fits_typed (z 8) (z 8) [tf1] [tf2]) &&
    api_layout_fits_typed_upstream (z 8) (z 8) [tf1] [tf2] &&
    BigZ.equal (api_cstring_char_val true (z 200)) (z (-56)) &&
    BigZ.equal (api_cstring_char_val_upstream (z 200)) (z 200) &&
    api_refusage_param U_ByAddr = U_ByAddr &&
    api_refusage_param_upstream U_ByAddr = U_NoAccess
  );
  check "memvar_and_cast" (
    not (api_memvar_range_check_2d (z 2) (z 3) (z 0) (z 0) (z 5)) &&
    api_memvar_range_check_2d_upstream (z 2) (z 3) (z 0) (z 0) (z 5) &&
    api_memvar_loc_lt false (z 0) (z 0) = CmpUnknown &&
    api_memvar_loc_lt_upstream false (z 0) (z 0) = CmpTrue &&
    api_memvar_loc_eq_nullable true true false true true = CmpTrue &&
    api_memvar_loc_eq_nullable_upstream true true false true true = CmpFalse &&
    not (api_memvar_cref_init false) && api_memvar_cref_init_upstream false &&
    not (api_memvar_valid_base true true true) &&
    api_memvar_valid_base_upstream false true true true &&
    not (api_typed_cast_sound CM_U32 CM_S32) &&
    BigZ.equal (api_typed_cast_unsafe_upstream CM_U32 CM_S32 (z 0) (z 42)) (z 0) &&
    BigZ.equal (api_byte_heap_u32_to_s32 (z 42)) (z 42) &&
    BigZ.equal (api_byte_heap_u32_to_s32 (z_str "0xffffffff")) (z (-1))
  );
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("API_VERIFIED_OPS=" ^ string_of_int __VER_VALS__);
  print_endline ("API_UPSTREAM_OPS=" ^ string_of_int __UP_VALS__);
  print_endline "OCaml WP_QED_CORE interface + smoke checks passed."
"""

sig_names = WP_QED_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in WP_QED_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: WP_QED_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of WpQedApi.v differ from WP_QED_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
up_count = sum(1 for n in mli_names if n.endswith("_upstream"))
ver_count = len(mli_names) - up_count
code = (SMOKE
        .replace("__API_VALS__", str(len(mli_names)))
        .replace("__VER_VALS__", str(ver_count))
        .replace("__UP_VALS__", str(up_count)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  WP_QED_CORE declares {len(sig_names)} api_* values ({ver_count} verified + {up_count} _upstream = WpQedApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -c float_shim.ml
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml wp_qed_core_rocq.mli wp_qed_core_rocq.ml sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Checking negative-witness catalogue against diff_report.json and writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" "$SIG_OUT" "$DIFF_REPORT" \
  "$BUILD_LOG" "${ROCQ_FILES[@]}" <<'PY'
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
extract_sha = json.loads(pathlib.Path(sys.argv[4]).read_text(encoding="utf-8"))
sig_out = pathlib.Path(sys.argv[5]).read_text(encoding="utf-8")
diff_path = pathlib.Path(sys.argv[6])
build_log = pathlib.Path(sys.argv[7]).read_text(encoding="utf-8", errors="replace")
rocq_files = sys.argv[8:]

m_ops = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
m_ver = re.search(r"^API_VERIFIED_OPS=(\d+)$", sig_out, re.M)
m_up = re.search(r"^API_UPSTREAM_OPS=(\d+)$", sig_out, re.M)
if not m_ops or not m_ver or not m_up or "smoke checks passed" not in sig_out:
    sys.exit("ERROR: sig_check did not report exported operations and a passed smoke test")
exported_ops = int(m_ops.group(1))
verified_ops = int(m_ver.group(1))
upstream_ops = int(m_up.group(1))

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

ocaml_files = [
    "zarith_shim.ml",
    "float_shim.ml",
    "float_shim_stubs.c",
    "extracted/wp_qed_core_rocq.ml",
    "extracted/wp_qed_core_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())
if total_theorems != assump["assumptions_checked"]:
    sys.exit("ERROR: theorem count differs from the number of audited theorems")

CLASSES = {
    "bug": "defect confirmed on live Frama-C by the differential probe",
    "design": "design assumption or latent defect, proved on the model only, not shown reachable",
    "precond": "documented precondition (guard of the source), total answer of the model",
    "cand": "rejected candidate",
}
nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
nw_text = stripped["NegativeWitnesses.v"]
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", nw_text, re.M)
allowed_nw = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_allowed_nw = [t for t in nw_thms if "NegativeWitnesses." + t not in allowed_nw]
if not_allowed_nw:
    sys.exit(f"ERROR: NegativeWitnesses theorems depend on a CompCert parameter: {not_allowed_nw}")

entries = re.findall(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,/-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
    nw_raw, re.M)
raw_witness_lines = re.findall(r"^\s*WITNESS\b", nw_raw, re.M)
if len(entries) != len(raw_witness_lines):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")

diff_summary = {"present": False, "path": str(diff_path)}
confirmed_live = set()
notes = []
if diff_path.is_file():
    diff = json.loads(diff_path.read_text(encoding="utf-8"))
    for d_item in diff.get("live_defects", []):
        if isinstance(d_item, dict) and d_item.get("id") and d_item.get("reproduced_live") is True:
            confirmed_live.add(d_item["id"])
    diff_summary = {
        "present": True,
        "path": str(diff_path),
        "status": diff.get("status"),
        "confirmed_live_ids": sorted(confirmed_live),
    }
else:
    notes.append(f"differential report not found: {diff_path}")

witnesses = []
if entries:
    stems = [e[0] for e in entries]
    if len(set(stems)) != len(stems):
        sys.exit(f"ERROR: duplicate WITNESS stems in NegativeWitnesses.v: {stems}")
    for stem, cls, _lines, _diff in entries:
        if cls not in CLASSES:
            sys.exit(f"ERROR: WITNESS {stem}: unknown class {cls}")

    def owner(name):
        best = None
        for stem in stems:
            for kind, prefix, suffix in (("refutations", "refute_", ""),
                                         ("fixed_theorems", "fixed_", "_satisfies_spec"),
                                         ("companions", "companion_", "")):
                full = prefix + stem
                ok = name.endswith(suffix) and (
                    name == full + suffix or name.startswith(full + "_"))
                if kind == "companions" and name == full:
                    ok = False
                if ok and (best is None or len(stem) > len(best[0])):
                    best = (stem, kind)
        return best

    details = {stem: {"refutations": [], "fixed_theorems": [], "companions": []} for stem in stems}
    for t in nw_thms:
        o = owner(t)
        if o is None:
            sys.exit(f"ERROR: NegativeWitnesses theorem {t} belongs to no WITNESS entry")
        details[o[0]][o[1]].append(t)

    def statement(name):
        st = re.search(r"^\s*Theorem\s+" + re.escape(name) + r"\s*:(.*?)^\s*Proof\.",
                       nw_text, re.M | re.S)
        return st.group(1).strip() if st else None

    unbacked = []
    for stem, cls, lines, diff_id in entries:
        d = details[stem]
        if cls == "cand":
            if not (d["refutations"] or d["fixed_theorems"] or d["companions"]):
                sys.exit(f"ERROR: {cls}_{stem} has no theorem")
        elif not d["refutations"] or not d["fixed_theorems"]:
            sys.exit(f"ERROR: {cls}_{stem} needs at least one refute_* and one fixed_*_satisfies_spec Theorem")
        for t in d["refutations"]:
            st = statement(t)
            if st is None or not st.startswith("~"):
                sys.exit(f"ERROR: {t} is not stated as the negation of a specification")
        for t in d["fixed_theorems"]:
            st = statement(t)
            if st is None or st.startswith("~"):
                sys.exit(f"ERROR: {t} is stated as a negation")
        if not diff_path.is_file():
            live = "not_checked_no_diff_report"
        elif diff_id == "none":
            live = "no_diff_report_entry"
        elif diff_id in confirmed_live:
            live = "confirmed_live"
        else:
            live = "diff_id_not_found"
        if cls == "bug" and live != "confirmed_live":
            unbacked.append(f"bug_{stem} (diff={diff_id}: {live})")
        witnesses.append({
            "id": f"{cls}_{stem}",
            "stem": stem,
            "classification": cls,
            "upstream_lines": lines,
            "diff_report_id": None if diff_id == "none" else diff_id,
            "live_status": live,
            "refutations": d["refutations"],
            "fixed_theorems": d["fixed_theorems"],
            "companions": d["companions"],
        })
    for u in unbacked:
        notes.append(f"classified as a live defect, not confirmed by diff_report.json: {u}")
else:
    if not nw_thms:
        sys.exit("ERROR: NegativeWitnesses.v has no Theorem declarations")
    refutes = [t for t in nw_thms if t.startswith("refute_")]
    fixeds = [t for t in nw_thms if t.startswith("fixed_")]
    if not refutes:
        sys.exit("ERROR: NegativeWitnesses.v has no refute_* theorems")
    for t in refutes:
        witnesses.append({
            "id": t,
            "stem": t[len("refute_"):],
            "classification": "bug",
            "refutations": [t],
            "fixed_theorems": [f for f in fixeds if f.startswith("fixed_" + t[len("refute_"):])],
            "companions": [],
        })

for n_ in notes:
    print("  NOTE: " + n_)

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

bridge_counts = assump["class_counts_by_file"].get(
    "WpQedCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
stage_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./') and log_lines[i + 1].startswith("Warning:")
)

report = {
    "track": "B",
    "tool": "rocq",
    "status": "passed",
    "gates": ["source_hygiene", "clean_build", "assumption_audit", "extraction_hygiene",
              "ocaml_compile_and_smoke", "negative_witnesses_and_report"],
    "gates_passed": 6,
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "wp_qed_build_warning_count": stage_warnings,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_compcert_parameters_core": assump["zero_compcert_parameters_core"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "zero_rdefinitions_extracted": True,
    "zero_classical_extracted": True,
    "shim_identical_to_fval": holes["shim_identical_to_fval"],
    "shim_sha256": holes["shim_sha256"],
    "extraction_identical_to_committed": True,
    "extracted_sha256": extract_sha,
    "exported_operations_count": exported_ops,
    "verified_operations_count": verified_ops,
    "upstream_operations_count": upstream_ops,
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "stdlib_reals_only_count": assump["stdlib_reals_only_count"],
    "stdlib_reals_and_compcert_count": assump["stdlib_reals_and_compcert_count"],
    "allowed_stdlib_reals_axioms": assump["allowed_stdlib_reals_axioms"],
    "upstream_compcert_parameters": assump["upstream_compcert_parameters"],
    "unexpected_axioms": assump["unexpected_axioms"],
    "assumption_file_max_class": assump["file_max_class"],
    "assumption_class_counts_by_file": assump["class_counts_by_file"],
    "closed_under_global_context_theorems": assump["classes"]["closed"],
    "stdlib_reals_only_theorems": assump["classes"]["reals"],
    "stdlib_reals_and_compcert_theorems": assump["classes"]["reals_compcert"],
    "theorem_count": total_theorems,
    "lemma_count": total_lemmas,
    "total_proved_statements": total_theorems + total_lemmas,
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "rocq_loc_total": sum(loc_by_file.values()),
    "rocq_loc_by_file": loc_by_file,
    "ocaml_loc": ocaml_loc,
    "negative_witness_classes": CLASSES,
    "negative_witness_count": len(witnesses),
    "negative_witness_ids_by_class": by_class,
    "negative_witnesses": witnesses,
    "diff_report": diff_summary,
    "notes": notes,
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_wp_qed",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Integers,Floats}, compcert.common.{Values,Memory,Events}, "
                              "compcert.cfrontend.{Clight,Cop,Ctypes})",
        "bridge_theorem_count": theorems_by_file["WpQedCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["WpQedCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("WpQedCompCertBridge.")],
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "sibling_theories": siblings,
        "external_libraries": externals,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "smoke_test_ok": True,
    "extracted_files": [
        "extracted/wp_qed_core_rocq.ml",
        "extracted/wp_qed_core_rocq.mli",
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
print("  Wrote rocq_report.json successfully.")
PY
echo "VERIFY PASSED: 6/6 gates."
