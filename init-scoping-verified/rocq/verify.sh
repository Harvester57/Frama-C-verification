#!/usr/bin/env bash
# Offline verification of init-scoping-verified (Rocq 9.2, Track B):
# InitScoping_core, covering global & compound C99 initialization, -lib-entry
# abstract state construction, and escaping-local scoping / clobbered_set
# tracking, proved against upstream CompCert 3.18 and composed on IvalVerified,
# FvalVerified, OffsetmapVerified, CvalueVerified, and ModelVerified.
# Six gates; any failure exits non-zero and leaves a rocq_report.json with
# "status": "failed".  The source tree is only written in rocq_report.json
# (gate 6); extracted/ is compared, never rewritten.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"
DIFF_REPORT="${INIT_SCOPING_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  InitScopingTypes.v
  GlobalInit.v
  LibEntryInit.v
  LocalsScoping.v
  InitScopingApi.v
  InitScopingCompCertBridge.v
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

# A report of an earlier run must never survive a failing run.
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
    printf '{\n  "track": "B",\n  "tool": "rocq",\n  "status": "failed",\n  "failed_gate": %d,\n  "failed_gate_name": "%s"\n}\n' \
      "$CURRENT_GATE" "$name" > "$SCRIPT_DIR/rocq_report.json"
    echo "VERIFY FAILED at gate ${CURRENT_GATE}/6 (${name})." >&2
  fi
  exit "$rc"
}
trap finish EXIT

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" \
  "$MODEL_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes and declarations (comment-stripped), encoding, solver caches..."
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
    text = strip_coq_comments(raw.decode("utf-8", errors="replace"))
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
if hits:
    print("ERROR: Found forbidden proof hole, declaration, encoding problem or cache file:")
    for h in hits:
        print("  " + h)
    sys.exit(1)
out_path.write_text(json.dumps({"admitted_count": admitted, "files": len(files)}) + chr(10),
                    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      "(ASCII, LF, no tabs, no solver cache).")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" \
  "$WORK_DIR/model" "$WORK_DIR/init_scoping"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/init_scoping/"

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
CACHE_FILES="$(find . "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" \
  "$MODEL_ROCQ_DIR" \
  \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in the source trees:"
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
    "InitScopingTypes": "closed",
    "GlobalInit": "closed",
    "LibEntryInit": "closed",
    "LocalsScoping": "closed",
    "InitScopingApi": "closed",
    "NegativeWitnesses": "closed",
    "InitScopingCompCertBridge": "reals_compcert",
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
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every init-scoping file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters, "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extraction: zero Obj.magic / assert false / == / mutable refs, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name init_scoping_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce init_scoping_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/init_scoping_core_rocq.ml"),
    (sys.argv[3], "extracted/init_scoping_core_rocq.mli"),
]:
    fresh = pathlib.Path(src_s).read_bytes()
    dst = pathlib.Path(dst_s)
    if not dst.is_file():
        sys.exit(f"ERROR: committed file {dst_s} is missing")
    committed = dst.read_bytes()
    if b"\r" in fresh or b"\r" in committed:
        sys.exit(f"ERROR: CR byte in {dst_s} (fresh or committed)")
    if fresh != committed:
        sys.exit(f"ERROR: the fresh extraction differs from the committed {dst_s} "
                 f"({len(fresh)} bytes against {len(committed)})")
    text = fresh.decode("utf-8")
    if "Obj.magic" in text:
        sys.exit(f"ERROR: Found Obj.magic in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
        if "(fun _ _ _ _ _ -> Float_shim.f_nan)" in text or "(fun _ _ _ -> Float_shim.f_nan)" in text:
            sys.exit(f"ERROR: Found a float pruning stub in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh extraction byte-identical "
      "to extracted/init_scoping_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + Float shim + extracted OCaml + INIT_SCOPING_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/init_scoping_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/init_scoping_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/init_scoping_core_rocq.mli" InitScopingApi.v <<'PY'
import pathlib, re, sys

INIT_SCOPING_CORE = """
api_default_cfg api_empty_state api_encode_int_bytes
api_cell_byte api_cell_zero api_cell_uninit api_cell_top_byte
api_cell_ptr api_cell_garbled api_bs_singleton api_bs_of_list
api_init_global api_init_program
api_lib_entry_global api_lib_entry_program
api_lib_entry_float64 api_lib_entry_float32
api_float64_allows_nan api_float64_allows_inf
api_enter_block api_leave_block api_unwind_blocks
api_enter_call api_leave_call
api_write_byte_strong api_write_byte_weak api_write_range_strong
api_memset_bytes api_copy_bytes api_top_addresses_of_locals
api_finalize_recursive_call
api_read_byte api_read_raw api_is_bottom
api_block_is_live api_block_is_readonly api_block_is_volatile
api_is_clobbered api_cell_is_init api_cell_is_escaping
api_cell_mentions_base api_cell_singleton_byte api_cell_is_top_byte
init_scoping_exported_ops
""".split()

SMOKE = r"""
module BigZ = Z
open Init_scoping_core_rocq

let z = BigZ.of_int
let check name b = if not b then (Printf.printf "SMOKE FAILURE: %s\n" name; exit 1)

let () =
  let n = BigZ.to_int init_scoping_exported_ops in
  check "init_scoping_exported_ops" (n = __API_VALS__ - 1);

  (* 1. LE vs BE byte encoding of 0x12345678 *)
  let le = List.map BigZ.to_int (api_encode_int_bytes true (z 4) (z 0x12345678)) in
  let be = List.map BigZ.to_int (api_encode_int_bytes false (z 4) (z 0x12345678)) in
  check "le_bytes" (le = [0x78; 0x56; 0x34; 0x12]);
  check "be_bytes" (be = [0x12; 0x34; 0x56; 0x78]);

  (* 2. Defect #62: union with volatile non-first member *)
  let u_vol_ty = CTUnion (z 4, CMCons (z 1, CTScalar (z 1, true),
                    CMCons (z 2, CTQual (false, true, CTScalar (z 4, true)), CMNil))) in
  let gd_uvol = { gd_base = z 1; gd_size = z 4; gd_type = u_vol_ty;
                  gd_readonly = false; gd_volatile = false; gd_extern = false;
                  gd_fc_mutable = false; gd_init = None; gd_has_explicit_init = false } in
  let st_uvol = api_init_global api_default_cfg gd_uvol api_empty_state in
  check "bug_62_union_vol" (api_cell_is_top_byte (api_read_byte st_uvol (z 1) (z 0)));

  (* 3. Defect #63: -lib-entry non-const union with const + mutable member *)
  let u_cst_ty = CTUnion (z 4, CMCons (z 1, CTQual (true, false, CTScalar (z 4, true)),
                    CMCons (z 2, CTScalar (z 4, true), CMNil))) in
  let gd_ucst = { gd_base = z 1; gd_size = z 4; gd_type = u_cst_ty;
                  gd_readonly = false; gd_volatile = false; gd_extern = false;
                  gd_fc_mutable = false; gd_init = Some (CIInt (z 4, z 42));
                  gd_has_explicit_init = true } in
  let st_ucst = api_lib_entry_global api_default_cfg gd_ucst api_empty_state in
  check "bug_63_union_const" (api_cell_is_top_byte (api_read_byte st_ucst (z 1) (z 0)));

  (* 4. Defect #64: -lib-entry const fc_mutable char array with CIString *)
  let gd_fcm = { gd_base = z 1; gd_size = z 4; gd_type = CTArray (CTScalar (z 1, true), z 4);
                 gd_readonly = true; gd_volatile = false; gd_extern = false;
                 gd_fc_mutable = true; gd_init = Some (CIString ([z 97; z 98; z 99; z 0], z 4));
                 gd_has_explicit_init = true } in
  let st_fcm = api_lib_entry_global api_default_cfg gd_fcm api_empty_state in
  check "bug_64_fc_mutable"
    (not (api_is_bottom st_fcm) && api_block_is_live st_fcm (z 1)
     && not (api_block_is_readonly st_fcm (z 1))
     && api_cell_is_top_byte (api_read_byte st_fcm (z 1) (z 0)));

  (* 5. Defect #65: 3-way special float modes *)
  check "bug_65_sf_all"
    (api_float64_allows_nan (api_lib_entry_float64 SFAll)
     && api_float64_allows_inf (api_lib_entry_float64 SFAll));
  check "bug_65_sf_nonan"
    (not (api_float64_allows_nan (api_lib_entry_float64 SFNoNan))
     && api_float64_allows_inf (api_lib_entry_float64 SFNoNan));
  check "bug_65_sf_finite"
    (not (api_float64_allows_nan (api_lib_entry_float64 SFFinite))
     && not (api_float64_allows_inf (api_lib_entry_float64 SFFinite)));

  (* 6. Defect #67: memset with garbled mix of local address marks escaping on leave_block *)
  let gd_buf = { gd_base = z 1; gd_size = z 8; gd_type = CTArray (CTScalar (z 1, false), z 8);
                 gd_readonly = false; gd_volatile = false; gd_extern = false;
                 gd_fc_mutable = false; gd_init = None; gd_has_explicit_init = false } in
  let st0 = api_init_global api_default_cfg gd_buf api_empty_state in
  let (locs, st1) = api_enter_block api_default_cfg [z 4] st0 in
  let b_loc = fst (List.hd locs) in
  let st2 = api_memset_bytes (api_bs_singleton (z 1)) (z 0) (z 8)
              (api_cell_garbled (api_bs_singleton b_loc)) true st1 in
  let st3 = api_leave_block st2 in
  check "bug_67_memset_esc" (api_cell_is_escaping (api_read_raw st3 (z 1) (z 0)));

  (* 7. Defect #66: recursive call copy-base reversion in clob + ptr *)
  let st_r0 = api_init_global api_default_cfg gd_buf api_empty_state in
  let (outer_locs, st_r1) = api_enter_call api_default_cfg (z 1) [z 4; z 8] st_r0 in
  let b_ox = fst (List.nth outer_locs 0) in
  let b_op = fst (List.nth outer_locs 1) in
  let (inner_locs, st_r2) = api_enter_call api_default_cfg (z 2) [z 4; z 8] st_r1 in
  let b_cx = fst (List.nth inner_locs 0) in
  let b_cp = fst (List.nth inner_locs 1) in
  let st_r3 = api_write_range_strong b_cp (z 0) (z 8) (api_cell_ptr b_cx (z 0)) st_r2 in
  let st_r4 = api_finalize_recursive_call [(b_ox, b_cx); (b_op, b_cp)] (api_bs_of_list []) st_r3 in
  check "bug_66_rec_clob" (api_is_clobbered st_r4 b_op);
  check "bug_66_rec_ptr" (api_cell_mentions_base b_ox (api_read_raw st_r4 b_op (z 0)));

  (* 8. Outer recursive frame stays non-escaping when inner frame exits *)
  let st_f0 = api_init_global api_default_cfg gd_buf api_empty_state in
  let (f1_locs, st_f1) = api_enter_call api_default_cfg (z 1) [z 4] st_f0 in
  let b_outer = fst (List.hd f1_locs) in
  let st_f2 = api_write_byte_strong (z 1) (z 0) (api_cell_ptr b_outer (z 0)) st_f1 in
  let (_f2_locs, st_f3) = api_enter_call api_default_cfg (z 2) [z 4] st_f2 in
  let st_f4 = api_leave_call st_f3 in
  check "outer_frame_live"
    (not (api_cell_is_escaping (api_read_raw st_f4 (z 1) (z 0)))
     && api_cell_mentions_base b_outer (api_read_raw st_f4 (z 1) (z 0)));
  let st_f5 = api_leave_call st_f4 in
  check "outer_frame_freed" (api_cell_is_escaping (api_read_raw st_f5 (z 1) (z 0)));

  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  print_endline "OCaml INIT_SCOPING_CORE interface + smoke checks passed."
"""

sig_names = INIT_SCOPING_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = set(re.findall(r"^val\s+(\w+)\s*:", mli, re.M))
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate value in INIT_SCOPING_CORE")
missing = sorted(set(sig_names) - mli_names)
if missing:
    sys.exit(f"ERROR: INIT_SCOPING_CORE values missing from the extracted interface: {missing}")
for name in sig_names:
    if not re.search(r"^Definition\s+" + re.escape(name) + r"\b", api_v, re.M):
        sys.exit(f"ERROR: {name} is not a Definition of InitScopingApi.v")
code = SMOKE.replace("__API_VALS__", str(len(sig_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  INIT_SCOPING_CORE declares {len(sig_names)} values (all defined in InitScopingApi.v and present in the extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml init_scoping_core_rocq.mli init_scoping_core_rocq.ml sig_check.ml \
    float_shim_stubs.o -cclib -lm -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Cross-checking the negative witnesses against diff_report.json and writing rocq_report.json..."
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

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m or "smoke checks passed" not in sig_out:
    sys.exit("ERROR: sig_check did not report api_exported_ops and a passed smoke test")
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

ocaml_files = [
    "zarith_shim.ml",
    "float_shim.ml",
    "float_shim_stubs.c",
    "extracted/init_scoping_core_rocq.ml",
    "extracted/init_scoping_core_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())
if total_theorems != assump["assumptions_checked"]:
    sys.exit("ERROR: theorem count differs from the number of audited theorems")

if not diff_path.is_file():
    sys.exit(f"ERROR: differential report not found: {diff_path}")
diff = json.loads(diff_path.read_text(encoding="utf-8"))
if diff.get("status") != "passed" or diff.get("passed") is not True:
    sys.exit("ERROR: diff_report.json is not a passed report")
known = diff.get("known_bugs", [])
known_ids = [e["bug_id"] for e in known]
if len(set(known_ids)) != len(known_ids) or not all(i.startswith("bug_") for i in known_ids):
    sys.exit(f"ERROR: unexpected known_bugs ids in diff_report.json: {known_ids}")
for e in known:
    if e.get("init_scoping_core_sound") is not True or e.get("reproduced_live") is not True:
        sys.exit(f"ERROR: {e['bug_id']}: not reproduced live or InitScoping_core not sound in diff_report.json")
precond_ids = [e["bug_id"] for e in diff.get("documented_preconditions", [])]

nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witness_ids = re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M)
if len(witness_ids) != len(re.findall(r"^\s*WITNESS\b", nw_raw, re.M)):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")
ids = [w[0] for w in witness_ids]
if len(set(ids)) != len(ids) or not all(i.startswith("bug_") for i in ids):
    sys.exit(f"ERROR: duplicate or misnamed WITNESS ids in NegativeWitnesses.v: {ids}")
for bid, d in witness_ids:
    if bid != d:
        sys.exit(f"ERROR: WITNESS {bid} names another diff_report id: {d}")
if set(ids) != set(known_ids):
    sys.exit(
        "ERROR: WITNESS ids and known_bugs of diff_report.json differ: "
        f"without witness {sorted(set(known_ids) - set(ids))}, "
        f"witness without known bug {sorted(set(ids) - set(known_ids))}"
    )
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", stripped["NegativeWitnesses.v"], re.M)
closed = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems above the Stdlib.Reals class: {not_closed}")

traps = [t for t in nw_thms if t.startswith("trap_")]
documented = re.findall(r"^\s*-\s+\[(trap_[A-Za-z0-9_']+)\]:", nw_raw, re.M)
if not traps or sorted(traps) != sorted(documented):
    sys.exit(f"ERROR: trap_* theorems {sorted(traps)} differ from the documented traps {sorted(documented)}")
other = [t for t in nw_thms if not t.startswith(("trap_", "refute_buggy_", "fixed_", "buggy_"))]
if other:
    sys.exit(f"ERROR: NegativeWitnesses theorems outside the naming scheme: {other}")
details = {bid: {"diff_report_id": d,
                 "refutations": [t for t in nw_thms if t.startswith("refute_buggy_" + bid[len("bug_"):])],
                 "fixed_theorems": [t for t in nw_thms if t.startswith("fixed_" + bid[len("bug_"):])]}
           for bid, d in witness_ids}
for bid, d in details.items():
    if not d["refutations"]:
        sys.exit(f"ERROR: {bid} needs at least one refute_buggy_* Theorem")
    if not d["fixed_theorems"]:
        sys.exit(f"ERROR: {bid} needs at least one fixed_* Theorem")
precond_details = {}

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
init_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./init_scoping/') and log_lines[i + 1].startswith("Warning:")
    and "Setting extraction output directory" not in log_lines[i + 1]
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
    "init_scoping_build_warning_count": init_warnings,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_axioms_core": True,
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "extraction_identical_to_committed": True,
    "extracted_sha256": extract_sha,
    "exported_operations_count": exported_ops,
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
    "negative_witnesses": {bid: "refuted" for bid in ids},
    "design_trap_theorems": traps,
    "negative_witness_details": details,
    "precondition_witnesses": precond_details,
    "diff_report": {
        "status": diff["status"],
        "frama_c_version": diff.get("frama_c_version"),
        "known_bug_ids": sorted(known_ids),
        "documented_precondition_ids": sorted(precond_ids),
    },
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_memory_and_genv",
        "upstream_reference": "coq-compcert 3.18 (compcert.common.Memory, Memdata, Values, Globalenvs, AST, Events; "
                              "compcert.cfrontend.Ctypes, Clight, ClightBigstep; compcert.lib.Integers, Floats)",
        "bridge_theorem_count": theorems_by_file["InitScopingCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["InitScopingCompCertBridge.v"],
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
        "extracted/init_scoping_core_rocq.ml",
        "extracted/init_scoping_core_rocq.mli",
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
echo "VERIFY PASSED: 6/6 gates."
