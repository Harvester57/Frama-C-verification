#!/usr/bin/env bash
# Offline verification of apron-glue-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta / master Eva Apron glue layer, Locations_product, and
# Context_product proved against upstream CompCert 3.18 Clight, composed on
# IvalVerified, FvalVerified, OffsetmapVerified, CvalueVerified, and
# ModelVerified. Six gates; any failure exits non-zero and leaves a
# rocq_report.json with "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"
DIFF_REPORT="${APRON_GLUE_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  ApronTypes.v
  ApronTranslate.v
  ApronDomain.v
  ApronBoxManager.v
  LocationsContextProduct.v
  ApronGlueApi.v
  ApronGlueCompCertBridge.v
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
CURRENT_GATE=0

finish() {
  rc=$?
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON"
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

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes/declarations, encoding, solver caches, shim..."
python3 - "$HOLES_JSON" "$FVAL_ROCQ_DIR/zarith_shim.ml" "${ROCQ_FILES[@]}" <<'PY'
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
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

out_path = pathlib.Path(sys.argv[1])
fval_shim = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

on_disk = sorted(p.name for p in pathlib.Path(".").glob("*.v"))
if sorted(files) != on_disk:
    sys.exit(f"ERROR: .v files on disk {on_disk} differ from audited list {sorted(files)}")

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
    line_cnt = len(raw.splitlines())
    if line_cnt > 1500:
        hits.append(f"{fname}: {line_cnt} lines exceeds 1500-line modularity limit")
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
    hits.append(f"{c}: solver cache file in source tree")

outputs = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o"))
    or p.name == "_build"
)
for o in outputs:
    hits.append(f"{o}: build output in source tree")

shim = pathlib.Path("zarith_shim.ml")
if not shim.is_file() or not fval_shim.is_file():
    hits.append(f"zarith_shim.ml or {fval_shim} is missing")
elif shim.read_bytes() != fval_shim.read_bytes():
    hits.append(f"zarith_shim.ml is not byte-identical to {fval_shim}")
for stray in ("float_shim.ml", "float_shim_stubs.c"):
    if pathlib.Path(stray).exists():
        hits.append(f"{stray}: float shim in an integer-only domain")
for script in ("verify.sh",):
    raw = pathlib.Path(script).read_bytes()
    if b"\r" in raw or any(c > 127 for c in raw):
        hits.append(f"{script}: CR line ending or non-ASCII byte")

if hits:
    print("ERROR: Source hygiene failures:")
    for h in hits:
        print("  " + h)
    sys.exit(1)

out_path.write_text(
    json.dumps({
        "admitted_count": admitted,
        "files": len(files),
        "zarith_shim_sha256": hashlib.sha256(shim.read_bytes()).hexdigest(),
    }) + "\n",
    encoding="utf-8", newline="\n")
print(f"  Verified: 0 forbidden proof holes/declarations across {len(files)} .v files; shim parity OK.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 6-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" \
  "$WORK_DIR/model" "$WORK_DIR/apron_glue"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/apron_glue/"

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
  "$MODEL_ROCQ_DIR" \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found: $CACHE_FILES" >&2
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s."

CURRENT_GATE=3
echo "[3/6] Verifying Print Assumptions outputs (strict three-class audit against every Theorem)..."
python3 - "$BUILD_LOG" "$ASSUMP_JSON" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

def strip_coq_comments(text: str) -> str:
    out, i, n, depth = [], 0, len(text), 0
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
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

log_text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
out_path = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

theorems_by_file = {}
lemmas_by_file = {}
lines_by_file = {}
declared_theorems = []
for fname in files:
    raw = pathlib.Path(fname).read_text(encoding="utf-8")
    lines_by_file[fname] = len(raw.splitlines())
    clean = strip_coq_comments(raw)
    thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", clean, re.M)
    lems = re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", clean, re.M)
    theorems_by_file[fname] = len(thms)
    lemmas_by_file[fname] = len(lems)
    mod = pathlib.Path(fname).stem
    for t in thms:
        declared_theorems.append(f"{mod}.{t}")

extract_clean = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
audited = re.findall(r"^\s*Print\s+Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_clean, re.M)

if sorted(declared_theorems) != sorted(audited):
    missing = sorted(set(declared_theorems) - set(audited))
    extra = sorted(set(audited) - set(declared_theorems))
    sys.exit(f"ERROR: Print Assumptions mismatch. missing={missing} extra={extra}")

STDLIB_4 = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
}
EVENTS_2 = {
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
}

blocks = []
lines = log_text.splitlines()
i = 0
while i < len(lines):
    line = lines[i].strip()
    if line == "Closed under the global context":
        blocks.append(set())
        i += 1
    elif line == "Axioms:":
        axioms = set()
        i += 1
        while i < len(lines):
            l = lines[i]
            if l.strip() == "Closed under the global context" or l.strip() == "Axioms:" or l.startswith("File "):
                break
            m = re.match(r"^([A-Za-z0-9_.']+)\s*:", l)
            if m:
                axioms.add(m.group(1))
            i += 1
        blocks.append(axioms)
    else:
        i += 1

if len(blocks) != len(audited):
    sys.exit(f"ERROR: Parsed {len(blocks)} Print Assumptions outputs, expected {len(audited)}")

closed_cnt = 0
stdlib_only_cnt = 0
stdlib_events_cnt = 0
unexpected = []
for thm, axs in zip(audited, blocks):
    if not axs:
        closed_cnt += 1
    elif axs <= STDLIB_4:
        if not thm.startswith("ApronGlueCompCertBridge."):
            unexpected.append({"theorem": thm, "axioms": sorted(axs)})
        else:
            stdlib_only_cnt += 1
    elif axs <= (STDLIB_4 | EVENTS_2):
        if not thm.startswith("ApronGlueCompCertBridge."):
            unexpected.append({"theorem": thm, "axioms": sorted(axs)})
        else:
            stdlib_events_cnt += 1
    else:
        unexpected.append({"theorem": thm, "axioms": sorted(axs)})

if unexpected:
    sys.exit(f"ERROR: Unexpected axioms: {unexpected}")

out_path.write_text(json.dumps({
    "theorems_total": len(declared_theorems),
    "lemmas_total": sum(lemmas_by_file.values()),
    "proved_statements_total": len(declared_theorems) + sum(lemmas_by_file.values()),
    "lines_total": sum(lines_by_file.values()),
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "lines_by_file": lines_by_file,
    "closed_under_global_context": closed_cnt,
    "stdlib_4_axioms_only": stdlib_only_cnt,
    "stdlib_4_plus_compcert_events": stdlib_events_cnt,
    "unexpected_axioms": unexpected,
}) + "\n", encoding="utf-8", newline="\n")
print(f"  Verified: {len(declared_theorems)} theorems audited "
      f"({closed_cnt} closed, {stdlib_only_cnt} Stdlib-4 bridge, {stdlib_events_cnt} Stdlib-4+Events bridge, 0 unexpected).")
PY

CURRENT_GATE=4
echo "[4/6] Extraction hygiene and byte-identical parity with committed extracted/..."
python3 - "$BUILD_DIR/default" "$EXTRACT_JSON" <<'PY'
import hashlib, json, pathlib, re, sys

gen_dir = pathlib.Path(sys.argv[1])
out_path = pathlib.Path(sys.argv[2])
comm_dir = pathlib.Path("extracted")

stats = {}
for fname in ("apron_glue_core_rocq.ml", "apron_glue_core_rocq.mli"):
    gen = gen_dir / fname
    comm = comm_dir / fname
    if not gen.is_file():
        sys.exit(f"ERROR: Freshly extracted file missing: {gen}")
    if not comm.is_file():
        sys.exit(f"ERROR: Committed extracted file missing: {comm}")
    gb = gen.read_bytes()
    cb = comm.read_bytes()
    if gb != cb:
        sys.exit(f"ERROR: Committed {comm} differs from fresh extraction {gen}")
    text = cb.decode("utf-8")
    for pat in (r"Obj\.magic", r"assert false", r"==", r"\bref\b", r":=", r"Float\."):
        if re.search(pat, text):
            sys.exit(f"ERROR: Forbidden pattern {pat!r} found in {comm}")
    stats[fname] = {
        "lines": len(text.splitlines()),
        "bytes": len(cb),
        "sha256": hashlib.sha256(cb).hexdigest(),
    }

out_path.write_text(json.dumps(stats) + "\n", encoding="utf-8", newline="\n")
print("  Verified: extracted/ matches fresh build byte-for-byte; 0 Obj.magic / assert false / == / ref / Float.")
PY

CURRENT_GATE=5
echo "[5/6] Compiling extracted OCaml against zarith_shim.ml and running smoke test..."
cp -f zarith_shim.ml extracted/apron_glue_core_rocq.ml extracted/apron_glue_core_rocq.mli "$TMP_COMPILE/"
cat > "$TMP_COMPILE/smoke.ml" <<'ML'
let z = Z.of_int
let z_str = Z.of_string
let z_equal = Z.equal
open Apron_glue_core_rocq

let () =
  let cfg = api_apron_default_cfg in
  let u32 = api_apron_mk_range (z 32) false false in
  let u64 = api_apron_mk_range (z 64) false false in
  let s64 = api_apron_mk_range (z 64) true false in
  let u8 = api_apron_mk_range (z 8) false false in
  let rbool = api_apron_mk_range (z 1) false true in
  let vr x = if z_equal x (z 1) then Some u32 else None in
  let st0 = api_apron_box_top [z 1] in
  let st1 =
    match api_apron_assign cfg vr (fun _ -> None) (LVVar (z 1, u32)) (LBSet [z 1]) (CEConst (z_str "4294967295", u32)) st0 with
    | Value s -> s
    | Bottom -> failwith "init assign failed"
  in
  (* 1. DEF-APRON-01: (unsigned long long)(a + 1u) == 0 *)
  let e_cast = CECast (CTInt u64, CEBinop (CBPlus, CELval (LVVar (z 1, u32)), CEConst (z 1, u32), u32)) in
  (match api_apron_translate_expr cfg vr (api_apron_box_bound st1) (fun _ -> None) e_cast with
   | Some te ->
     (match api_apron_box_bound st1 te with
      | AItv (Some lo, Some hi) when z_equal lo (z 0) && z_equal hi (z 0) -> ()
      | _ -> failwith "DEF-APRON-01 cast widening smoke failed")
   | None -> failwith "DEF-APRON-01 translate returned None");
  (* 2. DEF-APRON-01b: (long long)(-u) == 4294967295 *)
  let st_u =
    match api_apron_assign cfg vr (fun _ -> None) (LVVar (z 1, u32)) (LBSet [z 1]) (CEConst (z 1, u32)) st0 with
    | Value s -> s
    | Bottom -> failwith "u init failed"
  in
  let e_neg = CECast (CTInt s64, CEUnop (CUNeg, CELval (LVVar (z 1, u32)), u32)) in
  (match api_apron_translate_expr cfg vr (api_apron_box_bound st_u) (fun _ -> None) e_neg with
   | Some te ->
     (match api_apron_box_bound st_u te with
      | AItv (Some lo, Some hi) when z_equal lo (z_str "4294967295") && z_equal hi (z_str "4294967295") -> ()
      | _ -> failwith "DEF-APRON-01b neg cast smoke failed")
   | None -> failwith "DEF-APRON-01b translate returned None");
  (* 3. DEF-APRON-02: start_call coerces f(-u) to 4294967295 *)
  let call_arg = { ca_formal = z 2; ca_formal_range = u32; ca_concrete = CEUnop (CUNeg, CELval (LVVar (z 1, u32)), u32) } in
  (match api_apron_start_call cfg vr (fun _ -> None) [call_arg] st_u with
   | Value s_call ->
     (match api_apron_box_bound s_call (ATVar (z 2)) with
      | AItv (Some lo, Some hi) when z_equal lo (z_str "4294967295") && z_equal hi (z_str "4294967295") -> ()
      | _ -> failwith "DEF-APRON-02 start_call smoke failed")
   | Bottom -> failwith "DEF-APRON-02 start_call returned Bottom");
  (* 4. DEF-APRON-03: truncate_interval does not clamp under unsigned wraparound *)
  (match api_apron_truncate_interval cfg u8 (AItv (Some (z 250), Some (z 260))) with
   | AItv (Some lo, Some hi) when z_equal lo (z 250) && z_equal hi (z 260) -> ()
   | _ -> failwith "DEF-APRON-03 truncate_interval smoke failed");
  (* 5. DEF-APRON-04: reduce_itv returns Bottom cleanly on disjoint intervals *)
  let cval_even = { min = Some (z 0); max = Some (z 2); rem = z 0; modu = z 2 } in
  let apron_one = { min = Some (z 1); max = Some (z 1); rem = z 0; modu = z 1 } in
  (match api_apron_reduce_itv cval_even (Some apron_one) with
   | Bottom -> ()
   | Value _ -> failwith "DEF-APRON-04 reduce_itv smoke failed");
  (* 6. DEF-APRON-05: mismatched env is_included, enter_scope dedup, total compare *)
  if not (api_apron_is_included st1 (api_apron_box_top [])) then
    failwith "DEF-APRON-05 env mismatch is_included failed";
  let st_re = api_apron_enter_scope [z 1] st1 in
  if List.length (api_apron_box_env st_re) <> 1 then
    failwith "DEF-APRON-05 enter_scope dedup failed";
  let c12 = api_apron_box_compare st1 st_u in
  let c21 = api_apron_box_compare st_u st1 in
  if c12 <> -c21 then failwith "DEF-APRON-05 compare antisymmetry failed";
  (* 7. _Bool normalization and Locations_product checked size *)
  if not (z_equal (api_apron_c99_wrap rbool (z 2)) (z 1)) then
    failwith "bool wrap smoke failed";
  let l1 = { sl_base = Some (z 1); sl_offset = { min = None; max = None; rem = z 0; modu = z 1 }; sl_size = ZVal (z 32); sl_volatile = false } in
  let l2 = { sl_base = Some (z 1); sl_offset = { min = None; max = None; rem = z 0; modu = z 1 }; sl_size = ZVal (z 64); sl_volatile = true } in
  (match api_loc_prod_size_checked (l1, l2) with
   | Bottom -> ()
   | Value _ -> failwith "loc_prod_size_checked smoke failed");
  if api_loc_prod_is_volatile (l1, l2) then failwith "loc_prod_is_volatile smoke failed";
  print_endline "  Smoke test passed: all Apron glue, Locations_product, and Context_product checks OK."
ML
(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml
  ocamlfind ocamlopt -package zarith -c apron_glue_core_rocq.mli
  ocamlfind ocamlopt -package zarith -c apron_glue_core_rocq.ml
  ocamlfind ocamlopt -package zarith -linkpkg zarith_shim.cmx apron_glue_core_rocq.cmx smoke.ml -o smoke
  ./smoke
)

CURRENT_GATE=6
echo "[6/6] Checking NegativeWitnesses metadata and writing rocq_report.json..."
python3 - "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" "$DIFF_REPORT" "$BUILD_SECONDS" <<'PY'
import json, pathlib, re, subprocess, sys

holes = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
assump = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
extract = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
diff_path = pathlib.Path(sys.argv[4])
build_seconds = float(sys.argv[5])

nw_text = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witnesses = []
for m in re.finditer(
    r"WITNESS\s+stem=(\S+)\s+class=(\S+)\s+file=(\S+)\s+lines=(\S+)\s+diff=(\S+)",
    nw_text,
):
    stem, cls, ufile, lines, diff_id = m.groups()
    if f"Theorem refute_{stem}" not in nw_text:
        sys.exit(f"ERROR: Missing Theorem refute_{stem} in NegativeWitnesses.v")
    if f"Theorem fixed_{stem}_satisfies_spec" not in nw_text:
        sys.exit(f"ERROR: Missing Theorem fixed_{stem}_satisfies_spec in NegativeWitnesses.v")
    witnesses.append({
        "stem": stem, "class": cls, "file": ufile, "lines": lines, "diff": diff_id
    })

notes = []
if diff_path.is_file():
    diff = json.loads(diff_path.read_text(encoding="utf-8"))
    by_id = {b["bug_id"]: b for b in diff.get("known_bugs", [])}
    for w in witnesses:
        if w["class"] == "bug":
            entry = by_id.get(w["diff"])
            if entry is None:
                notes.append(f"diff_report missing bug_id {w['diff']}")
            elif not entry.get("reproduced_live"):
                sys.exit(f"ERROR: bug witness {w['diff']} not reproduced_live in diff_report.json")
else:
    notes.append("diff_report.json not yet generated")

rocq_ver = subprocess.check_output(["coqc", "--version"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "status": "passed",
    "gates_passed": 6,
    "gates_total": 6,
    "build_seconds": build_seconds,
    "admitted_count": holes["admitted_count"],
    "zarith_shim_sha256": holes["zarith_shim_sha256"],
    "theorems_total": assump["theorems_total"],
    "lemmas_total": assump["lemmas_total"],
    "proved_statements_total": assump["proved_statements_total"],
    "lines_total": assump["lines_total"],
    "theorems_by_file": assump["theorems_by_file"],
    "lemmas_by_file": assump["lemmas_by_file"],
    "lines_by_file": assump["lines_by_file"],
    "axiom_audit": {
        "closed_under_global_context": assump["closed_under_global_context"],
        "stdlib_4_axioms_only": assump["stdlib_4_axioms_only"],
        "stdlib_4_plus_compcert_events": assump["stdlib_4_plus_compcert_events"],
        "unexpected_axioms": assump["unexpected_axioms"],
    },
    "extraction": extract,
    "negative_witnesses": witnesses,
    "notes": notes,
}
pathlib.Path("rocq_report.json").write_text(
    json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n"
)
print(f"  Wrote rocq_report.json ({len(witnesses)} witnesses, {len(notes)} notes). ALL 6/6 GATES PASSED.")
PY
