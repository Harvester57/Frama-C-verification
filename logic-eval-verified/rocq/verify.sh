#!/usr/bin/env bash
# Offline verification of logic-eval-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva ACSL logic evaluation (terms, predicates, memory predicates,
# backward reduction, annotation and contract transfer) proved against
# upstream CompCert 3.18 Clight, composed on IvalVerified, FvalVerified,
# OffsetmapVerified, CvalueVerified and ModelVerified.  Six gates; any
# failure exits non-zero and leaves a rocq_report.json with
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
DIFF_REPORT="${LOGIC_EVAL_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  LogicTypes.v
  MemPredicates.v
  EvalTerms.v
  SpecTransfer.v
  UpstreamModels.v
  LogicEvalApi.v
  LogicCompCertBridge.v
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

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes and declarations (comment-stripped), encoding, solver caches, shim..."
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
outputs = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o"))
    or p.name == "_build"
)
for o in outputs:
    hits.append(f"{o}: build output in the source tree")

SHIMS = ("zarith_shim.ml",)
shim_sha = {}
for name in SHIMS:
    mine = pathlib.Path(name)
    ref = fval_dir / name
    if not mine.is_file() or not ref.is_file():
        hits.append(f"{name} or {ref} is missing")
    elif mine.read_bytes() != ref.read_bytes():
        hits.append(f"{name} is not byte-identical to {ref}")
    else:
        shim_sha[name] = hashlib.sha256(mine.read_bytes()).hexdigest()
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
    }) + chr(10),
    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      "(ASCII, LF, no tabs, no solver cache, no build output); zarith_shim.ml "
      "byte-identical to fval-verified.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" \
  "$WORK_DIR/model" "$WORK_DIR/logiceval"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/logiceval/"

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
CACHE_FILES="$(find . "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR" \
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
    "LogicTypes": "closed",
    "MemPredicates": "closed",
    "EvalTerms": "closed",
    "SpecTransfer": "closed",
    "UpstreamModels": "closed",
    "LogicEvalApi": "closed",
    "NegativeWitnesses": "closed",
    "LogicCompCertBridge": "reals_compcert",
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
                   if not t.startswith("LogicCompCertBridge.")]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every logic-evaluation file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "no CompCert parameter outside LogicCompCertBridge.v, 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extraction: zero Obj.magic / assert false / == / mutable refs, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name logic_eval_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce logic_eval_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/logic_eval_core_rocq.ml"),
    (sys.argv[3], "extracted/logic_eval_core_rocq.mli"),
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
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
extras = sorted(p.name for p in pathlib.Path("extracted").iterdir()
                if p.name not in ("logic_eval_core_rocq.ml", "logic_eval_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh "
      "extraction byte-identical to extracted/logic_eval_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling the Zarith shim + extracted OCaml + LOGIC_EVAL_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/logic_eval_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/logic_eval_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/logic_eval_core_rocq.mli" LogicEvalApi.v <<'PY'
import pathlib, re, sys

LOGIC_EVAL_CORE = """
api_itv_single api_itv_range api_itv_mem api_itv_bounds
api_aval_int api_aval_ptr api_cell_val api_cell_uninit
api_state_empty api_state_set api_state_find api_base_valid
api_base_invalid api_env_make api_env_here api_cenv_make
api_etype api_eval_term api_eval_pred api_eval_term_upstream
api_eval_pred_upstream api_concrete_term api_concrete_pred api_valid
api_separated api_initialized api_concrete_valid api_concrete_separated
api_reduce api_annot api_locs_zone api_in_zone
api_call api_complete api_disjoint api_reduce_nexists
api_reduce_nexists_upstream api_bottom_to_option api_reduce_aligned api_reduce_aligned_upstream
api_set_make api_subset api_subset_upstream api_comprehension
api_comprehension_upstream api_set_separated api_reduce_not_initialized api_reduce_not_initialized_upstream
api_cast_bool api_cast_bool_upstream api_int_only_res_type api_block_length_etype
api_block_length_etype_upstream api_cast_f2i api_cast_f2i_upstream api_narrow_by_real
api_narrow_by_real_upstream api_num_add_int api_valid_const api_valid_const_upstream
api_valid_at api_valid_at_upstream api_behavior_clause api_behavior_clause_upstream
""".split()

SMOKE = r"""
module BigZ = Z

open Logic_eval_core_rocq

let z = BigZ.of_int
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  let single = api_itv_single in
  let range lo hi = api_itv_range (Some (z lo)) (Some (z hi)) in
  let mem = api_itv_mem in
  let env4 : model_env = fun _ -> api_base_valid (z 4) false in
  let env_dead : model_env = fun _ -> api_base_invalid in
  let cell i = api_cell_val (api_aval_int i) in
  let aenv i =
    let s = api_state_set (z 1) (z 0) (cell i) api_state_empty in
    api_env_make env4 s s []
  in
  let cmem v : cmem = fun b o -> if BigZ.equal b (z 1) && BigZ.equal o (z 0) then Some (VInt v) else None in
  let cenv v = api_cenv_make env4 (cmem v) (cmem v) [] in
  let x = TLoad (int_ty, TAddr (z 1, z 0)) in
  let cell_itv e = match api_state_find (z 1) (z 0) (api_env_here e) with Some (ACVal (AInt i)) -> Some i | _ -> None in

  (* 1. Intervals and concrete semantics *)
  check "singleton membership" (mem (z 7) (single (z 7)) && not (mem (z 8) (single (z 7))));
  check "range bounds" (api_itv_bounds (range 0 9) = (Some (z 0), Some (z 9)));
  check "division truncates" (api_concrete_term (cenv (z (-7))) (TBinop (BDiv, x, TConst (z 2))) = Some (VInt (z (-3))));
  check "modulo keeps the sign of the dividend"
    (api_concrete_term (cenv (z (-7))) (TBinop (BMod, x, TConst (z 2))) = Some (VInt (z (-1))));
  check "division by zero is undefined" (api_concrete_term (cenv (z 1)) (TBinop (BDiv, x, TConst (z 0))) = None);
  check "bnot is mathematical" (api_concrete_term (cenv (z 5)) (TUnop (UBNot, x)) = Some (VInt (z (-6))));
  check "cast to unsigned char wraps" (api_concrete_term (cenv (z 258)) (TCast (z 8, false, x)) = Some (VInt (z 2)));
  check "cast to signed char wraps" (api_concrete_term (cenv (z 200)) (TCast (z 8, true, x)) = Some (VInt (z (-56))));
  check "etype of a cast" (api_etype (TCast (z 8, false, x)) = LInt (z 8, false));

  (* 2. Abstract evaluation *)
  check "abstract addition"
    (match api_eval_term (aenv (range 0 9)) (TBinop (BAdd, x, TConst (z 1))) with
     | Some (AInt i) -> api_itv_bounds i = (Some (z 1), Some (z 10))
     | _ -> false);
  check "predicate true" (api_eval_pred (aenv (range 0 9)) (PRel (RLe, x, TConst (z 9))) = STrue);
  check "predicate false" (api_eval_pred (aenv (range 0 9)) (PRel (RGt, x, TConst (z 9))) = SFalse);
  check "predicate unknown" (api_eval_pred (aenv (range 0 9)) (PRel (RLe, x, TConst (z 5))) = SUnknown);
  check "concrete predicate" (api_concrete_pred (cenv (z 3)) (PRel (RLe, x, TConst (z 5))) = Some true);

  (* 3. Memory predicates *)
  let p0 = [ (z 1, single (z 0)) ] in
  check "valid cell" (api_valid env4 true (z 4) p0 (single (z 0)) (single (z 0)) = STrue);
  check "invalid past the end" (api_valid env4 true (z 4) p0 (single (z 1)) (single (z 1)) = SFalse);
  check "empty range is valid" (api_valid env_dead true (z 4) p0 (single (z 1)) (single (z 0)) = STrue);
  check "concrete valid" (api_concrete_valid env4 true (z 4) (z 1) (z 0) (z 0) (z 0));
  check "separated bases"
    (api_separated (z 4) p0 (single (z 0)) (single (z 0)) (z 4) [ (z 2, single (z 0)) ] (single (z 0)) (single (z 0)) = STrue);
  check "overlapping ranges"
    (api_separated (z 4) p0 (single (z 0)) (single (z 0)) (z 4) p0 (single (z 0)) (single (z 0)) = SFalse);
  check "concrete separated" (not (api_concrete_separated (z 4) (z 1) (z 0) (z 0) (z 0) (z 4) (z 1) (z 0) (z 0) (z 0)));
  check "initialized cell" (api_initialized (api_state_set (z 1) (z 0) (cell (single (z 0))) api_state_empty) p0 = STrue);
  check "uninitialized cell" (api_initialized (api_state_set (z 1) (z 0) api_cell_uninit api_state_empty) p0 = SFalse);

  (* 4. Reduction, annotations, contracts *)
  let x_le_5 = PRel (RLe, x, TConst (z 5)) in
  check "reduce narrows"
    (match api_reduce (aenv (range 0 9)) true x_le_5 with
     | Some e -> (match cell_itv e with Some i -> mem (z 5) i && not (mem (z 6) i) | None -> false)
     | None -> false);
  check "assert reduces"
    (match api_annot KAssert (aenv (range 0 9)) x_le_5 with
     | SUnknown, Some e -> (match cell_itv e with Some i -> not (mem (z 9) i) | None -> false)
     | _ -> false);
  check "check does not reduce"
    (match api_annot KCheck (aenv (range 0 9)) x_le_5 with
     | SUnknown, Some e -> (match cell_itv e with Some i -> mem (z 9) i | None -> false)
     | _ -> false);
  let bh_lo = { bh_assumes = x_le_5; bh_ensures = PTrue } in
  let bh_hi = { bh_assumes = PNot x_le_5; bh_ensures = PTrue } in
  check "complete behaviors" (api_complete (aenv (single (z 3))) [ bh_lo; bh_hi ] = STrue);
  check "disjoint behaviors" (api_disjoint (aenv (single (z 3))) [ bh_lo; bh_hi ] = STrue);
  check "assigns zone"
    (match api_locs_zone (aenv (range 0 9)) [ TAddr (z 1, z 0) ] with
     | Some zone -> api_in_zone zone (z 1) (z 0) && not (api_in_zone zone (z 2) (z 0))
     | None -> false);
  check "call forgets the assigned cell"
    (match api_call (aenv (single (z 3))) { ct_requires = PTrue; ct_assigns = [ TAddr (z 1, z 0) ]; ct_behaviors = [] } with
     | Some e -> (match cell_itv e with Some i -> mem (z 1000) i | None -> true)
     | None -> false);

  (* 5. Negative witnesses: upstream transcription against verified operation *)
  let uint = api_itv_range (Some (z 0)) (Some (BigZ.pred (BigZ.shift_left BigZ.one 32))) in
  let u = TLoad (LInt (z 32, false), TAddr (z 1, z 0)) in
  let bnot_neg = PRel (RLt, TUnop (UBNot, TBinop (BAdd, u, TConst (z 0))), TConst (z 0)) in
  check "bnot_unsigned_etype: upstream invalid" (api_eval_pred_upstream (aenv uint) bnot_neg = SFalse);
  check "bnot_unsigned_etype: fixed valid" (api_eval_pred (aenv uint) bnot_neg = STrue);
  let x_eq_1 = PRel (REq, x, TConst (z 1)) in
  let has e v = match cell_itv e with Some i -> mem (z v) i | None -> false in
  check "nexists_positive_reduce: upstream drops 0"
    (match api_reduce_nexists_upstream (aenv (range 0 1)) (z 0) (z 0) x_eq_1 with Some e -> not (has e 0) | None -> false);
  check "nexists_positive_reduce: fixed keeps 0"
    (match api_reduce_nexists (aenv (range 0 1)) (z 0) (z 0) x_eq_1 with Some e -> has e 0 | None -> false);
  check "not_aligned_reduce: upstream drops 1"
    (match api_reduce_aligned_upstream false (range 0 1) (z 4) with Some t -> not (mem (z 1) t) | None -> false);
  check "not_aligned_reduce: fixed keeps 1"
    (match api_reduce_aligned false (range 0 1) (z 4) with Some t -> mem (z 1) t | None -> false);
  let sing v = api_set_make (Some (single (z v))) (Some (single (z v))) false in
  let s_0_n = api_set_make (Some (range 0 5)) None true in
  let s_10_20 = api_set_make (Some (range 10 20)) (Some (range 10 20)) false in
  check "subset_maybe_empty: upstream invalid" (api_subset_upstream s_0_n s_10_20 = SFalse);
  check "subset_maybe_empty: fixed unknown" (api_subset s_0_n s_10_20 = SUnknown);
  check "not_initialized_aggregate: upstream bottom" (api_reduce_not_initialized_upstream [ FInit; FMaybe ] = None);
  check "not_initialized_aggregate: fixed keeps" (api_reduce_not_initialized [ FInit; FMaybe ] = Some [ FInit; FMaybe ]);
  check "bool_cast_noop: upstream keeps 2"
    (let r = api_cast_bool_upstream (z 8) false (single (z 2)) in mem (z 2) r && not (mem (z 1) r));
  check "bool_cast_noop: fixed gives 1" (mem (z 1) (api_cast_bool (z 8) false (single (z 2))));
  check "block_length_etype_crash: upstream has no result type"
    (api_int_only_res_type api_block_length_etype_upstream = None);
  check "block_length_etype_crash: fixed is integral" (api_int_only_res_type api_block_length_etype <> None);
  let big = api_itv_range (Some (z 0)) (Some (BigZ.of_string "3000000000")) in
  check "float_to_int_cast_range: upstream truncates silently"
    (match api_cast_f2i_upstream (z 32) big with Some t -> not (mem (BigZ.of_string "3000000000") t) | None -> false);
  check "float_to_int_cast_range: fixed reports" (api_cast_f2i (z 32) big = None);
  check "integer_var_real_narrow_crash: upstream aborts"
    (api_num_add_int (api_narrow_by_real_upstream (NInt (range 0 1))) (z 1) = None);
  check "integer_var_real_narrow_crash: fixed is total"
    (api_num_add_int (api_narrow_by_real (NInt (range 0 1))) (z 1) <> None);
  check "valid_const_empty: upstream invalid"
    (api_valid_const_upstream true env4 true (z 4) p0 (single (z 1)) (single (z 0)) = SFalse);
  check "valid_const_empty: fixed valid" (api_valid_const true env4 true (z 4) p0 (single (z 1)) (single (z 0)) = STrue);
  check "valid_label_ignored: upstream valid"
    (api_valid_at_upstream env4 env_dead true (z 4) p0 (single (z 0)) (single (z 0)) = STrue);
  check "valid_label_ignored: fixed invalid"
    (api_valid_at env4 env_dead true (z 4) p0 (single (z 0)) (single (z 0)) = SFalse);
  check "inactive_behavior_invalid: upstream invalid" (api_behavior_clause_upstream SUnknown SFalse = SFalse);
  check "inactive_behavior_invalid: fixed unknown" (api_behavior_clause SUnknown SFalse = SUnknown);
  check "comprehension_under_separated: upstream invalid"
    (api_set_separated (api_comprehension_upstream (sing 0)) (sing 0) = SFalse);
  check "comprehension_under_separated: fixed unknown"
    (api_set_separated (api_comprehension (sing 0)) (sing 0) = SUnknown);
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline "OCaml LOGIC_EVAL_CORE interface + smoke checks passed."
"""

sig_names = LOGIC_EVAL_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in LOGIC_EVAL_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: LOGIC_EVAL_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of LogicEvalApi.v differ from LOGIC_EVAL_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
code = SMOKE.replace("__API_VALS__", str(len(mli_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  LOGIC_EVAL_CORE declares {len(sig_names)} api_* values (= LogicEvalApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml logic_eval_core_rocq.mli logic_eval_core_rocq.ml sig_check.ml \
    -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Checking the negative-witness catalogue against diff_report.json and writing rocq_report.json..."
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
    sys.exit("ERROR: sig_check did not report the exported operations and a passed smoke test")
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
    "extracted/logic_eval_core_rocq.ml",
    "extracted/logic_eval_core_rocq.mli",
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
entries = re.findall(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
    nw_raw, re.M)
if len(entries) != len(re.findall(r"^\s*WITNESS\b", nw_raw, re.M)):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")
stems = [e[0] for e in entries]
if not stems or len(set(stems)) != len(stems):
    sys.exit(f"ERROR: missing or duplicate WITNESS stems in NegativeWitnesses.v: {stems}")
for stem, cls, _lines, _diff in entries:
    if cls not in CLASSES:
        sys.exit(f"ERROR: WITNESS {stem}: unknown class {cls}")

nw_text = stripped["NegativeWitnesses.v"]
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", nw_text, re.M)
closed = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems depend on a CompCert parameter: {not_closed}")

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

for stem, cls, _lines, _diff in entries:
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

diff_summary = {"present": False, "path": str(diff_path)}
confirmed_live = set()
notes = []
if diff_path.is_file():
    diff = json.loads(diff_path.read_text(encoding="utf-8"))
    for d_item in diff.get("live_defects", []):
        if isinstance(d_item, dict) and d_item.get("id") and d_item.get("reproduced_on_live_frama_c") is True:
            confirmed_live.add(d_item["id"])
    replayed = {
        w.get("id") for w in diff.get("part_e_extracted_core", {}).get("witness_replays", [])
        if isinstance(w, dict) and w.get("upstream_model_reproduces") is True
        and w.get("verified_function_fixed") is True
    }
    confirmed_live &= replayed
    if diff.get("status") != "passed":
        sys.exit("ERROR: diff_report.json does not have status passed")
    diff_summary = {
        "present": True,
        "path": str(diff_path),
        "status": diff.get("status"),
        "oracle_programs": diff.get("oracle_programs"),
        "confirmed_live_ids": sorted(confirmed_live),
    }
else:
    notes.append(f"differential report not found: {diff_path}")

witnesses = []
unbacked = []
for stem, cls, lines, diff_id in entries:
    d = details[stem]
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
for n_ in notes:
    print("  NOTE: " + n_)
if diff_path.is_file() and unbacked:
    sys.exit("ERROR: a witness classified as a live defect is not confirmed by diff_report.json")

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
eval_expr_theorems = []
for name, st in statements("LogicCompCertBridge.v"):
    if re.search(r"\bexec_stmt\b", st):
        exec_stmt_theorems.append("LogicCompCertBridge." + name)
    if re.search(r"\beval_expr\b|\beval_lvalue\b", st):
        eval_expr_theorems.append("LogicCompCertBridge." + name)
bridge_counts = assump["class_counts_by_file"].get(
    "LogicCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
stage_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./logiceval/') and log_lines[i + 1].startswith("Warning:")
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
    "logic_eval_build_warning_count": stage_warnings,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_compcert_parameters_core": assump["zero_compcert_parameters_core"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "shim_identical_to_fval": True,
    "floating_point_shims_extracted": False,
    "shim_sha256": holes["shim_sha256"],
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
    "negative_witness_classes": CLASSES,
    "negative_witness_count": len(witnesses),
    "negative_witness_ids_by_class": by_class,
    "negative_witnesses": witnesses,
    "diff_report": diff_summary,
    "notes": notes,
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_clight_bigstep",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Integers,Floats}, compcert.common.{Values,Memory}, "
                              "compcert.cfrontend.{Clight,ClightBigstep,Cop,Ctypes})",
        "bridge_theorem_count": theorems_by_file["LogicCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["LogicCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("LogicCompCertBridge.")],
        "theorems_naming_exec_stmt_in_statement": exec_stmt_theorems,
        "theorems_naming_eval_expr_in_statement_count": len(eval_expr_theorems),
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
        "extracted/logic_eval_core_rocq.ml",
        "extracted/logic_eval_core_rocq.mli",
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
echo "VERIFY PASSED: 6/6 gates."
