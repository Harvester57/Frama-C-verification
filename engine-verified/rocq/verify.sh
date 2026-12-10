#!/usr/bin/env bash
# Offline verification of engine-verified (Rocq 9.2, Track B): Frama-C 34.0~beta
# Eva interpreter core (Alarmset, expression evaluation, statement transfer,
# fixpoint engine) proved against upstream CompCert 3.18 Clight, composed on
# IvalVerified, FvalVerified, OffsetmapVerified, CvalueVerified and
# ModelVerified.  Six gates; any failure exits non-zero and leaves a
# rocq_report.json with "status": "failed".  The source tree is only written
# in rocq_report.json (gate 6); extracted/ is compared, never rewritten.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"
DIFF_REPORT="${ENGINE_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  EngineTypes.v
  AlarmsetSpec.v
  EvalExprs.v
  TransferStmt.v
  EngineApi.v
  ClightBridge.v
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

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR"; do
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

# Every .v file of the directory must be listed (nothing escapes the audit).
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
  "$WORK_DIR/model" "$WORK_DIR/engine"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/engine/"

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
# Parameters of upstream CompCert itself (compcert.common.Events): the
# semantics of external functions and of inline assembly, on which
# ClightBigstep.exec_stmt depends.
UPSTREAM_COMPCERT_PARAMETERS = {
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
}
# Highest class allowed per file: "closed" < "reals" < "reals_compcert".
#   closed          Closed under the global context
#   reals           only the 4 standard Stdlib.Reals axioms (theorems over
#                   Clight.eval_expr / CompCert floats / Mem.load)
#   reals_compcert  those plus only the 2 CompCert parameters (theorems over
#                   ClightBigstep.exec_stmt)
FILE_MAX_CLASS = {
    "EngineTypes": "closed",
    "AlarmsetSpec": "closed",
    "NegativeWitnesses": "closed",
    "EvalExprs": "reals",
    "TransferStmt": "reals_compcert",
    "EngineApi": "reals_compcert",
    "ClightBridge": "reals_compcert",
}
RANK = {"closed": 0, "reals": 1, "reals_compcert": 2}
for fname in rocq_files:
    if fname != "Extract.v" and fname[:-2] not in FILE_MAX_CLASS:
        sys.exit(f"ERROR: no assumption class declared for {fname}")

# Parse the Print Assumptions outputs, in order.  Inside an "Axioms:" block
# every non-indented line must start with an axiom name (its type may
# continue on indented lines); anything else ends the block only if it is a
# known dune / Rocq message header, and is an error otherwise.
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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every engine file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters "
    "(exec_stmt theorems), 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extraction: zero Obj.magic / assert false / == / mutable refs, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name engine_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce engine_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/engine_core_rocq.ml"),
    (sys.argv[3], "extracted/engine_core_rocq.mli"),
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
        # Pruning stubs of the float inductive and legacy ldexp/Q conversions must not occur.
        if "(fun _ _ _ _ _ -> Float_shim.f_nan)" in text or "(fun _ _ _ -> Float_shim.f_nan)" in text:
            sys.exit(f"ERROR: Found a float pruning stub in {dst_s}")
        if "Stdlib.ldexp" in text or "Q.to_float" in text or "Q.of_bigint" in text:
            sys.exit(f"ERROR: Found forbidden Stdlib.ldexp / Q.* float conversion in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh extraction byte-identical "
      "to extracted/engine_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + Float shim + extracted OCaml + ENGINE_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/engine_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/engine_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/engine_core_rocq.mli" EngineApi.v <<'PY'
import pathlib, re, sys

# api_* values of the sibling CvalueVerified.CvalApi that the extraction pulls
# in as dependencies of EngineApi.api_cv_range; they are not Engine_core
# operations and are not counted by api_exported_ops.
SIBLING_API_DEPENDENCIES = ["api_iv_inject_range", "api_cv_inject_ival"]

# The ENGINE_CORE interface: every api_* definition of EngineApi.v.
ENGINE_CORE = """
api_menv api_actx api_sanitize api_cv_range
api_init_temps api_init_mem api_init_state api_state_bottom api_state_top
api_transfer_stmt api_analyze api_transfer_set api_transfer_assign api_transfer_if
api_transfer_seq api_transfer_loop api_transfer_return api_fixpoint_loop
api_st_join api_st_widen api_st_narrow api_st_is_included
api_out_join api_out_bottom api_out_top
api_eval_expr api_eval_lvalue api_eval_cast api_reduce_by_cond
api_as_none api_as_all api_as_is_empty api_as_only_true api_as_singleton api_as_set
api_as_union api_as_inter api_as_combine api_as_is_included
api_as_status_join api_as_status_narrow api_as_status_narrow_total api_as_status_is_included
api_as_find api_alarm_key
api_out_normal api_out_break api_out_continue api_out_return api_out_alarms
api_state_is_bottom api_state_temp api_state_alarms api_state_mem_find
api_obs_cval api_obs_temp api_obs_cell
api_alarm_list api_alarm_is_all_but api_alarm_key_site api_alarm_key_kind
api_state_is_top api_mem_is_bottom api_mem_is_top
api_exported_ops
""".split()

SMOKE = r"""
(* Engine_core_rocq defines its own modules Z, Int, Int64, Float, ...: alias
   Zarith before opening it. *)
module BigZ = Z

open Engine_core_rocq

let z = BigZ.of_int
let i32 n = MEint (z n, MI32)
let tmp id = MEtemp (z id, MI32)
let var id base bits =
  { av_id = z id; av_base = z base; av_size = z bits; av_global = false; av_read_only = false }
let cfg hints wfuel nfuel vars =
  { ac_hints = List.map z hints; ac_wfuel = z wfuel; ac_nfuel = z nfuel; ac_vars = vars }
let itemp id lo hi = { tp_id = z id; tp_signed = true; tp_lo = z lo; tp_hi = z hi }

let is_int_range (o : api_obs) lo hi =
  o.ob_kind = VKInt && o.ob_lo = Some (z lo) && o.ob_hi = Some (z hi) && o.ob_init
let no_alarm a =
  api_as_is_empty a && api_as_only_true a && api_alarm_list a = [] && not (api_alarm_is_all_but a)
let check name b = if not b then (Printf.printf "SMOKE FAILURE: %s\n" name; exit 1)

let () =
  (* Operation count: every api_* value of the interface but api_exported_ops. *)
  let n = BigZ.to_int api_exported_ops in
  check "api_exported_ops" (n = __API_VALS__ - 1);

  (* 1. Temporary assignment t = 7: interval [7,7], no alarm. *)
  let c0 = cfg [] 8 2 [] in
  let o = api_analyze c0 (MSset (z 1, i32 7)) (api_init_state c0 [] []) in
  check "t = 7 value" (is_int_range (api_obs_temp (api_out_normal o) (z 1)) 7 7);
  check "t = 7 alarms" (no_alarm (api_out_alarms o));

  (* 2. Memory assignment v = 7 (int v: variable 5, base 1, 32 bits); t = v. *)
  let c = cfg [] 8 2 [ var 5 1 32; var 6 2 64 ] in
  let st = api_init_state c [] [] in
  let v = MEvar (z 5, MI32) in
  let o = api_analyze c (MSseq (MSassign (v, i32 7), MSset (z 4, v))) st in
  check "v = 7 cell" (is_int_range (api_obs_cell c (api_out_normal o) (z 1) (z 0) (z 32) true) 7 7);
  check "v = 7; t = v" (is_int_range (api_obs_temp (api_out_normal o) (z 4)) 7 7);
  check "v = 7 alarms" (no_alarm (api_out_alarms o));
  check "v = 7 state" (not (api_state_is_bottom (api_out_normal o)) && not (api_mem_is_top (api_out_normal o)));

  (* 3. Out-of-bounds write through (int* )((unsigned char* )&v + 4):
        MemoryAccess alarm with status Unknown at the site of the statement. *)
  let oob =
    MEderef
      ( MEcast
          ( MEbinop
              ( MBadd, MEcast (MEaddrof (v, MPtr MI32), MPtr MU8), i32 4, MPtr MU8 ),
            MPtr MI32 ),
        MI32 )
  in
  let o = api_analyze c (MSassign (oob, i32 7)) st in
  let al = api_out_alarms o in
  check "oob write alarm status" (api_as_find (api_alarm_key AKMemoryAccess (z 1)) al = STUnknown);
  check "oob write alarm list"
    (List.exists
       (fun (k, s) ->
         s = STUnknown && BigZ.equal (api_alarm_key_kind k) (z 4) && BigZ.equal (api_alarm_key_site k) (z 1))
       (api_alarm_list al));
  check "oob write not empty" (not (api_as_is_empty al) && not (api_as_only_true al));

  (* 4. Out-of-bounds read: MemoryAccess Unknown as well. *)
  let o = api_analyze c (MSset (z 4, oob)) st in
  check "oob read alarm" (api_as_find (api_alarm_key AKMemoryAccess (z 1)) (api_out_alarms o) = STUnknown);

  (* 5. r = 100 / d with d in [-1,1]: DivisionByZero Unknown, r in [-100,100];
        with d in [1,4]: no alarm, r in [25,100]. *)
  let div = MSset (z 3, MEbinop (MBdiv, i32 100, tmp 2, MI32)) in
  let o = api_analyze c0 div (api_init_state c0 [ itemp 2 (-1) 1 ] []) in
  check "div alarm" (api_as_find (api_alarm_key AKDivisionByZero (z 1)) (api_out_alarms o) = STUnknown);
  check "div value" (is_int_range (api_obs_temp (api_out_normal o) (z 3)) (-100) 100);
  let o = api_analyze c0 div (api_init_state c0 [ itemp 2 1 4 ] []) in
  check "div no alarm" (no_alarm (api_out_alarms o));
  check "div value 2" (is_int_range (api_obs_temp (api_out_normal o) (z 3)) 25 100);

  (* 6. i = 0; while (i < 10) i = i + 1;  exit value [10,10] with narrowing. *)
  let loop =
    MSseq
      ( MSset (z 1, i32 0),
        MSwhile (MEbinop (MBlt, tmp 1, i32 10, MI32), MSset (z 1, MEbinop (MBadd, tmp 1, i32 1, MI32))) )
  in
  let o = api_analyze c0 loop (api_init_state c0 [] []) in
  check "loop exit value" (is_int_range (api_obs_temp (api_out_normal o) (z 1)) 10 10);
  check "loop alarms" (no_alarm (api_out_alarms o));

  (* 7. Guard reduction: x in [0,10], x < 5. *)
  let stx = api_init_state c0 [ itemp 2 0 10 ] [] in
  let cond = MEbinop (MBlt, tmp 2, i32 5, MI32) in
  check "reduce true" (is_int_range (api_obs_temp (api_reduce_by_cond c0 true cond stx) (z 2)) 0 4);
  check "reduce false" (is_int_range (api_obs_temp (api_reduce_by_cond c0 false cond stx) (z 2)) 5 10);

  (* 8. NegativeWitnesses, bug_alarmset_combine_noncanonical: the verified
        combine returns the canonical empty set on the witness. *)
  let k = api_alarm_key AKDivisionByZero (z 3) in
  check "witness key" (BigZ.equal k (z 48));
  let r = api_as_combine (api_as_set k STTrue api_as_all) api_as_none in
  check "combine witness" (r = ASJust [] && api_as_is_empty r && api_as_find k r = STTrue);
  (* precond_alarmset_combine_inconsistent: total, Unknown for the alarm. *)
  let r = api_as_combine (api_as_set k STFalse api_as_none) (api_as_set k STTrue api_as_all) in
  check "combine total" (r = ASJust [ (k, STUnknown) ] && not (api_alarm_is_all_but r));

  (* 9. Bit-exact IEEE-754 binary64 & binary32 float constants via
        Bits.bits_of_b64/b32 + flt64/32_of_bits (subnormals, normals, +/-0,
        +/-inf, NaN, max finite). *)
  let st0 = api_init_state c0 [] [] in
  let z_u64 (x : int64) : BigZ.t =
    if Stdlib.Int64.compare x 0L >= 0 then BigZ.of_int64 x
    else BigZ.add (BigZ.of_int64 x) (BigZ.shift_left BigZ.one 64)
  in
  let z_u32 (x : int32) : BigZ.t =
    if Stdlib.Int32.compare x 0l >= 0 then BigZ.of_int32 x
    else BigZ.add (BigZ.of_int32 x) (BigZ.shift_left BigZ.one 32)
  in
  let check_f64_const name (bits : int64) (expect_nan : bool) =
    let cv, al = api_eval_expr c0 (z 1) (MEfloat (z_u64 bits, MF64)) st0 in
    check (name ^ " no alarm") (no_alarm al);
    match cv with
    | CVMap [ (_, IFloat64 FNaN) ] -> check (name ^ " nan") expect_nan
    | CVMap [ (_, IFloat64 (FItv (lo, hi, hn))) ] ->
        check (name ^ " bits")
          ((not expect_nan)
           && (not hn)
           && Stdlib.Int64.bits_of_float lo = bits
           && Stdlib.Int64.bits_of_float hi = bits)
    | _ -> check (name ^ " f64 shape") false
  in
  let check_f32_const name (bits : int32) (expect_nan : bool) =
    let cv, al = api_eval_expr c0 (z 1) (MEfloat (z_u32 bits, MF32)) st0 in
    check (name ^ " no alarm") (no_alarm al);
    match cv with
    | CVMap [ (_, IFloat32 FNaN) ] -> check (name ^ " nan") expect_nan
    | CVMap [ (_, IFloat32 (FItv (lo, hi, hn))) ] ->
        check (name ^ " bits")
          ((not expect_nan)
           && (not hn)
           && Stdlib.Int32.bits_of_float lo = bits
           && Stdlib.Int32.bits_of_float hi = bits)
    | _ -> check (name ^ " f32 shape") false
  in
  check_f64_const "f64 +0.0" 0x0000000000000000L false;
  check_f64_const "f64 -0.0" 0x8000000000000000L false;
  check_f64_const "f64 min_sub" 0x0000000000000001L false;
  check_f64_const "f64 -min_sub" 0x8000000000000001L false;
  check_f64_const "f64 max_sub" 0x000fffffffffffffL false;
  check_f64_const "f64 min_norm" 0x0010000000000000L false;
  check_f64_const "f64 1.5" (Stdlib.Int64.bits_of_float 1.5) false;
  check_f64_const "f64 -3.25" (Stdlib.Int64.bits_of_float (-3.25)) false;
  check_f64_const "f64 max_fin" 0x7fefffffffffffffL false;
  check_f64_const "f64 -max_fin" 0xffefffffffffffffL false;
  check_f64_const "f64 +inf" 0x7ff0000000000000L false;
  check_f64_const "f64 -inf" 0xfff0000000000000L false;
  check_f64_const "f64 qNaN" 0x7ff8000000000000L true;
  check_f32_const "f32 +0.0" 0x00000000l false;
  check_f32_const "f32 -0.0" 0x80000000l false;
  check_f32_const "f32 min_sub" 0x00000001l false;
  check_f32_const "f32 -min_sub" 0x80000001l false;
  check_f32_const "f32 max_sub" 0x007fffffl false;
  check_f32_const "f32 min_norm" 0x00800000l false;
  check_f32_const "f32 1.5" (Stdlib.Int32.bits_of_float 1.5) false;
  check_f32_const "f32 -3.25" (Stdlib.Int32.bits_of_float (-3.25)) false;
  check_f32_const "f32 max_fin" 0x7f7fffffl false;
  check_f32_const "f32 -max_fin" 0xff7fffffl false;
  check_f32_const "f32 +inf" 0x7f800000l false;
  check_f32_const "f32 -inf" 0xff800000l false;
  check_f32_const "f32 qNaN" 0x7fc00000l true;

  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  print_endline "OCaml ENGINE_CORE interface + smoke checks passed."
"""

sig_names = ENGINE_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in ENGINE_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
expected_mli = set(sig_names) | set(SIBLING_API_DEPENDENCIES)
if set(sig_names) & set(SIBLING_API_DEPENDENCIES):
    sys.exit("ERROR: a sibling api_* dependency is listed in ENGINE_CORE")
if expected_mli != set(mli_names):
    sys.exit(
        "ERROR: ENGINE_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - expected_mli)}, "
        f"extra {sorted(expected_mli - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of EngineApi.v differ from ENGINE_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
code = SMOKE.replace("__API_VALS__", str(len(sig_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  ENGINE_CORE declares {len(sig_names)} api_* values (= EngineApi.v = extracted interface "
      f"minus {len(SIBLING_API_DEPENDENCIES)} CvalApi dependencies).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml engine_core_rocq.mli engine_core_rocq.ml sig_check.ml \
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
    "extracted/engine_core_rocq.ml",
    "extracted/engine_core_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())
if total_theorems != assump["assumptions_checked"]:
    sys.exit("ERROR: theorem count differs from the number of audited theorems")

# ---- Negative witnesses against diff_report.json -------------------------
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
    if e.get("engine_core_sound") is not True or e.get("reproduced_live") is not True:
        sys.exit(f"ERROR: {e['bug_id']}: not reproduced live or Engine_core not sound in diff_report.json")
precond_ids = [e["bug_id"] for e in diff.get("documented_preconditions", [])]

# Defect ids: the WITNESS lines of NegativeWitnesses.v (inside its header
# comment).  Each refute_buggy_<stem>[_variant] / fixed_<stem>[_variant]_satisfies_spec
# Theorem belongs to the id bug_<stem> with the longest matching stem.
nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witness_ids = re.findall(r"^\s*WITNESS\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M)
if len(witness_ids) != len(re.findall(r"^\s*WITNESS\b", nw_raw, re.M)):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")
ids = [w[0] for w in witness_ids]
if not ids or len(set(ids)) != len(ids) or not all(i.startswith("bug_") for i in ids):
    sys.exit(f"ERROR: missing, duplicate or misnamed WITNESS ids in NegativeWitnesses.v: {ids}")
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
closed = set(assump["classes"]["closed"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems not Closed under the global context: {not_closed}")

def owner(name, prefix, suffix):
    best = None
    for bid in ids:
        stem = prefix + bid[len("bug_"):]
        if name == stem + suffix or (name.startswith(stem + "_") and name.endswith(suffix)):
            if best is None or len(bid) > len(best):
                best = bid
    return best

details = {bid: {"diff_report_id": d, "refutations": [], "fixed_theorems": []}
           for bid, d in witness_ids}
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
    # A refutation must state the negation of a specification, and the fixed
    # theorem must not (comment-stripped statements).
    for t in d["refutations"]:
        st = re.search(r"^\s*Theorem\s+" + re.escape(t) + r"\s*:(.*?)^\s*Proof\.",
                       stripped["NegativeWitnesses.v"], re.M | re.S)
        if not st or not st.group(1).strip().startswith("~"):
            sys.exit(f"ERROR: {t} is not stated as the negation of a specification")

# Documented preconditions with a theorem: PRECONDITION lines; never defects.
precond_lines = re.findall(r"^\s*PRECONDITION\s+(\S+)\s+diff=(\S+)\s*$", nw_raw, re.M)
if len(precond_lines) != len(re.findall(r"^\s*PRECONDITION\b", nw_raw, re.M)):
    sys.exit("ERROR: malformed PRECONDITION line in NegativeWitnesses.v")
precond_details = {}
for pid, d in precond_lines:
    if pid != d or pid not in precond_ids or not pid.startswith("precond_"):
        sys.exit(f"ERROR: PRECONDITION {pid} is not a documented_preconditions id of diff_report.json")
    thms = [t for t in nw_thms if t.startswith(pid + "_")]
    if not thms:
        sys.exit(f"ERROR: PRECONDITION {pid} has no {pid}_* Theorem")
    precond_details[pid] = {"diff_report_id": d, "theorems": thms}
stray = [t for t in nw_thms if t.startswith("precond_") and
         not any(t.startswith(pid + "_") for pid in precond_details)]
if stray:
    sys.exit(f"ERROR: precond_* theorems without PRECONDITION line: {stray}")

# ---- Clight bridge facts -------------------------------------------------
def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
eval_expr_theorems = []
for fname in rocq_files:
    for name, st in statements(fname):
        if re.search(r"\bexec_stmt\b", st):
            exec_stmt_theorems.append(fname[:-2] + "." + name)
        if re.search(r"\beval_expr\b|\beval_lvalue\b", st):
            eval_expr_theorems.append(fname[:-2] + "." + name)

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
engine_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./engine/') and log_lines[i + 1].startswith("Warning:")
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
    "engine_build_warning_count": engine_warnings,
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
    "negative_witness_details": details,
    "precondition_witnesses": precond_details,
    "diff_report": {
        "status": diff["status"],
        "frama_c_version": diff.get("frama_c_version"),
        "known_bug_ids": sorted(known_ids),
        "documented_precondition_ids": sorted(precond_ids),
    },
    "clight_bridge": {
        "mode": "upstream_coq_compcert_3_18_clight_bigstep",
        "upstream_reference": "coq-compcert 3.18 (compcert.cfrontend.Clight, ClightBigstep, Cop, Ctypes; "
                              "compcert.common.Memory, Values, Events, Globalenvs; compcert.lib.Integers, Floats)",
        "bridge_theorem_count": theorems_by_file["ClightBridge.v"],
        "bridge_lemma_count": lemmas_by_file["ClightBridge.v"],
        "exec_stmt_theorems": exec_stmt_theorems,
        "eval_expr_theorem_count": len(eval_expr_theorems),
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
        "extracted/engine_core_rocq.ml",
        "extracted/engine_core_rocq.mli",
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
