#!/usr/bin/env bash
# Offline verification of eval-transfer-verified (Rocq 9.2, Track B):
# EvalTransfer_core, the Valuation-cached forward evaluation, backward
# reduction, write-back and statement transfer (assign Copy/Assign, struct
# copy, switch, call) of Frama-C 34.0~beta Eva (engine/evaluation.ml,
# engine/transfer_stmt.ml), bridged to upstream CompCert 3.18 and composed on
# IvalVerified, FvalVerified, OffsetmapVerified, CvalueVerified,
# ModelVerified and EngineVerified.  Six gates; any failure exits non-zero and
# leaves a rocq_report.json with "status": "failed".  The source tree is only
# written in rocq_report.json (gate 6); extracted/ is compared, never
# rewritten.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"
ENGINE_ROCQ_DIR="${ENGINE_ROCQ_DIR:-../../engine-verified/rocq}"
DIFF_REPORT="${EVAL_TRANSFER_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  ValuationTypes.v
  ForwardEval.v
  BackwardEval.v
  TransferStmt.v
  EvalTransferApi.v
  EvalTransferCompCertBridge.v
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
  "$MODEL_ROCQ_DIR" "$ENGINE_ROCQ_DIR"; do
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
  "$WORK_DIR/model" "$WORK_DIR/engine" "$WORK_DIR/et"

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
copy_theory_no_extract "$ENGINE_ROCQ_DIR" "$WORK_DIR/engine"
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/et/"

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
  "$MODEL_ROCQ_DIR" "$ENGINE_ROCQ_DIR" \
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
    "ValuationTypes": "closed",
    "ForwardEval": "closed",
    "BackwardEval": "closed",
    "TransferStmt": "closed",
    "EvalTransferApi": "closed",
    "EvalTransferCompCertBridge": "reals",
    "NegativeWitnesses": "reals",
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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every eval-transfer file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters "
    "(ClightBigstep theorems), 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extraction: zero Obj.magic / assert false / == / mutable refs, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name eval_transfer_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce eval_transfer_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/eval_transfer_core_rocq.ml"),
    (sys.argv[3], "extracted/eval_transfer_core_rocq.mli"),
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
        # Pruning stubs of the float inductive must not occur in extracted code.
        if "(fun _ _ _ _ _ -> Float_shim.f_nan)" in text or "(fun _ _ _ -> Float_shim.f_nan)" in text:
            sys.exit(f"ERROR: Found a float pruning stub in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh extraction byte-identical "
      "to extracted/eval_transfer_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + Float shim + extracted OCaml + EVAL_TRANSFER_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/eval_transfer_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/eval_transfer_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/eval_transfer_core_rocq.mli" EvalTransferApi.v <<'PY'
import pathlib, re, sys

# The EVAL_TRANSFER_CORE interface: the values of EvalTransferApi.v
# (et_exported_ops counts them, itself excluded).
EVAL_TRANSFER_CORE = """
et_env et_state et_cell_range et_cell_const et_top_cell et_cell et_mem_member
et_obs_cell et_is_bottom et_alarm_code et_eval et_eval_member et_valuation et_record
et_reduce_valuation et_assume et_assume_alarms et_assign et_assign_alarms et_copy_struct
et_copy_struct_alarms et_switch_cases et_switch_default et_case_conv et_havoc_callee
et_call et_exec reductness_code et_exported_ops
""".split()

# Transfer functions reachable from the entry points, exported for inspection.
EVAL_TRANSFER_SUPPORT = """
fwd bwd update reduce assign copy_struct switch_cases switch_default call exec
""".split()

SMOKE = r"""
(* Eval_transfer_core_rocq defines its own modules Z, Pos, ...: alias Zarith
   before opening it. *)
module BigZ = Z

open Eval_transfer_core_rocq

let z = BigZ.of_int
let s32 = { ik_size = z 32; ik_signed = true }
let u32 = { ik_size = z 32; ik_signed = false }
let check name b = if not b then (Printf.printf "SMOKE FAILURE: %s\n" name; exit 1)
let some_z o n = (match o with Some v -> BigZ.equal v (z n) | None -> false)

(* bases: 1 = x, 2 = y (int, [0, 9]); 3 = v (volatile); 4 = s (4 cells);
   5 = formal a; 6 = return slot; 7 = u (unsigned, UINT_MAX) *)
let env =
  et_env
    [ ((z 1, z 1), false); ((z 2, z 1), false); ((z 3, z 1), true); ((z 4, z 4), false);
      ((z 5, z 1), false); ((z 6, z 1), false); ((z 7, z 1), false) ]
let st =
  et_state
    [ ((z 1, z 0), et_cell_range (z 0) (z 9)); ((z 2, z 0), et_cell_range (z 0) (z 9));
      ((z 4, z 0), et_cell_const (z 1)); ((z 4, z 1), et_cell_const (z 2));
      ((z 7, z 0), et_cell_const (BigZ.sub (BigZ.shift_left (z 1) 32) (z 1))) ]
let x = EVar (z 1, z 0, s32)
let y = EVar (z 2, z 0, s32)
let v = EVar (z 3, z 0, s32)
let c n = EConst (z n, s32)
let bin op a b = EBinop (op, a, b, s32)
let cell s b = et_cell s (z b) (z 0)
let state = function SOState s -> s | SOBottom -> (check "unexpected bottom" false; st)

let () =
  check "et_exported_ops" (BigZ.to_int et_exported_ops = __API_VALS__ - 1);

  (* 1. x + 1 in [1, 10], no alarm. *)
  let o = et_eval env st (bin BAdd x (c 1)) in
  check "add" ((not o.eo_bottom) && some_z o.eo_lo 1 && some_z o.eo_hi 10 && o.eo_alarms = []);

  (* 2. 100 / x: division-by-zero alarm; the cached x is Reduced to [1, 9]. *)
  let e = bin BDiv (c 100) x in
  check "div alarm" (List.exists (fun a -> BigZ.equal a (z 0)) (et_eval env st e).eo_alarms);
  (match et_record (et_valuation env st e) x with
   | Some (((red, vol), lo), _) -> check "div reduce" (BigZ.equal red (z 1) && (not vol) && some_z lo 1)
   | None -> check "div record" false);

  (* 3. A volatile read is never reduced by a guard. *)
  (match et_reduce_valuation env st (bin (BCmp Eq) v (c 1)) true with
   | Some vv ->
     (match et_record vv v with
      | Some (((_, vol), lo), _) ->
        check "volatile not reduced" (vol && lo = Some (BigZ.neg (BigZ.shift_left (z 1) 31)))
      | None -> check "volatile record" false)
   | None -> check "volatile reduce" false);

  (* 4. assume (x < 5) keeps x in [0, 4]; assume (x > 20) is bottom. *)
  let s4 = state (et_assume env st (bin (BCmp Lt) x (c 5)) true) in
  check "assume" (some_z (cell s4 1).co_lo 0 && some_z (cell s4 1).co_hi 4);
  check "assume bottom" (et_is_bottom (et_assume env st (bin (BCmp Gt) x (c 20)) true));

  (* 5. s.u3 = x + 6 on a 3-bit unsigned bitfield: the stored value is
        truncated to [0, 7]; the guard s.u3 == 1 does not reduce x. *)
  let u3 = { lv_host = HVar (z 4); lv_off = z 2; lv_kind = u32; lv_bf = Some (z 3) } in
  let s5 = state (et_assign env st u3 (bin BAdd x (c 6)) false) in
  let co = et_cell s5 (z 4) (z 2) in
  check "bitfield truncation" (some_z co.co_lo 0 && some_z co.co_hi 7);
  let s5' = state (et_assume env s5 (EBinop (BCmp Eq, EVar (z 4, z 2, u32), EConst (z 1, u32), s32)) true) in
  check "bitfield guard" (some_z (cell s5' 1).co_lo 0 && some_z (cell s5' 1).co_hi 9);

  (* 6. Struct copies: partial overlap emits Alarms.Overlap (code 100), an
        exact self-copy does not. *)
  let al = et_copy_struct_alarms env st (HVar (z 4)) (HVar (z 4)) (z 1) (z 0) (z 2) in
  check "overlap alarm" (List.exists (fun a -> BigZ.equal a (z 100)) al);
  let al = et_copy_struct_alarms env st (HVar (z 4)) (HVar (z 4)) (z 0) (z 0) (z 2) in
  check "self copy" (not (List.exists (fun a -> BigZ.equal a (z 100)) al));
  let s6 = state (et_copy_struct env st (HVar (z 4)) (HVar (z 4)) (z 2) (z 0) (z 2)) in
  check "copy values" (some_z (et_cell s6 (z 4) (z 2)).co_lo 1 && some_z (et_cell s6 (z 4) (z 3)).co_hi 2);

  (* 7. switch on an unsigned UINT_MAX: case -1 (converted) is reachable,
        case 0 is not, the default is not. *)
  let u = EVar (z 7, z 0, u32) in
  (match et_switch_cases env st u [ z (-1); z 0 ] with
   | [ a; b ] -> check "switch cases" ((not (et_is_bottom a)) && et_is_bottom b)
   | _ -> check "switch arity" false);
  check "switch default" (et_is_bottom (et_switch_default env st u [ z (-1); z 0 ]));
  check "case conversion" (BigZ.equal (et_case_conv u32 (z (-1))) (BigZ.sub (BigZ.shift_left (z 1) 32) (z 1)));

  (* 8. Calls: the actual y is reduced by the final value of the formal only
        when the written set says the formal is not written. *)
  let set5 s = Value (fun b o -> if BigZ.equal b (z 5) && BigZ.equal o (z 0) then et_cell_const (z 5) else s b o) in
  let missing = { cl_formals = [ z 5 ]; cl_ret = z 6; cl_written = []; cl_body = set5 } in
  let complete = { cl_formals = [ z 5 ]; cl_ret = z 6; cl_written = [ z 5 ]; cl_body = set5 } in
  let s8 = state (et_call env st missing [ y ] None) in
  check "call reduction (incomplete written set)" (some_z (cell s8 2).co_lo 5 && some_z (cell s8 2).co_hi 5);
  let s8' = state (et_call env st complete [ y ] None) in
  check "call keeps the actual" (some_z (cell s8' 2).co_lo 0 && some_z (cell s8' 2).co_hi 9);
  let havoc = et_havoc_callee [ z 5 ] (z 6) [ (z 5, z 0) ] (et_cell_const (z 42)) in
  let ret = { lv_host = HVar (z 1); lv_off = z 0; lv_kind = s32; lv_bf = None } in
  let s8'' = state (et_call env st havoc [ y ] (Some ret)) in
  check "call return" (some_z (cell s8'' 1).co_lo 42 && some_z (cell s8'' 1).co_hi 42);

  (* 9. if (x < 5) y = 1; else y = 2; *)
  let asg e = SAssign ({ lv_host = HVar (z 2); lv_off = z 0; lv_kind = s32; lv_bf = None }, e, false) in
  let s9 = state (et_exec env st (SIf (bin (BCmp Lt) x (c 5), asg (c 1), asg (c 2)))) in
  check "exec" (some_z (cell s9 2).co_lo 1 && some_z (cell s9 2).co_hi 2);

  Printf.printf "API_EXPORTED_OPS=%d\n" (BigZ.to_int et_exported_ops);
  print_endline "OCaml EVAL_TRANSFER_CORE interface + smoke checks passed."
"""

sig_names = EVAL_TRANSFER_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = set(re.findall(r"^val\s+(\w+)\s*:", mli, re.M))
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate value in EVAL_TRANSFER_CORE")
missing = sorted((set(sig_names) | set(EVAL_TRANSFER_SUPPORT)) - mli_names)
if missing:
    sys.exit(f"ERROR: EVAL_TRANSFER_CORE values missing from the extracted interface: {missing}")
for name in sig_names:
    if not re.search(r"^Definition\s+" + re.escape(name) + r"\b", api_v, re.M):
        sys.exit(f"ERROR: {name} is not a Definition of EvalTransferApi.v")
code = SMOKE.replace("__API_VALS__", str(len(sig_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  EVAL_TRANSFER_CORE declares {len(sig_names)} values (all defined in EvalTransferApi.v and present "
      f"in the extracted interface, with {len(EVAL_TRANSFER_SUPPORT)} transfer functions).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml eval_transfer_core_rocq.mli eval_transfer_core_rocq.ml sig_check.ml \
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
    "extracted/eval_transfer_core_rocq.ml",
    "extracted/eval_transfer_core_rocq.mli",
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
    if e.get("eval_transfer_core_sound") is not True or e.get("reproduced_live") is not True:
        sys.exit(f"ERROR: {e['bug_id']}: not reproduced live or EvalTransfer_core not sound in diff_report.json")
precond_ids = [e["bug_id"] for e in diff.get("documented_preconditions", [])]

# Frama-C defect witnesses: WITNESS lines of NegativeWitnesses.v (inside its
# header comment), one per known_bugs id of diff_report.json (both sets may
# be empty: the campaign then found no Frama-C defect).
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
# Witnesses are closed, or depend only on the Stdlib.Reals axioms (the ones
# stated on CompCert memory states); never on the CompCert Events parameters.
closed = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems above the Stdlib.Reals class: {not_closed}")

# Design traps: every trap_* Theorem is documented in the header comment
# (a "- [trap_name]:" item) and every documented trap is a Theorem.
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
precond_details = {}

# ---- Clight bridge facts -------------------------------------------------
def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
eval_funcall_theorems = []
eval_expr_theorems = []
for fname in rocq_files:
    for name, st in statements(fname):
        if re.search(r"\bexec_stmt\b", st):
            exec_stmt_theorems.append(fname[:-2] + "." + name)
        if re.search(r"\beval_funcall\b|\bbigstep_program_terminates\b", st):
            eval_funcall_theorems.append(fname[:-2] + "." + name)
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
    if log_lines[i].startswith('File "./et/') and log_lines[i + 1].startswith("Warning:")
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
    "eval_transfer_build_warning_count": engine_warnings,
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
    "clight_bridge": {
        "mode": "upstream_coq_compcert_3_18_clight_cop",
        "upstream_reference": "coq-compcert 3.18 (compcert.cfrontend.Clight, Cop, Ctypes; "
                              "compcert.common.Memory, Values, AST; compcert.lib.Integers, Zbits)",
        "bridge_theorem_count": theorems_by_file["EvalTransferCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["EvalTransferCompCertBridge.v"],
        "exec_stmt_theorems": exec_stmt_theorems,
        "eval_funcall_theorems": eval_funcall_theorems,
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
        "extracted/eval_transfer_core_rocq.ml",
        "extracted/eval_transfer_core_rocq.mli",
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
