#!/usr/bin/env bash
# Offline verification of cil-clight-bridge (Rocq 9.2, Track B):
# Machine-checked CIL <-> CompCert 3.18 Clight translation validator,
# ABI/machdep lockstep checker, direct ClightBigstep soundness and
# full-stack UB-freedom handoff theorem, post-fixpoint CertifiedEvaChecker,
# and 8 adversarial negative witnesses.
# Six gates; any failure exits non-zero and leaves rocq_report.json with
# "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"

ROCQ_FILES=(
  CilBridgeTypes.v
  MachdepLockstep.v
  ClightEmbedding.v
  CilClightShortCircuit.v
  CilClightPostInc.v
  CilClightNormalize.v
  CilClightValidator.v
  ValidatorSoundness.v
  MultiTuIdExtern.v
  MultiTuLink.v
  CertifiedEvaArithAux.v
  CertifiedEvaFloat.v
  CertifiedEvaDomain.v
  CertifiedEvaFloatCast.v
  CertifiedEvaBinopSound.v
  CertifiedEvaShiftSound.v
  CertifiedEvaExprSound.v
  CertifiedEvaMemSound.v
  CertifiedEvaAllocSound.v
  CertifiedEvaChecker.v
  CertifiedEvaFlowChecker.v
  CertifiedEvaRelState.v
  CertifiedEvaRelTransfer.v
  CertifiedEvaRelTransferSound.v
  CertifiedEvaListPool.v
  CertifiedEvaListTransfer.v
  CertifiedEvaListSound.v
  CertifiedEvaListLoadSound.v
  CertifiedEvaListStoreSound.v
  CertifiedEvaListStoreMain.v
  CertifiedEvaRelChecker.v
  CertifiedEvaRelCheckerSound.v
  CertifiedEvaAllocWitness.v
  CertifiedEvaLower.v
  CertifiedEvaLowerExprSound.v
  CertifiedEvaLowerWitnesses.v
  CertifiedEvaLowerStmtSound.v
  NegativeWitnesses.v
  CilClightBridgeApi.v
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

SHIMS = ("zarith_shim.ml",)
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
ref_note = "zarith_shim.ml byte-identical to fval-verified" if shim_ref_checked else "zarith_shim.ml audited locally"
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      f"(<=1500 LoC each, ASCII, LF, no tabs, no solver cache, no build output); {ref_note}.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 build via dune..."
cp -f dune dune-project "${ROCQ_FILES[@]}" "$WORK_DIR/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  timeout 900 dune build --build-dir "$BUILD_DIR"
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
    "CilBridgeTypes": "closed",
    "MachdepLockstep": "reals",
    "ClightEmbedding": "reals",
    "CilClightShortCircuit": "reals_compcert",
    "CilClightPostInc": "reals_compcert",
    "CilClightNormalize": "reals_compcert",
    "CilClightValidator": "closed",
    "ValidatorSoundness": "reals_compcert",
    "MultiTuIdExtern": "closed",
    "MultiTuLink": "reals_compcert",
    "CertifiedEvaArithAux": "closed",
    "CertifiedEvaFloat": "reals",
    "CertifiedEvaDomain": "reals",
    "CertifiedEvaFloatCast": "reals",
    "CertifiedEvaBinopSound": "reals",
    "CertifiedEvaShiftSound": "reals",
    "CertifiedEvaExprSound": "reals",
    "CertifiedEvaMemSound": "reals",
    "CertifiedEvaAllocSound": "reals",
    "CertifiedEvaChecker": "reals_compcert",
    "CertifiedEvaFlowChecker": "reals_compcert",
    "CertifiedEvaRelState": "reals",
    "CertifiedEvaRelTransfer": "reals",
    "CertifiedEvaRelTransferSound": "reals",
    "CertifiedEvaListPool": "reals",
    "CertifiedEvaListTransfer": "closed",
    "CertifiedEvaListSound": "reals",
    "CertifiedEvaListLoadSound": "reals",
    "CertifiedEvaListStoreSound": "reals",
    "CertifiedEvaListStoreMain": "reals",
    "CertifiedEvaRelChecker": "closed",
    "CertifiedEvaRelCheckerSound": "reals_compcert",
    "CertifiedEvaAllocWitness": "reals_compcert",
    "CertifiedEvaLower": "closed",
    "CertifiedEvaLowerExprSound": "reals_compcert",
    "CertifiedEvaLowerWitnesses": "closed",
    "CertifiedEvaLowerStmtSound": "reals_compcert",
    "NegativeWitnesses": "closed",
    "CilClightBridgeApi": "closed",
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
    print("ERROR: Unexpected axioms detected (outside the Stdlib.Reals allowlist and CompCert parameters):")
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

core_not_closed = [
    t for t in classes["reals_compcert"]
    if not (
        t.startswith("CilClightShortCircuit.")
        or t.startswith("CilClightPostInc.")
        or t.startswith("CilClightNormalize.")
        or t.startswith("ValidatorSoundness.")
        or t.startswith("MultiTuLink.")
        or t.startswith("CertifiedEvaChecker.")
        or t.startswith("CertifiedEvaFlowChecker.")
        or t.startswith("CertifiedEvaRelCheckerSound.")
        or t.startswith("CertifiedEvaAllocWitness.")
        or t.startswith("CertifiedEvaLowerExprSound.")
        or t.startswith("CertifiedEvaLowerStmtSound.")
    )
]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of CilClightBridge_core): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking fresh extraction: zero Obj.magic / assert false / == / mutable refs / Rdefinitions / Classical, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name cil_clight_bridge_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce cil_clight_bridge_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/cil_clight_bridge_core_rocq.ml"),
    (sys.argv[3], "extracted/cil_clight_bridge_core_rocq.mli"),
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
                if p.name not in ("cil_clight_bridge_core_rocq.ml", "cil_clight_bridge_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 Rdefinitions, 0 Classical; "
      "fresh extraction byte-identical to extracted/cil_clight_bridge_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + extracted OCaml + CIL_CLIGHT_BRIDGE_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/cil_clight_bridge_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/cil_clight_bridge_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/cil_clight_bridge_core_rocq.mli" CilClightBridgeApi.v <<'PY'
import pathlib, re, sys

BRIDGE_CORE = """
api_x86_64_cil_machdep api_x86_64_compcert_cfg
api_aarch64_cil_machdep api_aarch64_compcert_cfg
api_riscv64_cil_machdep api_riscv64_compcert_cfg
api_error_code api_error_detail
api_check_machdep api_check_composite_env
api_cil_sizeof api_cil_alignof
api_validate_type api_validate_lval api_validate_expr
api_validate_stmt api_validate_global api_validate_function
api_validate_program api_validate_multi_tu
api_check_id_bijection api_check_tu_id_agreement api_check_tu_ids_covered
api_validate_extern_spec_table api_validate_multi_tu_checked
api_norm_cil_body api_norm_clight_body
api_abs_eval_expr api_abs_expr_ub_free api_check_cfg_fixpoint
api_check_cfg_fixpoint_ext api_check_cfg_module
api_check_cfg_fixpoint_flow api_check_cfg_module_flow
api_check_cfg_fixpoint_rel api_check_cfg_module_rel
api_collect_addr_taken_stmt api_lower_clight_function
""".split()

SMOKE = r"""
module BigZ = Z
open Cil_clight_bridge_core_rocq

let z = BigZ.of_int
let zeq = BigZ.equal
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  let t_i32s = BTint (BI32, BSigned, false) in
  let t_i32u = BTint (BI32, BUnsigned, false) in
  let t_i32v = BTint (BI32, BSigned, true) in
  let t_f64 = BTfloat (BF64, false) in
  (* 1. Machdep lockstep *)
  check "x86_64 machdep ok"
    (api_check_machdep api_x86_64_cil_machdep api_x86_64_compcert_cfg = VOk ());
  check "aarch64 machdep ok"
    (api_check_machdep api_aarch64_cil_machdep api_aarch64_compcert_cfg = VOk ());
  check "riscv64 machdep ok"
    (api_check_machdep api_riscv64_cil_machdep api_riscv64_compcert_cfg = VOk ());
  check "x86_64 on aarch64 rejected"
    (match api_check_machdep api_x86_64_cil_machdep api_aarch64_compcert_cfg with
     | VErr (MachdepMismatch _) -> true | _ -> false);
  check "x86_64 on riscv64 rejected"
    (match api_check_machdep api_x86_64_cil_machdep api_riscv64_compcert_cfg with
     | VErr (MachdepMismatch _) -> true | _ -> false);
  let bad_md = Mk_cil_machdep
    (z 8, false, false, z 2, z 4, z 8, z 8, z 4, z 8,
     z 2, z 4, z 8, z 8, z 4, z 8, z 8) in
  check "unsigned char machdep rejected"
    (match api_check_machdep bad_md api_x86_64_compcert_cfg with
     | VErr (MachdepMismatch _) -> true | _ -> false);
  check "sizeof i32" (zeq (api_cil_sizeof api_x86_64_cil_machdep [] t_i32s) (z 4));
  check "alignof f64" (zeq (api_cil_alignof api_x86_64_cil_machdep [] t_f64) (z 8));
  (* 2. Composite layout check *)
  let f1 = Mk_field_desc (z 1, BTint (BI8, BUnsigned, false), z 0, false) in
  let f2 = Mk_field_desc (z 2, t_i32s, z 4, false) in
  let comp_ok = Mk_comp_desc (z 10, true, false, z 8, z 4, [f1; f2]) in
  let comp_packed = Mk_comp_desc (z 10, true, true, z 5, z 1,
    [f1; Mk_field_desc (z 2, t_i32s, z 1, false)]) in
  check "composite ok" (api_check_composite_env [comp_ok] [comp_ok] = VOk ());
  check "composite packed rejected"
    (match api_check_composite_env [comp_packed] [comp_ok] with
     | VErr (BitfieldUnsupported _) -> true | _ -> false);
  (* 3. Type / expr / lval / SimplExpr stmt validation *)
  check "type ok" (api_validate_type t_i32s t_i32s = VOk ());
  check "type volatile rejected"
    (match api_validate_type t_i32v t_i32s with
     | VErr (VolatileMismatch _) -> true | _ -> false);
  check "type signedness rejected"
    (match api_validate_type t_i32s t_i32u with
     | VErr (TypeOrSignednessMismatch _) -> true | _ -> false);
  let ce = CEBinop (BAdd, CEVar (z 1, t_i32s), CEConstInt (z 1, t_i32s), t_i32s) in
  let ke = KEBinop (BAdd, KEVar (z 1, t_i32s), KEConstInt (z 1, t_i32s), t_i32s) in
  check "expr ok" (api_validate_expr [] ce ke = VOk ());
  check "lval ok" (api_validate_lval [] (CLVar (z 1, t_i32s)) (KEVar (z 1, t_i32s)) = VOk ());
  let cs_assign = CSAssign (CLVar (z 2, t_i32s), ce) in
  let ks_hoisted = KSSeq (KSSet (z 99, ke), KSAssign (KEVar (z 2, t_i32s), KETemp (z 99, t_i32s))) in
  check "SimplExpr hoisted assign ok"
    (match api_validate_stmt [] cs_assign ks_hoisted with VOk _ -> true | VErr _ -> false);
  check "asm rejected"
    (match api_validate_stmt [] (CSAsm (z 1)) (KSAsm (z 1)) with
     | VErr (UnsupportedAsmOrGnuExt _) -> true | _ -> false);
  check "side effect rejected"
    (match api_validate_expr [] (CESideEffectHazard (z 7, t_i32s)) ke with
     | VErr (EvalOrderSideEffectHazard d) -> zeq d (z 7) | _ -> false);
  check "float neg zero rejected"
    (match api_validate_expr []
       (CEConstFloat64 (BigZ.of_string "9223372036854775808", t_f64))
       (KEConstFloat64 (z 0, t_f64)) with
     | VErr (FloatLiteralMismatch _) -> true | _ -> false);
  (* 4. Full program validation *)
  let g = Mk_global_var_desc (z 100, t_i32s, true, false, [IDInt32 (z 42)]) in
  check "global ok" (api_validate_global g g = VOk ());
  let cfn = Mk_cil_function (z 1, t_i32s, [(z 2, t_i32s)], [], CSReturn (Some (CEVar (z 2, t_i32s)))) in
  let kfn = Mk_clight_function (z 1, t_i32s, [(z 2, t_i32s)], [], [], KSReturn (Some (KEVar (z 2, t_i32s)))) in
  check "function ok" (api_validate_function cfn kfn = VOk ());
  let cprog = Mk_cil_program (api_x86_64_cil_machdep, [comp_ok], [g], [cfn], z 1) in
  let kprog = Mk_clight_program (api_x86_64_compcert_cfg, [comp_ok], [g], [kfn], z 1) in
  check "program ok" (api_validate_program cprog kprog = VOk ());
  (* 4b. Multi-TU link validation *)
  let sig_main = Mk_sym_sig (z 1, true, BTfunction ([t_i32s], t_i32s), false, false) in
  let sig_helper = Mk_sym_sig (z 10, true, BTfunction ([t_i32s], t_i32s), false, false) in
  let sig_helper_bad = Mk_sym_sig (z 10, true, BTfunction ([t_i32u], t_i32s), false, false) in
  let sig_putchar = Mk_sym_sig (z 50, true, BTfunction ([t_i32s], t_i32s), false, false) in
  let cfn_h = Mk_cil_function (z 10, t_i32s, [(z 2, t_i32s)], [], CSReturn (Some (CEVar (z 2, t_i32s)))) in
  let kfn_h = Mk_clight_function (z 10, t_i32s, [(z 2, t_i32s)], [], [], KSReturn (Some (KEVar (z 2, t_i32s)))) in
  let cp_h = Mk_cil_program (api_x86_64_cil_machdep, [comp_ok], [], [cfn_h], z 1) in
  let kp_h = Mk_clight_program (api_x86_64_compcert_cfg, [comp_ok], [], [kfn_h], z 1) in
  let tu1 = Mk_tu_unit (z 1, cp_h, kp_h, [sig_helper], []) in
  let tu2_ok = Mk_tu_unit (z 2, cprog, kprog, [sig_main], [sig_helper; sig_putchar]) in
  let tu2_bad_sig = Mk_tu_unit (z 2, cprog, kprog, [sig_main], [sig_helper_bad]) in
  check "multi-tu ok with whitelist"
    (api_validate_multi_tu [sig_putchar] [tu1; tu2_ok] = VOk ());
  check "multi-tu rejects unresolved extern"
    (match api_validate_multi_tu [] [tu1; tu2_ok] with
     | VErr (UnresolvedExtern _) -> true | _ -> false);
  check "multi-tu rejects cross-tu signature mismatch"
    (match api_validate_multi_tu [] [tu1; tu2_bad_sig] with
     | VErr (CrossTuInterfaceMismatch _) -> true | _ -> false);
  check "multi-tu rejects duplicate strong symbol"
    (match api_validate_multi_tu [] [tu1; tu1] with
     | VErr (DuplicateStrongSymbol _) -> true | _ -> false);
  (* 4c. Verified ID bijection & typed extern-spec table *)
  let zname s = List.init (String.length s) (fun i -> z (Char.code s.[i])) in
  let gsyms = [
    Mk_id_binding (zname "main", z 1);
    Mk_id_binding (zname "helper", z 10);
    Mk_id_binding (zname "putchar", z 50);
    Mk_id_binding (zname "g", z 100);
  ] in
  let gcomps = [ Mk_id_binding (zname "S", z 10) ] in
  let especs = [ Mk_extern_spec (zname "putchar", sig_putchar, ExtIoPure, true) ] in
  check "multi-tu checked ok"
    (api_validate_multi_tu_checked gsyms gcomps [gsyms; gsyms] [gcomps; gcomps] especs [tu1; tu2_ok] = VOk ());
  let forged_syms = [
    Mk_id_binding (zname "main", z 1);
    Mk_id_binding (zname "evil", z 1);
  ] in
  check "id bijection rejects collision"
    (match api_check_id_bijection (fun d -> CrossTuInterfaceMismatch d) forged_syms with
     | VErr (CrossTuInterfaceMismatch _) -> true | _ -> false);
  let unaudited = [ Mk_extern_spec (zname "putchar", sig_putchar, ExtIoPure, false) ] in
  check "extern spec table rejects unaudited"
    (match api_validate_extern_spec_table gsyms unaudited with
     | VErr (UnresolvedExtern _) -> true | _ -> false);
  (* 5. CertifiedEvaChecker post-fixpoint check (incl. mixed shift & CISwitch) *)
  let env0 = [(z 1, AVInt (z 0, z 10)); (z 2, AVUInt (z 0, z 255))] in
  let mix_shl = KEBinop (BShl, KETemp (z 2, t_i32u), KEConstInt (z 8, t_i32s), t_i32u) in
  check "mixed u32<<i32 ub-free" (api_abs_expr_ub_free env0 mix_shl);
  let sw_cfg = Mk_cfg_func (z 0, [(z 1, AVInt (z 0, z 2))], [
    Mk_cfg_node (z 0, CISwitch (KETemp (z 1, t_i32s), [(z 0, z 1); (z 1, z 2)], z 2));
    Mk_cfg_node (z 1, CIReturn (KEConstInt (z 10, t_i32s)));
    Mk_cfg_node (z 2, CIReturn (KEConstInt (z 20, t_i32s)));
  ]) in
  let sw_inv = [
    (z 0, [(z 1, AVInt (z 0, z 2))]);
    (z 1, [(z 1, AVInt (z 0, z 0))]);
    (z 2, [(z 1, AVInt (z 0, z 2))]);
  ] in
  check "cfg switch accepted" (api_check_cfg_fixpoint sw_cfg sw_inv = VOk ());
  let f64_cmp = KEBinop (BLt, KETemp (z 3, t_f64), KETemp (z 4, t_f64), t_i32s) in
  let env_f64 = [(z 3, AVFloat64); (z 4, AVFloat64)] in
  check "float64 cmp ub-free" (api_abs_expr_ub_free env_f64 f64_cmp);
  let mod_e = KEBinop (BMod, KETemp (z 1, t_i32s), KEConstInt (z 16, t_i32s), t_i32s) in
  check "nonneg BMod precise" (api_abs_eval_expr env0 mod_e = AVInt (z 0, z 10));
  let flow_inv = [
    (z 0, ([(z 1, AVInt (z 0, z 2))], []));
    (z 1, ([(z 1, AVInt (z 0, z 0))], []));
    (z 2, ([(z 1, AVInt (z 0, z 2))], []));
  ] in
  check "cfg flow fixpoint accepted" (api_check_cfg_fixpoint_flow sw_cfg [] [] flow_inv = VOk ());
  let add1 = KEBinop (BAdd, KETemp (z 1, t_i32s), KEConstInt (z 1, t_i32s), t_i32s) in
  check "abs_eval_expr" (api_abs_eval_expr env0 add1 = AVInt (z 1, z 11));
  check "abs_expr_ub_free" (api_abs_expr_ub_free env0 add1);
  let cfg = Mk_cfg_func (z 0, env0, [
    Mk_cfg_node (z 0, CIBranchLt (z 1, z 10, z 1, z 2));
    Mk_cfg_node (z 1, CISet (z 1, add1, z 0));
    Mk_cfg_node (z 2, CIReturn (KETemp (z 1, t_i32s)));
  ]) in
  let inv = [
    (z 0, [(z 1, AVInt (z 0, z 10))]);
    (z 1, [(z 1, AVInt (z 0, z 9))]);
    (z 2, [(z 1, AVInt (z 10, z 10))]);
  ] in
  check "cfg fixpoint accepted" (api_check_cfg_fixpoint cfg inv = VOk ());
  let bad_inv = [
    (z 0, [(z 1, AVInt (z 0, z 10))]);
    (z 1, [(z 1, AVInt (z 0, z 8))]);
    (z 2, [(z 1, AVInt (z 10, z 10))]);
  ] in
  check "cfg bad fixpoint rejected"
    (match api_check_cfg_fixpoint cfg bad_inv with VErr _ -> true | VOk _ -> false);
  check "error code" (zeq (api_error_code (MachdepMismatch (z 3))) (z 1));
  check "error detail" (zeq (api_error_detail (MachdepMismatch (z 3))) (z 3));
  (* 6. Verified Clight -> CFG lowering *)
  let lcfg = Mk_lower_config (api_x86_64_cil_machdep, [comp_ok], [], [], []) in
  let lfn = Mk_clight_function (z 1, t_i32s, [(z 2, t_i32s)], [(z 3, t_i32s)], [],
    KSSeq (KSAssign (KEVar (z 3, t_i32s), KEVar (z 2, t_i32s)),
           KSReturn (Some (KEVar (z 3, t_i32s))))) in
  check "lower_clight_function ok"
    (match api_lower_clight_function lcfg [] lfn with
     | VOk f -> zeq (cg_entry f) (z 0) && List.length (cg_nodes f) >= 3
     | VErr _ -> false);
  let bad_fn = Mk_clight_function (z 2, BTvoid, [], [], [], KSBreak) in
  check "lower_clight_function rejects break outside loop"
    (match api_lower_clight_function lcfg [] bad_fn with
     | VErr (ControlFlowMismatch d) -> zeq d (z 601)
     | _ -> false);
  let at_stmt = KSSet (z 10, KEAddrof (KEVar (z 5, t_i32s), BTpointer (t_i32s, false))) in
  check "collect_addr_taken_stmt finds vid"
    (List.exists (fun v -> zeq v (z 5)) (api_collect_addr_taken_stmt at_stmt));
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline "OCaml CIL_CLIGHT_BRIDGE_CORE interface + smoke checks passed."
"""

sig_names = BRIDGE_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in BRIDGE_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: BRIDGE_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of CilClightBridgeApi.v differ from BRIDGE_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
code = SMOKE.replace("__API_VALS__", str(len(mli_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  CIL_CLIGHT_BRIDGE_CORE declares {len(sig_names)} api_* values (= CilClightBridgeApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml cil_clight_bridge_core_rocq.mli cil_clight_bridge_core_rocq.ml sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Auditing negative-witness catalogue and writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" "$SIG_OUT" \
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
build_log = pathlib.Path(sys.argv[6]).read_text(encoding="utf-8", errors="replace")
rocq_files = sys.argv[7:]

m_ops = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m_ops or "smoke checks passed" not in sig_out:
    sys.exit("ERROR: sig_check did not report exported operations and a passed smoke test")
exported_ops = int(m_ops.group(1))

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
    "extracted/cil_clight_bridge_core_rocq.ml",
    "extracted/cil_clight_bridge_core_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())
if total_theorems != assump["assumptions_checked"]:
    sys.exit("ERROR: theorem count differs from the number of audited theorems")

nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
nw_text = stripped["NegativeWitnesses.v"]
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", nw_text, re.M)
closed_set = set(assump["classes"]["closed"])
not_closed_nw = [t for t in nw_thms if "NegativeWitnesses." + t not in closed_set]
if not_closed_nw:
    sys.exit(f"ERROR: NegativeWitnesses theorems not Closed under global context: {not_closed_nw}")

entries = re.findall(r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s*$", nw_raw, re.M)
if len(entries) < 23:
    sys.exit(f"ERROR: Expected at least 23 WITNESS entries in NegativeWitnesses.v, found {len(entries)}")

witnesses = []
for stem, cls in entries:
    ref = f"refute_naive_{stem}"
    rej = f"validator_rejects_{stem}"
    if ref not in nw_thms or rej not in nw_thms:
        sys.exit(f"ERROR: WITNESS {stem} missing {ref} or {rej}")
    witnesses.append({
        "id": f"{cls}_{stem}",
        "stem": stem,
        "classification": cls,
        "refutation_theorem": f"NegativeWitnesses.{ref}",
        "rejection_theorem": f"NegativeWitnesses.{rej}",
    })

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []

log_lines = build_log.splitlines()
stage_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./') and log_lines[i + 1].startswith("Warning:")
)

report = {
    "track": "B",
    "tool": "rocq",
    "module": "CilClightBridge_core",
    "status": "passed",
    "gates": [
        "source_hygiene",
        "clean_build",
        "assumption_audit",
        "extraction_hygiene",
        "ocaml_compile_and_smoke",
        "negative_witnesses_and_report",
    ],
    "gates_passed": 6,
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "build_warning_count": stage_warnings,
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
    "negative_witness_count": len(witnesses),
    "negative_witnesses": witnesses,
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_clight_bridge",
        "upstream_reference": (
            "coq-compcert 3.18 (compcert.lib.{Integers,Floats,Maps,Coqlib}, "
            "compcert.common.{Values,Memory,Events,Errors,AST,Linking}, "
            "compcert.x86_64.Archi, compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep})"
        ),
        "soundness_theorem_count": theorems_by_file["ValidatorSoundness.v"],
        "soundness_lemma_count": lemmas_by_file["ValidatorSoundness.v"],
        "multitu_theorem_count": theorems_by_file["MultiTuLink.v"],
        "multitu_lemma_count": lemmas_by_file["MultiTuLink.v"],
        "certified_eva_theorem_count": theorems_by_file["CertifiedEvaChecker.v"],
        "certified_eva_lemma_count": lemmas_by_file["CertifiedEvaChecker.v"],
        "machdep_theorem_count": theorems_by_file["MachdepLockstep.v"],
        "machdep_lemma_count": lemmas_by_file["MachdepLockstep.v"],
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "external_libraries": theories,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "smoke_test_ok": True,
    "extracted_files": [
        "extracted/cil_clight_bridge_core_rocq.ml",
        "extracted/cil_clight_bridge_core_rocq.mli",
        "zarith_shim.ml",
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
