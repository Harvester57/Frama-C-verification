#!/usr/bin/env bash
# Offline verification of eacsl-verified (Rocq 9.2, Track B): Frama-C
# 35.0~~dev E-ACSL runtime assertion checking core (interval inference and
# number typing, RAC translation of terms / predicates / quantifiers, memory
# observation model, float literals and real comparisons) proved against
# Flocq 4.2.2 and upstream CompCert 3.18 (Integers, Floats, Values, Memory,
# Cop, Clight, ClightBigstep).
# Six gates; any failure exits non-zero and leaves rocq_report.json with
# "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
DIFF_REPORT="${EACSL_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  EacslTypes.v
  EacslTyping.v
  EacslMemory.v
  EacslTranslate.v
  EacslFloat.v
  EacslApi.v
  EacslCompCertBridge.v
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
    "EacslTypes": "closed",
    "EacslTyping": "closed",
    "EacslMemory": "closed",
    "EacslTranslate": "closed",
    "EacslFloat": "reals",
    "EacslApi": "reals",
    "NegativeWitnesses": "reals",
    "EacslCompCertBridge": "reals_compcert",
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
                   if not t.startswith("EacslCompCertBridge.")]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every Eacsl_core file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking fresh extraction: zero Obj.magic / assert false / == / mutable refs / Rdefinitions / Classical, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name eacsl_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce eacsl_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/eacsl_core_rocq.ml"),
    (sys.argv[3], "extracted/eacsl_core_rocq.mli"),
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
                if p.name not in ("eacsl_core_rocq.ml", "eacsl_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 Rdefinitions, 0 Classical; "
      "fresh extraction byte-identical to extracted/eacsl_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith + Float shims + extracted OCaml + 68-op EACSL_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/eacsl_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/eacsl_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/eacsl_core_rocq.mli" EacslApi.v <<'PY'
import pathlib, re, sys

EACSL_CORE = """
api_cint_min api_cint_max api_in_cint api_wrap
api_eval_binop api_c_div_overflow api_itv_add api_itv_sub
api_itv_mul api_itv_quot api_itv_shl api_itv_shr
api_type_of_itv api_interval_of_term api_type_of_term api_machine_eval
api_rem_type api_rem_type_upstream api_quantif_guard_ok api_quantif_guard_ok_upstream
api_range_size_ok api_range_size_ok_upstream api_arith_translates api_arith_translates_upstream
api_gmp_init_ok api_gmp_init_ok_upstream api_eval_term api_eval_pred
api_rac_exec api_rac_exec_typed api_rac_exec_regs_upstream api_rac_exec_init_upstream api_rac_forall
api_rac_forall_upstream api_rac_valid_range api_rac_valid_range_upstream api_rac_exists_conj
api_rac_exists_conj_upstream api_rac_exists_ast api_rac_exists_ast_upstream api_sem_valid api_sem_valid_read api_sem_initialized
api_rac_valid api_rac_valid_read api_rac_initialized api_rac_initialized_upstream
api_base_addr api_offset api_block_length api_freeable
api_separated api_clamp_size api_slice_valid api_temporal_reuse
api_shadow_access_ok api_shadow_access_ok_upstream api_f64_to_q api_f32_to_q
api_f64_eq_real api_f64_lt_real api_f64_is_finite api_f64_is_nan
api_q_trunc api_print_g12 api_emit_literal api_emit_literal_upstream
api_c_feq
""".split()

SMOKE = r"""
module BigZ = Z
open Eacsl_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string
let zeq = BigZ.equal
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* 1. EacslTyping: C integer kinds, wrap, intervals, number typing *)
  let imin = zs "-2147483648" in
  check "cint_min" (zeq (api_cint_min (z 32) true) imin);
  check "cint_max" (zeq (api_cint_max (z 64) false) (zs "18446744073709551615"));
  check "in_cint" (api_in_cint (z 32) true imin && not (api_in_cint (z 32) true (zs "2147483648")));
  check "wrap" (zeq (api_wrap (z 32) true (zs "2147483648")) imin);
  check "eval_binop quot" (api_eval_binop ODiv (z (-7)) (z 2) = Some (z (-3)));
  check "eval_binop rem" (api_eval_binop OMod (z (-7)) (z 2) = Some (z (-1)));
  check "eval_binop div0" (api_eval_binop ODiv (z 1) (z 0) = None);
  check "itv_mul" (let (l, h) = api_itv_mul (z (-2)) (z 3) (z (-5)) (z 7) in zeq l (z (-15)) && zeq h (z 21));
  check "type int" (zeq (api_type_of_itv (z 0) (z 10)) (z 0));
  check "type long" (zeq (api_type_of_itv (z 0) (zs "4294967296")) (z 1));
  check "type gmp" (zeq (api_type_of_itv (z 0) (zs "9223372036854775808")) (z 2));
  let mul = TBin (OMul, TVar 0, TVar 1) in
  let vitv = [ (z 0, z 65536); (z 0, z 65536) ] in
  check "type_of_term long" (zeq (api_type_of_term vitv [] mul) (z 1));
  check "machine_eval exact" (api_machine_eval (z 64) true [ z 65536; z 65536 ] [] [] [] mul = Some (zs "4294967296"));
  (* 2. live defect: rem_int_min_overflow *)
  check "rem verified long" (zeq (api_rem_type imin imin (z (-1)) (z (-1))) (z 1));
  check "rem upstream int" (zeq (api_rem_type_upstream imin imin (z (-1)) (z (-1))) (z 0));
  check "div overflow" (api_c_div_overflow (z 32) true OMod imin (z (-1)));
  check "machine rem ub" (api_machine_eval (z 32) true [ imin; z (-1) ] [] [] [] (TBin (OMod, TVar 0, TVar 1)) = None);
  (* 3. live defect: quantif_guard_stale_bound *)
  let llm1 = zs "9223372036854775806" in
  check "quantif verified" (api_quantif_guard_ok (z 64) true true llm1 llm1 llm1 llm1);
  check "quantif upstream" (not (api_quantif_guard_ok_upstream (z 64) true true llm1 llm1 llm1 llm1));
  check "quantif upstream control ll" (api_quantif_guard_ok_upstream (z 64) true true (z 0) (z 0) (z 10) (z 10));
  check "quantif upstream control int"
    (api_quantif_guard_ok_upstream (z 32) true true (zs "2147483646") (zs "2147483646") (zs "2147483647") (zs "2147483647"));
  check "quantif upstream control ull"
    (api_quantif_guard_ok_upstream (z 64) false true (zs "18446744073709551614") (zs "18446744073709551614")
       (zs "18446744073709551615") (zs "18446744073709551615"));
  let body = PRel (RGt, TBound 0, TInt (z 0)) in
  check "forall verified"
    (let (c, v) = api_rac_forall (z 64) true true llm1 llm1 llm1 llm1 [] (TInt llm1) (TInt llm1) body in
     zeq c (z 0) && zeq v (z 1));
  check "forall upstream ub"
    (let (c, _) = api_rac_forall_upstream (z 64) true true llm1 llm1 llm1 llm1 [] (TInt llm1) (TInt llm1) body in
     zeq c (z 2));
  (* 4. live defect: range_size_stale_n2 *)
  let lo = zs "-4611686018427387905" in
  let mx = [ (((z 1000, z 4), z 1), []) ] in
  check "range verified" (api_range_size_ok (z 4) lo lo (z 1) (z 1));
  check "range upstream" (not (api_range_size_ok_upstream (z 4) lo lo (z 1) (z 1)));
  check "range upstream int var" (not (api_range_size_ok_upstream (z 4) lo lo imin (zs "2147483647")));
  check "range upstream control" (api_range_size_ok_upstream (z 4) (z 0) (z 0) imin (zs "2147483647"));
  check "range exec verified"
    (let (c, v) = api_rac_valid_range (z 4) lo lo (z 1) (z 1) [] [ z 1000 ] mx 0 (TInt lo) (TInt (z 1)) in
     zeq c (z 0) && zeq v (z 0));
  check "range exec upstream ub"
    (let (c, _) = api_rac_valid_range_upstream (z 4) lo lo (z 1) (z 1) [] [ z 1000 ] mx 0 (TInt lo) (TInt (z 1)) in
     zeq c (z 2));
  (* 5. live defects: real_cast_arith_crash, ull_bitfield_gmp_crash *)
  check "real verified" (api_arith_translates (z 0) (z 1) true true);
  check "real upstream" (not (api_arith_translates_upstream (z 0) (z 1) true true));
  check "real upstream control" (api_arith_translates_upstream (z 0) (z 1) true false);
  check "gmp verified" (api_gmp_init_ok (z 2) (z 64) false);
  check "gmp upstream" (not (api_gmp_init_ok_upstream (z 2) (z 64) false));
  check "gmp agree" (api_gmp_init_ok_upstream (z 0) (z 64) false);
  (* 6. RAC translation and live defect: tif_register_unguarded *)
  let ptif = PRel (REq, TIf (PRel (RNe, TVar 1, TInt (z 0)), TDeref (0, z 4), TInt (z 0)), TInt (z 0)) in
  check "tif eval" (zeq (api_eval_pred [] [] [] [] ptif) (z 1));
  check "tif verified pass" (zeq (api_rac_exec [] [] [] [] ptif) (z 0));
  check "tif upstream ub" (zeq (api_rac_exec_regs_upstream [] [] [] [] ptif) (z 2));
  let pdiv = PImpl (PRel (RNe, TVar 1, TInt (z 0)), PRel (RGt, TBin (ODiv, TVar 0, TVar 1), TInt (z 0))) in
  check "guarded div" (zeq (api_rac_exec [ z 5; z 0 ] [] [] [] pdiv) (z 0));
  let pbad = PRel (REq, TBin (ODiv, TVar 0, TVar 1), TInt (z 0)) in
  check "rte abort" (zeq (api_rac_exec [ z 5; z 0 ] [] [] [] pbad) (z 1));
  check "rte undefined" (zeq (api_eval_pred [ z 5; z 0 ] [] [] [] pbad) (z (-1)));
  let pq = PForall (TInt (z 0), TInt (z 3), PRel (RLe, TBound 0, TInt (z 3))) in
  check "forall true" (zeq (api_rac_exec [] [] [] [] pq) (z 0));
  let pe = PExists (TInt (z 5), TInt (z 2), PTrue) in
  check "exists empty" (zeq (api_rac_exec [] [] [] [] pe) (z 1));
  (* live defect: exists_conjunct_dropped *)
  let c100 = PRel (REq, TBound 0, TInt (z 100)) and cge = PRel (RGe, TBound 0, TInt (z 0)) in
  check "exists verified" (api_rac_exists_conj [] (TInt (z 0)) (TInt (z 1)) [ c100; cge ] = (z 0, z 0));
  check "exists upstream false pass" (api_rac_exists_conj_upstream [] (TInt (z 0)) (TInt (z 1)) [ c100; cge ] = (z 0, z 1));
  check "exists upstream control" (api_rac_exists_conj_upstream [] (TInt (z 0)) (TInt (z 1)) [ c100 ] = (z 0, z 0));
  let ast_ex = PAnd (PAnd (PAnd (PRel (RLe, TInt (z 0), TBound 0), PRel (RLe, TBound 0, TInt (z 1))), c100), cge) in
  check "exists ast verified" (api_rac_exists_ast [] ast_ex = Some (z 0, z 0));
  check "exists ast upstream false pass" (api_rac_exists_ast_upstream [] ast_ex = Some (z 0, z 1));
  let ast_paren = PAnd (PAnd (PRel (RLe, TInt (z 2), TBound 0), PRel (RLe, TBound 0, TInt (z 3))),
                        PAnd (c100, PRel (RGe, TVar 0, TBound 0))) in
  check "exists ast paren verified" (api_rac_exists_ast [ z 5 ] ast_paren = Some (z 0, z 0));
  check "exists ast paren upstream" (api_rac_exists_ast_upstream [ z 5 ] ast_paren = Some (z 0, z 1));
  (* typed RAC execution driven by EacslTyping.type_of_term *)
  let int_itv = [ (imin, zs "2147483647"); (imin, zs "2147483647") ] in
  let prem = PRel (REq, TBin (OMod, TVar 0, TVar 1), TInt (z 0)) in
  check "rac_exec_typed rem" (zeq (api_rac_exec_typed int_itv [] [ imin; z (-1) ] [] [] [] prem) (z 0));
  let padd = PRel (REq, TBin (OAdd, TVar 0, TInt (z 1)), TInt (zs "2147483648")) in
  check "rac_exec_typed add promote" (zeq (api_rac_exec_typed int_itv [] [ zs "2147483647" ] [] [] [] padd) (z 0));
  (* 7. live defect: initialized_empty_range *)
  let pni = PNot (PInitialized (0, z 4, TInt (z 1), TInt (z 0))) in
  check "init eval false" (zeq (api_eval_pred [] [ z 1000 ] [] mx pni) (z 0));
  check "init verified abort" (zeq (api_rac_exec [] [ z 1000 ] [] mx pni) (z 1));
  check "init upstream pass" (zeq (api_rac_exec_init_upstream [] [ z 1000 ] [] mx pni) (z 0));
  check "rac_init empty" (api_rac_initialized mx (z 1004) (z 0));
  check "rac_init upstream empty" (not (api_rac_initialized_upstream mx (z 1004) (z 0)));
  check "sem_init empty" (api_sem_initialized mx (z 1004) (z 0));
  (* 8. Observation memory *)
  let mh = [ (((z 2000, z 16), z 5), [ z 0; z 1; z 2; z 3 ]) ] in
  check "valid" (api_rac_valid mh (z 2000) (z 16) && not (api_rac_valid mh (z 2000) (z 17)));
  check "valid empty" (api_rac_valid mh (z 9999) (z (-3)));
  check "valid_read" (api_rac_valid_read mh (z 2004) (z 12) && api_sem_valid_read mh (z 2004) (z 12));
  check "initialized prefix" (api_rac_initialized mh (z 2000) (z 4) && not (api_rac_initialized mh (z 2000) (z 5)));
  check "sem_valid" (api_sem_valid mh (z 2000) (z 16));
  check "base_addr" (api_base_addr mh (z 2007) = Some (z 2000));
  check "offset" (api_offset mh (z 2007) = Some (z 7));
  check "block_length" (api_block_length mh (z 2007) = Some (z 16));
  check "freeable" (api_freeable mh (z 2000) && not (api_freeable mh (z 2001)));
  check "freeable stack" (not (api_freeable mx (z 1000)));
  check "separated" (api_separated (z 0) (z 4) (z 4) (z 4) && not (api_separated (z 0) (z 5) (z 4) (z 4)));
  check "clamp" (zeq (api_clamp_size (z (-4))) (z 0));
  check "slice" (api_slice_valid [ z 2000 ] (mh @ mx) (z 2000) (z 16));
  check "temporal" (let (a, b) = api_temporal_reuse (z 0) (z 4096) (z 16) in a && b);
  (* 9. live defect: runtime_shadow_misaligned *)
  check "shadow verified" (api_shadow_access_ok (z 4096) (z 1));
  check "shadow upstream" (not (api_shadow_access_ok_upstream (z 4096) (z 1)));
  check "shadow aligned agree" (api_shadow_access_ok_upstream (z 4096) (z 8));
  (* 10. EacslFloat and live defect: float_literal_trunc *)
  let f01 = zs "4591870180174331904" in
  check "emit verified" (zeq (api_emit_literal f01) f01);
  check "emit upstream" (zeq (api_emit_literal_upstream f01) (zs "4591870180174323537"));
  check "feq verified" (api_c_feq f01 (api_emit_literal f01));
  check "feq upstream" (not (api_c_feq f01 (api_emit_literal_upstream f01)));
  check "g12"
    (let (n, d) = api_print_g12 (z 13421773) (z 134217728) in
     zeq (BigZ.mul n (zs "100000000000")) (BigZ.mul d (zs "10000000149")));
  check "f64_to_q"
    (match api_f64_to_q (zs "4602678819172646912") with
     | Some (n, d) -> zeq (BigZ.mul n (z 2)) d
     | None -> false);
  check "f32_to_q" (match api_f32_to_q (zs "1056964608") with Some (n, d) -> zeq (BigZ.mul n (z 2)) d | None -> false);
  check "neg zero real eq" (zeq (api_f64_eq_real (zs "9223372036854775808") (z 0)) (z 1));
  check "lt real" (zeq (api_f64_lt_real (z 0) (zs "4607182418800017408")) (z 1));
  check "nan" (api_f64_is_nan (zs "9221120237041090560") && not (api_f64_is_finite (zs "9221120237041090560")));
  check "trunc" (zeq (api_q_trunc (z (-27)) (z 10)) (z (-2)));
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("API_VERIFIED_OPS=" ^ string_of_int __VER_VALS__);
  print_endline ("API_UPSTREAM_OPS=" ^ string_of_int __UP_VALS__);
  print_endline "OCaml EACSL_CORE interface + smoke checks passed."
"""

sig_names = EACSL_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in EACSL_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: EACSL_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of EacslApi.v differ from EACSL_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
up_count = sum(1 for n in mli_names if n.endswith("_upstream"))
ver_count = len(mli_names) - up_count
code = (SMOKE
        .replace("__API_VALS__", str(len(mli_names)))
        .replace("__VER_VALS__", str(ver_count))
        .replace("__UP_VALS__", str(up_count)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  EACSL_CORE declares {len(sig_names)} api_* values ({ver_count} verified + {up_count} _upstream = EacslApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -c float_shim.ml
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml eacsl_core_rocq.mli eacsl_core_rocq.ml sig_check.ml -o sig_check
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
    "extracted/eacsl_core_rocq.ml",
    "extracted/eacsl_core_rocq.mli",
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
            for kind, prefix, suffix in (("refutations", "refute_buggy_", ""),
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
    "EacslCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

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
    "eacsl_build_warning_count": stage_warnings,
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
        "mode": "upstream_coq_compcert_3_18_eacsl",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Integers,Floats}, compcert.common.{Values,Memdata,Memory,Events}, "
                              "compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep})",
        "bridge_theorem_count": theorems_by_file["EacslCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["EacslCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("EacslCompCertBridge.")],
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
        "extracted/eacsl_core_rocq.ml",
        "extracted/eacsl_core_rocq.mli",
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
