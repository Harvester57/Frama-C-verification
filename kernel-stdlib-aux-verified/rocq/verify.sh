#!/usr/bin/env bash
# Offline verification of kernel-stdlib-aux-verified (Rocq 9.2, Track B):
# Frama-C 35.0~~dev (Bromine) Stage 47 (KernelStdlibAux_core):
#   1. Kernel Variadic AST translator (src/kernel/services/ast_transformations/variadic/)
#   2. Kernel shared analyses, filecheck, and AST printers
#      (src/kernel/services/analysis/, ast_queries/filecheck.ml, ast_printing/)
#   3. ACSL-annotated C99/POSIX standard library (share/libc/)
# proved against upstream CompCert 3.18 (Integers, Floats, Values, Memdata,
# Memory, Events, Ctypes, Cop, Clight, ClightBigstep) and Flocq 4.2.2
# (Core, IEEE754.Binary, IEEE754.Bits).
# Six gates; any failure exits non-zero and leaves rocq_report.json with
# "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
DIFF_REPORT="${KSA_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  KsaBase.v
  KsaVariadic.v
  KsaAnalysisCore.v
  KsaAnalysis.v
  KsaPrintingCore.v
  KsaPrinting.v
  KsaLibcCore.v
  KsaLibcMath.v
  KsaLibcPosix.v
  NegativeWitnesses.v
  KsaApi.v
  KsaCompCertBridge.v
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
    in_str = False
    while i < n:
        if depth == 0 and text[i] == '"':
            in_str = not in_str
            out.append(text[i])
            i += 1
        elif not in_str and i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif not in_str and i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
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

pat = re.compile(r"\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|Unsafe|bypass_check)\b")
sec_pat = re.compile(r"\b(Variable|Variables|Hypothesis|Hypotheses|Context)\b")
sec_open = re.compile(r"^\s*Section\s+([A-Za-z0-9_']+)\s*\.")
sec_close = re.compile(r"^\s*End\s+([A-Za-z0-9_']+)\s*\.")
section_decls = 0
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
    stack = []
    for lineno, line in enumerate(text.splitlines(), 1):
        mo = sec_open.match(line)
        if mo:
            stack.append(mo.group(1))
        mc = sec_close.match(line)
        if mc:
            if not stack or stack[-1] != mc.group(1):
                hits.append(f"{fname}:{lineno}: End {mc.group(1)} closes no open Section")
            else:
                stack.pop()
        for m in pat.finditer(line):
            if m.group(1) == "Admitted":
                admitted += 1
            hits.append(f"{fname}:{lineno}: {line.strip()}")
        for m in sec_pat.finditer(line):
            if stack:
                section_decls += 1
            else:
                hits.append(f"{fname}:{lineno}: top-level {m.group(1)}: {line.strip()}")
    if stack:
        hits.append(f"{fname}: unclosed Section {stack}")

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
        "section_scoped_declarations": section_decls,
        "files": len(files),
        "shim_sha256": shim_sha,
        "shim_identical_to_fval": shim_ref_checked,
    }) + chr(10),
    encoding="utf-8", newline=chr(10))
ref_note = "shims byte-identical to fval-verified" if shim_ref_checked else "shims audited locally"
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      f"({section_decls} Section-scoped Variable/Hypothesis lines, none at top level; "
      f"<=1500 LoC each, ASCII, LF, no tabs, no solver cache, no build output); {ref_note}.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 build via dune..."
cp -f dune dune-project "${ROCQ_FILES[@]}" "$WORK_DIR/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  dune build -j 4 --build-dir "$BUILD_DIR"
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
    in_str = False
    while i < n:
        if depth == 0 and text[i] == '"':
            in_str = not in_str
            out.append(text[i])
            i += 1
        elif not in_str and i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif not in_str and i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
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
    "KsaBase": "closed",
    "KsaVariadic": "closed",
    "KsaAnalysisCore": "closed",
    "KsaAnalysis": "closed",
    "KsaPrintingCore": "closed",
    "KsaPrinting": "closed",
    "KsaLibcCore": "closed",
    "KsaLibcMath": "reals",
    "KsaLibcPosix": "closed",
    "NegativeWitnesses": "closed",
    "KsaApi": "closed",
    "KsaCompCertBridge": "reals_compcert",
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
                   if not t.startswith("KsaCompCertBridge.")]
if core_not_closed:
    sys.exit(f"ERROR: core theorems outside KsaCompCertBridge depend on CompCert Events parameters: {core_not_closed}")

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every KernelStdlibAux_core file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking fresh extraction: zero Obj.magic / assert false / == / mutable refs / Rdefinitions / Classical, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name kernel_stdlib_aux_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce kernel_stdlib_aux_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/kernel_stdlib_aux_core_rocq.ml"),
    (sys.argv[3], "extracted/kernel_stdlib_aux_core_rocq.mli"),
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
                if p.name not in ("kernel_stdlib_aux_core_rocq.ml", "kernel_stdlib_aux_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 Rdefinitions, 0 Classical; "
      "fresh extraction byte-identical to extracted/kernel_stdlib_aux_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + extracted OCaml + KERNEL_STDLIB_AUX_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/kernel_stdlib_aux_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/kernel_stdlib_aux_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/kernel_stdlib_aux_core_rocq.mli" KsaApi.v <<'PY'
import pathlib, re, sys

KERNEL_STDLIB_AUX_CORE = """
api_zone_mem api_c_int_in_range
api_var_scanf_arg_dir api_var_scanf_arg_dir_upstream
api_var_type_scanf_format api_var_infer_scanf_spec
api_var_infer_scanf_spec_upstream api_var_static_string
api_var_static_string_upstream api_var_printf_s_precond
api_var_printf_s_precond_upstream api_var_printf_s_precond_plan
api_var_parse_precision_literal
api_var_parse_precision_literal_upstream api_var_scanf_ensures_init
api_var_scanf_ensures_init_upstream api_var_scanf_init_plan api_var_buffer_get
api_var_buffer_get_upstream api_var_parse_scanset
api_var_parse_scanset_upstream api_var_parse_scanf_spec
api_var_format_of_ikind api_var_format_of_ikind_upstream
api_var_va_start_find_vpar api_var_va_start_find_vpar_upstream
api_var_type_int_lm api_var_type_int_lm_upstream
api_var_funptr_compat api_var_funptr_compat_upstream
api_var_default_arg_promote api_var_dispatch_overload
api_ana_expand_destructors api_ana_expand_destructors_upstream
api_ana_switch_dispatch api_ana_may_overlap_lval
api_ana_may_overlap_lval_upstream api_ana_has_unseq_conflict
api_ana_has_unseq_conflict_upstream api_ana_find_offset
api_ana_find_offset_upstream api_ana_struct_size_aligned
api_ana_service_graph_compute api_ana_service_graph_compute_upstream
api_ana_exn_dispatch api_ana_exn_dispatch_upstream
api_ana_logic_deps_pred api_ana_logic_deps_pred_upstream
api_ana_loop_annot_target api_ana_loop_annot_target_upstream
api_ana_resolve_contract_label api_ana_resolve_contract_label_upstream
api_ana_filecheck_expr api_ana_filecheck_stmt
api_print_c_stmt api_print_c_stmt_upstream api_parse_c_stmt
api_print_lterm api_print_lterm_upstream api_parse_lterm api_eval_lterm
api_elide_if_goto api_elide_if_goto_upstream
api_encode_c_string api_encode_asm_string_upstream api_decode_c_string
api_unspec_seq_open api_unspec_seq_open_upstream api_scan_ghost_comment
api_needs_lexpr_inner_parens api_needs_lexpr_inner_parens_upstream
api_print_acsl_label api_print_acsl_label_upstream api_parse_acsl_label
api_fold_pand_chain api_fold_pand_chain_upstream
api_print_attrparam api_print_attrparam_upstream api_parse_attrparam
api_print_c_expr api_parse_c_expr api_print_acsl_pred api_parse_acsl_pred
api_libc_memset api_libc_memset_post api_libc_memset_post_upstream
api_libc_memchr_idx api_libc_memchr_idx_upstream
api_libc_ftell_post api_libc_ftell_post_upstream
api_libc_ungetc_post api_libc_ungetc_post_upstream
api_libc_fgetpos_post api_libc_fgetpos_post_upstream
api_libc_strnlen api_libc_strnlen_upstream
api_libc_strncat_len api_libc_strncat_len_upstream
api_libc_strtod_assigns api_libc_strtod_assigns_upstream
api_libc_strtol_cannot_convert_post api_libc_strtol_cannot_convert_post_upstream
api_libc5_assigns api_libc5_assigns_upstream
api_libc6_assigns api_libc6_assigns_upstream
api_libc_strcasecmp api_libc_strcasecmp_upstream
api_libc_isblank api_libc_isblank_upstream
api_libc_scanf_exec api_libc_scanf_exec_upstream
api_libc_imaxdiv_pre api_libc_imaxdiv_pre_upstream api_libc_imaxdiv_exec
api_libc_renameat_pre api_libc_renameat_pre_upstream
api_libc_perror_pre api_libc_perror_pre_upstream
api_math_f64_classify api_math_f32_classify
api_math_frexp_check_post api_math_frexp_check_post_upstream
api_math_frexp_b64_normal_bits
api_math_fmod_behaviors api_math_fmod_behaviors_upstream
api_math_sqrt_rounded_post api_math_sqrt_exact_eq_upstream
api_math_atan2_assigns api_math_atan2_assigns_upstream
api_math_expf_no_error_guard api_math_expf_no_error_guard_upstream
api_math_powf_finite_guard api_math_powf_finite_guard_upstream
api_math_finite_double api_math_finite_double_upstream
api_math_float_macro_kind api_math_float_macro_kind_upstream
api_fenv_fesetenv api_fenv_fesetenv_upstream
api_fenv_feupdateenv api_fenv_feupdateenv_upstream
api_fenv_fetestexcept api_fenv_fetestexcept_upstream
api_atomic_load api_atomic_load_upstream
api_atomic_store_size api_atomic_store_size_upstream
api_atomic_store_postinc api_atomic_store_postinc_upstream
api_atomic_be_cas_bytes api_atomic_be_cas_bytes_upstream
api_atomic_be_bytes_to_z
api_atomic_resolve_gcc_sym api_atomic_resolve_gcc_sym_upstream
api_posix_strftime_post api_posix_strftime_post_upstream
api_posix_clock_gettime_post api_posix_clock_gettime_post_upstream
api_posix_timegm_post api_posix_timegm_post_upstream
api_posix_ctime_r_assigns api_posix_ctime_r_assigns_upstream
api_posix_setitimer_post api_posix_setitimer_post_upstream
api_posix_recvmsg_post api_posix_recvmsg_post_upstream
api_posix_accept_assigns api_posix_accept_assigns_upstream
api_posix_getsockname_post api_posix_getsockname_post_upstream
api_posix_recv_post api_posix_recv_post_upstream
api_posix_getaddrinfo_post api_posix_getaddrinfo_post_upstream
api_posix_dup_post api_posix_dup_post_upstream
api_posix_getgroups_assigns api_posix_getgroups_assigns_upstream
api_posix_getopt_assigns api_posix_getopt_assigns_upstream
api_posix_getopt_long_pre api_posix_getopt_long_pre_upstream
api_posix_pthread_cond_wait_post api_posix_pthread_cond_wait_post_upstream
api_posix_pthread_mutex_lock_post api_posix_pthread_mutex_lock_post_upstream
api_posix_pthread_once_assigns api_posix_pthread_once_assigns_upstream
api_posix_pthread_sigmask_post api_posix_pthread_sigmask_post_upstream
api_posix_msgrcv_assigns api_posix_msgrcv_assigns_upstream
api_posix_utimensat_assigns api_posix_utimensat_assigns_upstream
api_posix_waitpid_post api_posix_waitpid_post_upstream
api_posix_sendfile_post api_posix_sendfile_post_upstream
api_posix_pselect_const_pre api_posix_pselect_const_pre_upstream
api_posix_setrlimit_assigns api_posix_setrlimit_assigns_upstream
""".split()

SMOKE = r"""
module BigZ = Z
open Kernel_stdlib_aux_core_rocq

let z = BigZ.of_int
let z64 s = BigZ.of_string s
let bs s = List.init (String.length s) (fun i -> z (Char.code s.[i]))
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* Base helpers *)
  check "Base CIKInt range" (api_c_int_in_range CIKInt (z 42));
  check "Base CIKUChar rejects -1" (not (api_c_int_in_range CIKUChar (z (-1))));

  (* Pillar 1: Variadic (KSA-VAR-04 __int128 crash, KSA-VAR-06 %zd/%tu signedness) *)
  check "Variadic %zd verified signed long"
    (api_var_type_int_lm LMz SC_d = Some CIKLong);
  check "Variadic %zd upstream unsigned long"
    (api_var_type_int_lm_upstream LMz SC_d = Some CIKULong);
  check "Variadic %tu verified unsigned long"
    (api_var_type_int_lm LMt SC_u = Some CIKULong);
  check "Variadic %tu upstream signed long"
    (api_var_type_int_lm_upstream LMt SC_u = Some CIKLong);
  check "Variadic __int128 verified no crash"
    (match api_var_format_of_ikind CIKInt128 with KErr KErrCrash -> false | _ -> true);
  check "Variadic __int128 upstream crashes"
    (api_var_format_of_ikind_upstream CIKInt128 = KErr KErrCrash);
  check "Variadic #412 printf_s_precond_plan PStar"
    (api_var_printf_s_precond_plan PStar =
       VPlanAnd (VPlanOr (VPlanPrecLtZero, VPlanValidReadNStringDyn),
                 VPlanOr (VPlanPrecGeZero, VPlanValidReadString)));
  check "Variadic #412 scanf_init_plan %n omits"
    (api_var_scanf_init_plan true false true (z 0) = (None, z 0));
  check "Variadic #412 scanf_init_plan guards result"
    (api_var_scanf_init_plan true false false (z 0) =
       (Some (VPlanOr (VPlanResLe (z 0), VPlanInitialized)), z 1));

  (* Pillar 2: Analysis (KSA-ANA-02 field faddrof aliasing) *)
  let lv_field = LVar (z 1, false, OField (z 2, true, true, false, ONoOffset)) in
  let lv_mem = LMem (z 10, ONoOffset) in
  check "Analysis verified field faddrof overlaps mem"
    (api_ana_may_overlap_lval lv_field lv_mem);
  check "Analysis upstream ignores field faddrof"
    (not (api_ana_may_overlap_lval_upstream lv_field lv_mem));

  (* Pillar 3: Printing (KSA-PRINT-04 Asm C-escape, KSA-PRINT-05 ghost comment) *)
  let asm_in = [ z 128; z 65 ] in
  check "Printing verified C escape roundtrip"
    (api_decode_c_string (api_encode_c_string asm_in) = KOk asm_in);
  check "Printing upstream OCaml escape diverges"
    (api_encode_asm_string_upstream asm_in <> api_encode_c_string asm_in);
  check "Printing verified ghost unspec_seq emits brace only"
    (api_unspec_seq_open true true true = bs "{");
  check "Printing upstream ghost unspec_seq emits comment"
    (api_unspec_seq_open_upstream true true true = bs "{ /* sequence */");

  (* Pillar 4: Libc Core (KSA-LIBC-CORE-07 isblank('\n'), KSA-LIBC-CORE-08 imaxdiv) *)
  check "LibcCore verified isblank('\\n') = 0"
    (BigZ.equal (api_libc_isblank (z 10)) (z 0));
  check "LibcCore upstream isblank('\\n') <> 0"
    (not (BigZ.equal (api_libc_isblank_upstream (z 10)) (z 0)));
  check "LibcCore verified imaxdiv(0, -1) allowed"
    (api_libc_imaxdiv_pre (z 0) (z (-1)));
  check "LibcCore upstream imaxdiv(0, -1) rejected"
    (not (api_libc_imaxdiv_pre_upstream (z 0) (z (-1))));

  (* Pillar 5: Libc Math / Fenv / Atomic (KSA-MATH-05, KSA-FENV-01, KSA-ATOMIC-01) *)
  let dbl_max_bits = z64 "9218868437227405311" in (* 0x7fefffffffffffff *)
  check "LibcMath verified __finite(DBL_MAX) = true"
    (api_math_finite_double dbl_max_bits);
  check "LibcMath upstream __finite(DBL_MAX) = false"
    (not (api_math_finite_double_upstream dbl_max_bits));
  check "LibcMath verified sqrtf(2) half-ulp bracket ok"
    (api_math_sqrt_rounded_post (z 2) (z 1) (z 11863283) (z 8388608));
  check "LibcMath verified sqrtf(2)+1ulp rejected"
    (not (api_math_sqrt_rounded_post (z 2) (z 1) (z 11863284) (z 8388608)));
  check "LibcFenv verified fetestexcept(hw=7, 0) = 0"
    (BigZ.equal (api_fenv_fetestexcept (z 7) (z 0)) (z 0));
  check "LibcFenv upstream fetestexcept(hw=7, 0) <> 0"
    (not (BigZ.equal (api_fenv_fetestexcept_upstream (z 7) (z 0)) (z 0)));
  check "LibcAtomic verified store_size uses pointee size"
    (BigZ.equal (api_atomic_store_size (z 8) (z 1)) (z 1));
  check "LibcAtomic upstream store_size uses pointer size"
    (BigZ.equal (api_atomic_store_size_upstream (z 8) (z 1)) (z 8));

  (* Pillar 6: Libc POSIX (KSA-POSIX-01 strftime, KSA-POSIX-03 dup) *)
  check "LibcPosix verified strftime(max=0, res=0) ok"
    (api_posix_strftime_post (z 0) (z 0));
  check "LibcPosix upstream strftime(max=0, res=0) false"
    (not (api_posix_strftime_post_upstream (z 0) (z 0)));
  check "LibcPosix verified dup(fildes=5 -> res=3) ok"
    (api_posix_dup_post (z 3));
  check "LibcPosix upstream dup(fildes=5 -> res=3) false"
    (not (api_posix_dup_post_upstream (z 5) (z 3)));

  ignore (bs "ok");
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("API_VERIFIED_OPS=" ^ string_of_int __VER_VALS__);
  print_endline ("API_UPSTREAM_OPS=" ^ string_of_int __UP_VALS__);
  print_endline "OCaml KERNEL_STDLIB_AUX_CORE interface + smoke checks passed."
"""

sig_names = KERNEL_STDLIB_AUX_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in KERNEL_STDLIB_AUX_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: KERNEL_STDLIB_AUX_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of KsaApi.v differ from KERNEL_STDLIB_AUX_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
up_count = sum(1 for n in mli_names if n.endswith("_upstream"))
ver_count = len(mli_names) - up_count
code = (SMOKE
        .replace("__API_VALS__", str(len(mli_names)))
        .replace("__VER_VALS__", str(ver_count))
        .replace("__UP_VALS__", str(up_count)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  KERNEL_STDLIB_AUX_CORE declares {len(sig_names)} api_* values ({ver_count} verified + {up_count} _upstream = KsaApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml kernel_stdlib_aux_core_rocq.mli kernel_stdlib_aux_core_rocq.ml sig_check.ml -o sig_check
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
    in_str = False
    while i < n:
        if depth == 0 and text[i] == '"':
            in_str = not in_str
            out.append(text[i])
            i += 1
        elif not in_str and i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif not in_str and i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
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
    "extracted/kernel_stdlib_aux_core_rocq.ml",
    "extracted/kernel_stdlib_aux_core_rocq.mli",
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
allowed_nw = set(assump["classes"]["closed"])
not_allowed_nw = [t for t in nw_thms if "NegativeWitnesses." + t not in allowed_nw]
if not_allowed_nw:
    sys.exit(f"ERROR: NegativeWitnesses theorems are not Closed under the global context: {not_allowed_nw}")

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
    sys.exit("ERROR: NegativeWitnesses.v has no WITNESS entries")

for n_ in notes:
    print("  NOTE: " + n_)

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

bridge_counts = assump["class_counts_by_file"].get(
    "KsaCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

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
    "ksa_build_warning_count": stage_warnings,
    "admitted_count": holes["admitted_count"],
    "section_scoped_declarations": holes["section_scoped_declarations"],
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
        "mode": "upstream_coq_compcert_3_18_kernel_stdlib_aux",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Coqlib,Maps,Integers,Floats}, "
                              "compcert.common.{AST,Values,Memdata,Memory,Events}, "
                              "compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}) "
                              "and Flocq 4.2.2 (Core, IEEE754.Binary, IEEE754.Bits)",
        "bridge_theorem_count": theorems_by_file["KsaCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["KsaCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("KsaCompCertBridge.")],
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
        "extracted/kernel_stdlib_aux_core_rocq.ml",
        "extracted/kernel_stdlib_aux_core_rocq.mli",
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
