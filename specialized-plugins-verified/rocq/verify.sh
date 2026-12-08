#!/usr/bin/env bash
# Offline verification of specialized-plugins-verified (Rocq 9.2, Track B):
# Frama-C 35.0~~dev (commit 438c6df4c2) Aorai, Instantiate, ACSL-Importer,
# Inout, Callgraph, Loop Analysis, Nonterm, Volatile, Security Slicing, and
# Constant Propagation plug-ins, proved against upstream CompCert 3.18
# (Integers, Floats, Values, Memory, Cop, Clight, ClightBigstep) in the
# Flocq 4.2.2 / CompCert 3.18 stack.
# Six gates; any failure exits non-zero and leaves rocq_report.json with
# "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
DIFF_REPORT="${SP_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  SpBase.v
  SpAorai.v
  SpAoraiProof.v
  SpInstantiate.v
  SpAcslImporter.v
  SpInoutCallgraph.v
  SpLoopAnalysis.v
  SpNontermMisc.v
  NegativeWitnesses.v
  SpecializedPluginsApi.v
  SpecializedPluginsCompCertBridge.v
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

rm -f rocq_report.json axiom_coverage.json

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

pat = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit)\b")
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
  timeout 1800 dune build -j 4 --build-dir "$BUILD_DIR"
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
echo "[3/6] Verifying Print Assumptions outputs (strict three-class audit against every Theorem and Corollary)..."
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
    theorems += [f"{mod}.{t}" for t in re.findall(r"^\s*(?:Theorem|Corollary)\s+([A-Za-z0-9_']+)", text, re.M)]
if re.search(r"^\s*(?:Theorem|Corollary)\s", extract_text, re.M):
    sys.exit("ERROR: Extract.v must not state theorems")
missing = sorted(set(theorems) - set(directives))
extra = sorted(set(directives) - set(theorems))
if missing or extra:
    print("ERROR: Print Assumptions directives do not match the Theorem/Corollary set:")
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
    "ProofIrrelevance.proof_irrelevance",
}
UPSTREAM_COMPCERT_PARAMETERS = {
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
    "Mem.mem_inj",
    "Events.builtin_enabled",
    "Clight.extcall_sem",
}
FILE_MAX_CLASS = {
    "SpBase": "closed",
    "SpAorai": "closed",
    "SpAoraiProof": "closed",
    "SpInstantiate": "closed",
    "SpAcslImporter": "closed",
    "SpInoutCallgraph": "closed",
    "SpLoopAnalysis": "closed",
    "SpNontermMisc": "closed",
    "NegativeWitnesses": "closed",
    "SpecializedPluginsApi": "closed",
    "SpecializedPluginsCompCertBridge": "reals_compcert",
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
per_theorem = {}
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
    per_theorem[thm] = {"class": cls, "axioms": sorted(axs)}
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
                   if not t.startswith("SpecializedPluginsCompCertBridge.")]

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
    "per_theorem": per_theorem,
    "zero_compcert_parameters_core": not core_not_closed,
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
pathlib.Path("axiom_coverage.json").write_text(
    json.dumps({
        "assumptions_checked": len(directives),
        "closed_count": len(classes["closed"]),
        "reals_count": len(classes["reals"]),
        "reals_compcert_count": len(classes["reals_compcert"]),
        "unexpected_axioms": [],
        "class_counts_by_file": by_file,
        "per_theorem": per_theorem,
    }, indent=2) + chr(10),
    encoding="utf-8",
    newline=chr(10),
)
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every SpecializedPlugins_core file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert parameters; "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking fresh extraction: zero Obj.magic / assert false / == / mutable refs / Rdefinitions / Classical, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name specialized_plugins_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce specialized_plugins_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/specialized_plugins_core_rocq.ml"),
    (sys.argv[3], "extracted/specialized_plugins_core_rocq.mli"),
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
                if p.name not in ("specialized_plugins_core_rocq.ml", "specialized_plugins_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 Rdefinitions, 0 Classical; "
      "fresh extraction byte-identical to extracted/specialized_plugins_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + extracted OCaml + SPECIALIZED_PLUGINS_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/specialized_plugins_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/specialized_plugins_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/specialized_plugins_core_rocq.mli" SpecializedPluginsApi.v <<'PY'
import pathlib, re, sys

SPECIALIZED_PLUGINS_CORE = """
api_b3_and api_b3_or api_b3_not
api_aorai_swap_rel api_aorai_contradict_rel api_aorai_simplify_clauses
api_aorai_positive_call_ret api_aorai_simplify_cond api_aorai_eval_rel_init
api_aorai_included_range api_aorai_merge_range api_aorai_join_range
api_aorai_compose_range api_aorai_exit_loops api_aorai_post_guard
api_aorai_loop_inv_label api_aorai_mk_loop_inv_eq api_aorai_default_trans
api_aorai_parse_sub_left api_aorai_sync_step
api_inst_memmove_post api_inst_memset_aligned api_inst_memset_assigns_bytes
api_inst_memset_byte_val api_inst_memcmp_iff api_inst_calloc_count
api_inst_never_allocable api_inst_can_specialize
api_acsl_unroll_for api_acsl_resolve_var api_acsl_merge_funspec
api_acsl_resolve_includes api_acsl_resolve_markup
api_inout_nonterm_subcall api_inout_compound_init api_inout_add_read
api_inout_add_out api_inout_derefs api_inout_asm api_inout_asm_raw_inputs
api_inout_eval
api_cg_subgraph api_cg_service_roots api_cg_is_uncalled_leaf
api_cg_prune_uncalled api_cg_nb_calls
api_loop_not_cond api_loop_store_transfer api_loop_no_wrap_check
api_loop_bound_compute api_region_compile_preds api_region_compile_fuel
api_nonterm_analyze api_nonterm_call_status
api_vol_match_lpath api_vol_rewrite_instr
api_sec_slice_bwd api_sec_slice_fwd api_sec_handle_top
api_cp_fold_expr api_cp_format_float api_cp_parse_float
api_cp_guard_fold api_cp_fold_verified
api_aorai_swap_rel_upstream api_aorai_contradict_rel_upstream
api_aorai_simplify_clauses_upstream api_aorai_positive_call_ret_upstream
api_aorai_eval_rel_init_upstream api_aorai_included_range_upstream
api_aorai_join_range_upstream api_aorai_exit_loops_upstream
api_aorai_post_guard_upstream api_aorai_loop_inv_label_upstream
api_aorai_mk_loop_inv_eq_upstream api_aorai_default_trans_upstream
api_aorai_parse_sub_right_upstream api_aorai_sync_step_upstream
api_inst_memmove_post_upstream api_inst_memset_aligned_upstream
api_inst_memset_byte_val_upstream api_inst_memcmp_iff_upstream
api_inst_calloc_count_upstream api_inst_never_allocable_upstream
api_inst_can_specialize_upstream
api_acsl_unroll_for_upstream api_acsl_resolve_var_upstream
api_acsl_merge_funspec_upstream api_acsl_resolve_includes_upstream
api_acsl_resolve_markup_upstream
api_inout_nonterm_subcall_upstream api_inout_compound_init_upstream
api_inout_add_out_upstream api_inout_derefs_upstream
api_inout_asm_upstream api_inout_asm_raw_inputs_upstream
api_cg_subgraph_upstream api_cg_service_roots_upstream
api_cg_is_uncalled_leaf_upstream api_cg_prune_uncalled_upstream
api_cg_nb_calls_upstream
api_loop_not_cond_upstream api_loop_store_transfer_upstream
api_loop_no_wrap_check_upstream api_loop_bound_compute_upstream
api_region_compile_preds_upstream api_region_step_upstream
api_nonterm_analyze_upstream api_nonterm_call_status_upstream
api_vol_match_lpath_upstream api_vol_rewrite_instr_upstream
api_sec_slice_upstream api_sec_handle_top_upstream
api_cp_fold_expr_upstream api_cp_format_float_upstream
api_cp_guard_fold_upstream
""".split()

SMOKE = r"""
module BigZ = Z
open Specialized_plugins_core_rocq

let z = BigZ.of_int
let z_mem_l x zs = List.exists (fun y -> BigZ.equal x y) zs
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* 1. Aorai (SP-01, SP-05) *)
  let a1 = ((RLt, ATConst (z 0)), ATConst (z 1)) in
  let a2 = ((RLe, ATConst (z 0)), ATConst (z 1)) in
  check "SP-01 fixed" (not (api_aorai_contradict_rel a1 a2));
  check "SP-01 upstream" (api_aorai_contradict_rel_upstream a1 a2);
  check "SP-05 fixed" (not (api_aorai_included_range (RUnbounded (z 0)) (RUnbounded (z 5))));
  check "SP-05 upstream" (api_aorai_included_range_upstream (RUnbounded (z 0)) (RUnbounded (z 5)));

  (* 2. Instantiate (SP-10, SP-12, SP-13) *)
  let m_pre i = if BigZ.equal i (z 0) then z 10 else if BigZ.equal i (z 1) then z 20 else z 30 in
  let m_post i = if BigZ.equal i (z 1) then z 10 else if BigZ.equal i (z 2) then z 20 else m_pre i in
  check "SP-10 fixed" (api_inst_memmove_post m_pre m_post (z 1) (z 0) (z 1) (z 2));
  check "SP-10 upstream" (not (api_inst_memmove_post_upstream m_post (z 1) (z 0) (z 1) (z 2)));
  check "SP-12 fixed" (not (api_inst_memcmp_iff CTFloat));
  check "SP-12 upstream" (api_inst_memcmp_iff_upstream CTFloat);
  check "SP-13 fixed" (api_inst_never_allocable (z 10) (z (-1)));
  check "SP-13 upstream" (not (api_inst_never_allocable_upstream (z 10) (z (-1))));

  (* 3. ACSL-Importer (SP-16, SP-17) *)
  let gs = [ { ag_tu = z 1; ag_name = z 100; ag_link = LinkExtern; ag_vid = z 10 } ] in
  let fn = { af_tu = z 1; af_formals = []; af_locals = [ { al_name = z 100; al_vid = z 20 } ]; af_c_labels = [] } in
  check "SP-16 fixed" (api_acsl_resolve_var false gs fn LblPre0 (z 100) = Some (z 10));
  check "SP-16 upstream" (api_acsl_resolve_var_upstream false gs fn LblPre0 (z 100) = Some (z 20));
  check "SP-17 fixed" (match api_acsl_resolve_includes [ (z 1, [ z 1 ]) ] (z 1) with AcslErr (ErrIncludeCycle _) -> true | _ -> false);
  check "SP-17 upstream" (api_acsl_resolve_includes_upstream 5 [ (z 1, [ z 1 ]) ] (z 1) = UpDiverge);

  (* 4. Inout (SP-18, SP-20) *)
  let st18 = { os_over_in = []; os_under_out = []; os_over_out = [ z 1 ]; os_nonterm_in = [] } in
  check "SP-18 fixed" (z_mem_l (z 1) (api_inout_nonterm_subcall st18 [ z 1 ]).os_nonterm_in);
  check "SP-18 upstream" (not (z_mem_l (z 1) (api_inout_nonterm_subcall_upstream st18 [ z 1 ]).os_nonterm_in));
  let st20_empty = { os_over_in = []; os_under_out = []; os_over_out = []; os_nonterm_in = [] } in
  let st20_f = api_inout_add_read [ z 7 ] (api_inout_add_out [ z 7 ] [] true [ z 7 ] [] st20_empty) in
  let st20_u = api_inout_add_read [ z 7 ] (api_inout_add_out_upstream true [ z 7 ] [] st20_empty) in
  check "SP-20 fixed" (z_mem_l (z 7) st20_f.os_over_in);
  check "SP-20 upstream" (not (z_mem_l (z 7) st20_u.os_over_in));

  (* 5. Callgraph (SP-22, SP-23) *)
  let g22 = { dg_nodes = [ z 1; z 2 ]; dg_edges = [ (z 1, z 2) ] } in
  check "SP-22 fixed" (z_mem_l (z 2) (api_cg_subgraph g22 [ z 2 ]).dg_nodes);
  check "SP-22 upstream" (match api_cg_subgraph_upstream g22 [ z 2 ] with Some sg -> not (z_mem_l (z 2) sg.dg_nodes) | None -> false);
  check "SP-23 fixed" (api_cg_nb_calls g22 = 1);
  check "SP-23 upstream" (api_cg_nb_calls_upstream g22 = 0);

  (* 6. Loop Analysis (SP-24, SP-25) *)
  check "SP-24 fixed" (api_loop_not_cond RLt = RGe);
  check "SP-24 upstream" (api_loop_not_cond_upstream RLt = RGt);
  check "SP-25 fixed" (not (api_loop_no_wrap_check W8 false None (z 0) (z 1) (z 300)));
  check "SP-25 upstream" (api_loop_no_wrap_check_upstream W8 false None (z 0) (z 1) (z 300));

  (* 7. Nonterm (SP-29) *)
  check "SP-29 fixed" (api_nonterm_call_status true false true false false false = NTCNonTerm);
  check "SP-29 upstream" (api_nonterm_call_status_upstream true false true false false false = NTCTerminates);

  (* 8. Volatile (SP-30) *)
  let ty_vi = { vqt_const = false; vqt_vol = true; vqt_base = VBTInt } in
  let b30 = { vb_path = VPDeref (VPVar (z 1)); vb_type = ty_vi; vb_read_hook = Some (z 10); vb_write_hook = None } in
  check "SP-30 fixed" (not (api_vol_match_lpath false (VPVar (z 1)) ty_vi b30));
  check "SP-30 upstream" (api_vol_match_lpath_upstream (VPVar (z 1)) b30);

  (* 9. Security Slicing (SP-32, SP-33) *)
  let g32 = { ipdg_nodes = [ z 1; z 2; z 3 ];
              ipdg_status = PdgExact [ { ie_src = z 1; ie_dst = z 2; ie_kind = EDAddr };
                                       { ie_src = z 2; ie_dst = z 3; ie_kind = EDData } ] } in
  check "SP-32 fixed" (z_mem_l (z 1) (api_sec_slice_bwd g32 [ z 3 ]));
  check "SP-32 upstream" (not (z_mem_l (z 1) (api_sec_slice_upstream false g32 [ z 3 ])));
  let g33 = { ipdg_nodes = [ z 1; z 2 ]; ipdg_status = PdgTop } in
  check "SP-33 fixed" (api_sec_handle_top g33 true [ z 1 ] = SecSlice [ z 1; z 2 ]);
  check "SP-33 upstream" (api_sec_handle_top_upstream g33 true [ z 1 ] = SecCrashTop);

  (* 10. Constant Propagation (SP-34, SP-35, SP-36) *)
  let e34 = CPEBinop (CPBMul, CPEVar (z 1, true), CPEConst (CPInt (z 0))) in
  check "SP-34 fixed" (api_cp_fold_expr e34 (Some (CPInt (z 0))) = e34);
  check "SP-34 upstream" (api_cp_fold_expr_upstream e34 (Some (CPInt (z 0))) = CPEConst (CPInt (z 0)));
  check "SP-35 fixed" (api_cp_format_float (z 0) false = None);
  check "SP-35 upstream" (api_cp_format_float_upstream (z 0) false = Some CFLInvalidInf);
  check "SP-36 fixed" (api_cp_guard_fold false (CPPtr (false, z 0, z 0)) = CPNoFold);
  check "SP-36 upstream" (api_cp_guard_fold_upstream false false (CPPtr (false, z 0, z 0)) = CPCrashDivZero);

  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("API_VERIFIED_OPS=" ^ string_of_int __VER_VALS__);
  print_endline ("API_UPSTREAM_OPS=" ^ string_of_int __UP_VALS__);
  print_endline "OCaml SPECIALIZED_PLUGINS_CORE interface + smoke checks passed."
"""

sig_names = SPECIALIZED_PLUGINS_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in SPECIALIZED_PLUGINS_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: SPECIALIZED_PLUGINS_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of SpecializedPluginsApi.v differ from SPECIALIZED_PLUGINS_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
up_count = sum(1 for n in mli_names if n.endswith("_upstream"))
ver_count = len(mli_names) - up_count
code = (SMOKE
        .replace("__API_VALS__", str(len(mli_names)))
        .replace("__VER_VALS__", str(ver_count))
        .replace("__UP_VALS__", str(up_count)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  SPECIALIZED_PLUGINS_CORE declares {len(sig_names)} api_* values ({ver_count} verified + {up_count} _upstream = SpecializedPluginsApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml specialized_plugins_core_rocq.mli specialized_plugins_core_rocq.ml sig_check.ml -o sig_check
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
    theorems_by_file[fname] = len(re.findall(r"^\s*(?:Theorem|Corollary)\s+", text, re.M))
    lemmas_by_file[fname] = len(re.findall(r"^\s*Lemma\s+", text, re.M))

ocaml_files = [
    "zarith_shim.ml",
    "extracted/specialized_plugins_core_rocq.ml",
    "extracted/specialized_plugins_core_rocq.mli",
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
nw_thms = re.findall(r"^\s*(?:Theorem|Corollary)\s+([A-Za-z0-9_']+)", nw_text, re.M)
allowed_nw = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_allowed_nw = [t for t in nw_thms if "NegativeWitnesses." + t not in allowed_nw]
if not_allowed_nw:
    sys.exit(f"ERROR: NegativeWitnesses theorems depend on a CompCert parameter: {not_allowed_nw}")

entries = re.findall(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,/-]+)\s+diff=([A-Za-z0-9_-]+)\s*$",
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
    st = re.search(r"^\s*(?:Theorem|Corollary)\s+" + re.escape(name) + r"\s*:(.*?)^\s*Proof\.",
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
if unbacked and diff_path.is_file():
    for u in unbacked:
        print(f"ERROR: classified as a live defect (class=bug), not confirmed by diff_report.json: {u}")
    sys.exit(1)
for u in unbacked:
    notes.append(f"classified as a live defect, not confirmed by diff_report.json: {u}")

for n_ in notes:
    print("  NOTE: " + n_)

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

bridge_counts = assump["class_counts_by_file"].get(
    "SpecializedPluginsCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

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
    "specialized_plugins_build_warning_count": stage_warnings,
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
        "mode": "upstream_coq_compcert_3_18_specialized_plugins",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Coqlib,Maps,Integers,Floats}, compcert.common.{AST,Values,Events,Memory,Globalenvs}, compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep})",
        "bridge_theorem_count": theorems_by_file["SpecializedPluginsCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["SpecializedPluginsCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("SpecializedPluginsCompCertBridge.")],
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
        "extracted/specialized_plugins_core_rocq.ml",
        "extracted/specialized_plugins_core_rocq.mli",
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
