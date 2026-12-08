#!/usr/bin/env bash
# Offline verification of from-pdg-slicing-verified (Rocq 9.2, Track B):
# Frama-C 35.0~~dev (commit 438c6df4c2) From (Functionwise & Callwise),
# PDG, Slicing, Sparecode, Impact, and Scope plug-ins, proved against
# upstream CompCert 3.18 (Integers, Values, Memory, Cop, Clight, ClightBigstep)
# in the Flocq 4.2.2 / CompCert 3.18 stack.
# Six gates; any failure exits non-zero and leaves rocq_report.json with
# "status": "failed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
DIFF_REPORT="${FPS_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  FpsBase.v
  FpsFrom.v
  FpsFromProof.v
  FpsPdg.v
  FpsSlicing.v
  FpsImpactScope.v
  NegativeWitnesses.v
  FromPdgSlicingApi.v
  FromPdgSlicingCompCertBridge.v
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
    "FpsBase": "closed",
    "FpsFrom": "closed",
    "FpsFromProof": "closed",
    "FpsPdg": "closed",
    "FpsSlicing": "closed",
    "FpsImpactScope": "closed",
    "NegativeWitnesses": "closed",
    "FromPdgSlicingApi": "closed",
    "FromPdgSlicingCompCertBridge": "reals_compcert",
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
                   if not t.startswith("FromPdgSlicingCompCertBridge.")]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every FromPdgSlicing_core file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert parameters; "
    "0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking fresh extraction: zero Obj.magic / assert false / == / mutable refs / Rdefinitions / Classical, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name from_pdg_slicing_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce from_pdg_slicing_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/from_pdg_slicing_core_rocq.ml"),
    (sys.argv[3], "extracted/from_pdg_slicing_core_rocq.mli"),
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
                if p.name not in ("from_pdg_slicing_core_rocq.ml", "from_pdg_slicing_core_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 Rdefinitions, 0 Classical; "
      "fresh extraction byte-identical to extracted/from_pdg_slicing_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + extracted OCaml + FROM_PDG_SLICING_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/from_pdg_slicing_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/from_pdg_slicing_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/from_pdg_slicing_core_rocq.mli" FromPdgSlicingApi.v <<'PY'
import pathlib, re, sys

FROM_PDG_SLICING_CORE = """
api_eval_expr api_exec_stmt
api_from_stmt api_from_dep_zone api_from_array_init api_from_prototype
api_from_compose api_from_substitute api_from_bind api_from_recursive
api_callwise_indirect_merge api_callwise_return
api_cfg_preds api_pdom_compute api_ctrl_dpd api_pdg_state_merge
api_pdg_write_range api_pdg_backward_slice api_pdg_forward_impact
api_pdg_call_ctrl_edges api_pdg_spec_ret_deps api_pdg_nodes_at_stmt
api_pdg_sig_merge
api_mark_make api_mark_is_data api_mark_is_addr api_mark_merge api_mark_minus
api_slice_stmt api_needed_vars api_prune_call_params api_prune_globals
api_sparecode_annot_visible api_slicing_propagate_inimpl api_slice_rd_zone
api_postcond_visible
api_impact_filter api_impact_add_todo api_impact_downward_inimpl
api_impact_call_out api_impact_outputs api_datascope_transfer
api_datascope_rm_asserts api_zones_compound_init api_zones_process_call
api_zones_combine api_defs_ascend
api_from_array_init_upstream api_from_prototype_upstream
api_from_recursive_upstream api_from_bind_upstream
api_callwise_indirect_merge_upstream api_callwise_return_upstream
api_cfg_preds_upstream api_pdg_init_upstream
api_pdg_call_ctrl_edges_upstream api_pdg_spec_ret_deps_upstream
api_pdg_nodes_at_stmt_upstream api_pdg_sig_merge_upstream
api_prune_call_params_upstream api_sparecode_annot_visible_upstream
api_slicing_propagate_inimpl_upstream api_slice_rd_zone_upstream
api_postcond_visible_upstream api_mark_is_data_upstream
api_mark_is_addr_upstream api_impact_filter_upstream
api_impact_downward_inimpl_upstream api_impact_add_todo_upstream
api_impact_call_out_upstream api_datascope_rm_asserts_upstream
api_datascope_bw_transfer_upstream api_zones_compound_init_upstream
api_zones_process_call_upstream api_zones_combine_upstream
""".split()

SMOKE = r"""
module BigZ = Z
open From_pdg_slicing_core_rocq

let z = BigZ.of_int
let no_vol _ = false
let z_mem_l x zs = List.exists (fun y -> BigZ.equal x y) zs
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* FPS-01: array CompoundInit *)
  let inits = [ (0, EVar (z 1)); (1, EConst (z 0)) ] in
  (match api_from_array_init no_vol [] (z 10) 2 inits (FM_Map []) with
   | FM_Map m -> check "FPS-01 fixed" (z_mem_l (z 1) (api_from_dep_zone no_vol m (z 10)))
   | _ -> check "FPS-01 fixed map" false);
  (match api_from_array_init_upstream no_vol [] (z 10) 2 inits (FM_Map []) with
   | FM_Map m -> check "FPS-01 upstream" (not (z_mem_l (z 1) (api_from_dep_zone no_vol m (z 10))))
   | _ -> check "FPS-01 upstream map" false);
  (* FPS-02: prototype assigns overlap *)
  let cs = [ { ac_over = [ z 1 ]; ac_under = [ z 1 ]; ac_from = [ z 4 ] };
             { ac_over = [ z 1; z 2 ]; ac_under = []; ac_from = [ z 3 ] } ] in
  (match api_from_prototype no_vol cs with
   | FM_Map m -> check "FPS-02 fixed" (z_mem_l (z 3) (api_from_dep_zone no_vol m (z 1)))
   | _ -> check "FPS-02 fixed map" false);
  (match api_from_prototype_upstream cs with
   | FM_Map m -> check "FPS-02 upstream" (not (z_mem_l (z 3) (api_from_dep_zone no_vol m (z 1))))
   | _ -> check "FPS-02 upstream map" false);
  (* FPS-03: recursion *)
  let bs = { fs_mem = FM_Top; fs_ret = { d_data = [ z 2 ]; d_indirect = [] } } in
  check "FPS-03 fixed" ((api_from_recursive true bs).fs_mem = FM_Top);
  check "FPS-03 upstream" ((api_from_recursive_upstream true bs).fs_mem <> FM_Top);
  (* FPS-04: volatile strong update *)
  let is_v l = BigZ.equal l (z 1) in
  (match api_from_bind is_v true (FM_Map []) [ z 1 ] { d_data = []; d_indirect = [] } with
   | FM_Map m -> check "FPS-04 fixed" (z_mem_l (z 1) (api_from_dep_zone is_v m (z 1)))
   | _ -> check "FPS-04 fixed map" false);
  (* FPS-05: callwise *)
  let callees = [ ([ (z 101, { d_data = [ z 1 ]; d_indirect = [] }) ], { d_data = [ z 101 ]; d_indirect = [] });
                  ([ (z 102, { d_data = [ z 2 ]; d_indirect = [] }) ], { d_data = [ z 102 ]; d_indirect = [] }) ] in
  let cw_fix = api_callwise_indirect_merge callees in
  let cw_up = api_callwise_indirect_merge_upstream callees in
  check "FPS-05 fixed" (not (z_mem_l (z 101) cw_fix.d_data));
  check "FPS-05 upstream" (z_mem_l (z 101) cw_up.d_data);
  check "FPS-05 nonterm fixed" ((api_callwise_return false (FM_Map []) { d_data = []; d_indirect = [] }).fs_mem = FM_Bottom);
  check "FPS-05 nonterm upstream" ((api_callwise_return_upstream true false (FM_Map []) { d_data = []; d_indirect = [] }).fs_mem <> FM_Bottom);
  (* FPS-06: PDG postdom preds *)
  let g = { cfg_nodes = [ z 1; z 2; z 3; z 4 ]; cfg_exit = z 4;
            cfg_edges = [ (z 1, z 2); (z 1, z 3); (z 2, z 2); (z 2, z 4); (z 3, z 4) ] } in
  check "FPS-06 fixed" (z_mem_l (z 1) (api_cfg_preds g (z 2)));
  check "FPS-06 upstream" (not (z_mem_l (z 1) (api_cfg_preds_upstream (fun u -> BigZ.equal u (z 2)) (fun u -> if BigZ.equal u (z 2) then [ z 2 ] else []) g (z 2))));
  (* FPS-07..11: PDG init, call_ctrl, spec_ret, block_after, sig_merge *)
  (match api_pdg_write_range no_vol (z 5) (z 10) 2 (PS_State ([], [])) with
   | PS_State (m, _) -> check "FPS-07 fixed" (List.exists (fun (k, ns) -> BigZ.equal k (z 11) && z_mem_l (z 5) ns) m)
   | _ -> check "FPS-07 fixed st" false);
  check "FPS-08 fixed" (List.length (api_pdg_call_ctrl_edges (z 10) [ z 7 ] [ z 4 ]) = 2);
  check "FPS-08 upstream" (api_pdg_call_ctrl_edges_upstream (z 10) [ z 7 ] [ z 4 ] = []);
  let pre_st = PS_State ([], []) in
  let post_st = PS_State ([ (z 1, [ z 4 ]) ], [ z 1 ]) in
  check "FPS-09 fixed" (z_mem_l (z 1) (snd (api_pdg_spec_ret_deps pre_st post_st [ z 1 ])));
  check "FPS-09 upstream" (not (z_mem_l (z 1) (snd (api_pdg_spec_ret_deps_upstream pre_st post_st [ z 1 ]))));
  let st_pre = PS_State ([ (z 1, [ z 2 ]) ], [ z 1 ]) in
  let st_ex = PS_State ([ (z 1, [ z 5 ]) ], [ z 1 ]) in
  check "FPS-10 fixed" (z_mem_l (z 5) (api_pdg_nodes_at_stmt false st_pre [ st_ex ] (z 1)));
  check "FPS-10 upstream" (not (z_mem_l (z 5) (api_pdg_nodes_at_stmt_upstream false st_pre [ st_ex ] (z 1))));
  let sg1 = { ps_in_params = []; ps_outputs = []; ps_implicit_inputs = [ ([ z 1 ], true) ] } in
  let sg2 = { ps_in_params = []; ps_outputs = []; ps_implicit_inputs = [] } in
  check "FPS-11 fixed" (List.length (api_pdg_sig_merge sg1 sg2).ps_implicit_inputs = 1);
  check "FPS-11 upstream" (api_pdg_sig_merge_upstream sg1 sg2 = None);
  (* FPS-12..15: Slicing & Sparecode *)
  let fl_fp = { fsf_addr_taken = true; fsf_is_extern = false; fsf_is_main = false; fsf_use_spec = false } in
  check "FPS-12 fixed" (List.length (api_prune_call_params fl_fp [ true; false ] [ z 10; z 20 ]) = 2);
  check "FPS-12 upstream" (List.length (api_prune_call_params_upstream fl_fp [ true; false ] [ z 10; z 20 ]) = 1);
  check "FPS-13 fixed" (not (api_sparecode_annot_visible false true false));
  check "FPS-13 upstream" (api_sparecode_annot_visible_upstream false true false);
  check "FPS-14 fixed" (z_mem_l (z 1) (api_slicing_propagate_inimpl [] [ z 1 ]));
  check "FPS-14 upstream" (not (z_mem_l (z 1) (api_slicing_propagate_inimpl_upstream [] [ z 1 ])));
  let m_d = api_mark_make false true false in
  check "FPS-15 fixed" (api_mark_is_data m_d && not (api_mark_is_addr m_d));
  check "FPS-15 upstream" (not (api_mark_is_data_upstream m_d) && api_mark_is_addr_upstream m_d);
  check "FPS-15 rd fixed" (z_mem_l (z 1) (api_slice_rd_zone (RW_Return (Some [ z 1 ]))));
  check "FPS-15 rd upstream" (not (z_mem_l (z 1) (api_slice_rd_zone_upstream (RW_Return (Some [ z 1 ])))));
  check "FPS-15 postcond fixed" (not (api_postcond_visible None (fun _ -> false)));
  check "FPS-15 postcond upstream" (api_postcond_visible_upstream None (fun _ -> false));
  (* FPS-16..20: Impact & Scope *)
  check "FPS-16 fixed" (api_impact_filter (INK_InCtrl (z 2)) [ z 1 ]);
  check "FPS-16 upstream" (not (api_impact_filter_upstream (INK_InCtrl (z 2)) [ z 1 ]));
  check "FPS-17 fixed" (z_mem_l (z 1) (api_impact_downward_inimpl [ z 1 ] [ z 1 ]));
  check "FPS-17 upstream" (not (z_mem_l (z 1) (api_impact_downward_inimpl_upstream false [ z 1 ] [ z 1 ])));
  let tm_f = api_impact_add_todo (api_impact_add_todo [] (z 20) false [ z 1 ]) (z 20) false [ z 2 ] in
  let tm_u = api_impact_add_todo_upstream (api_impact_add_todo_upstream [] (z 20) false [ z 1 ]) (z 20) false [ z 2 ] in
  check "FPS-18 fixed" (List.exists (fun (k, e) -> BigZ.equal k (z 20) && z_mem_l (z 1) e.te_zone && z_mem_l (z 2) e.te_zone) tm_f);
  check "FPS-18 upstream" (List.exists (fun (k, e) -> BigZ.equal k (z 20) && not (z_mem_l (z 1) e.te_zone)) tm_u);
  check "FPS-18 call_out upstream" (api_impact_call_out_upstream None [ z 1 ] = None);
  check "FPS-19 fixed" (not (api_datascope_rm_asserts no_vol (SAsm ([ z 1 ], z (-2))) None (z 1) (z 1) None (z 1) (z 1)));
  check "FPS-19 upstream" (api_datascope_rm_asserts_upstream no_vol (SAsm ([ z 1 ], z (-2))) None (z 1) (z 1) None (z 1) (z 1));
  check "FPS-20 fixed" (z_mem_l (z 1) (api_zones_compound_init (z 10) [ (0, EVar (z 1)); (1, EConst (z 0)) ] [ z 10 ]));
  check "FPS-20 upstream" (not (z_mem_l (z 1) (api_zones_compound_init_upstream (z 10) [ z 10 ] [ (0, EVar (z 1)); (1, EConst (z 0)) ] [ z 10 ])));
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("API_VERIFIED_OPS=" ^ string_of_int __VER_VALS__);
  print_endline ("API_UPSTREAM_OPS=" ^ string_of_int __UP_VALS__);
  print_endline "OCaml FROM_PDG_SLICING_CORE interface + smoke checks passed."
"""

sig_names = FROM_PDG_SLICING_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in FROM_PDG_SLICING_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: FROM_PDG_SLICING_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of FromPdgSlicingApi.v differ from FROM_PDG_SLICING_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
up_count = sum(1 for n in mli_names if n.endswith("_upstream"))
ver_count = len(mli_names) - up_count
code = (SMOKE
        .replace("__API_VALS__", str(len(mli_names)))
        .replace("__VER_VALS__", str(ver_count))
        .replace("__UP_VALS__", str(up_count)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  FROM_PDG_SLICING_CORE declares {len(sig_names)} api_* values ({ver_count} verified + {up_count} _upstream = FromPdgSlicingApi.v = extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml from_pdg_slicing_core_rocq.mli from_pdg_slicing_core_rocq.ml sig_check.ml -o sig_check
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
    "extracted/from_pdg_slicing_core_rocq.ml",
    "extracted/from_pdg_slicing_core_rocq.mli",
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
    "FromPdgSlicingCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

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
    "from_pdg_slicing_build_warning_count": stage_warnings,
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
        "mode": "upstream_coq_compcert_3_18_from_pdg_slicing",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Integers,Maps}, compcert.common.{AST,Values,Events,Memory}, compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep})",
        "bridge_theorem_count": theorems_by_file["FromPdgSlicingCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["FromPdgSlicingCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("FromPdgSlicingCompCertBridge.")],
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
        "extracted/from_pdg_slicing_core_rocq.ml",
        "extracted/from_pdg_slicing_core_rocq.mli",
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
