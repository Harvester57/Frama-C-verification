#!/usr/bin/env bash
# Offline verification of partitioning-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva state partitioning, automatic loop unrolling, split-return,
# and Bourdoncle WTO fixpoint iterator proved against upstream CompCert 3.18
# Clight, composed on IvalVerified, FvalVerified, OffsetmapVerified,
# CvalueVerified, ModelVerified, and EngineVerified.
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
ENGINE_ROCQ_DIR="${ENGINE_ROCQ_DIR:-../../engine-verified/rocq}"
DIFF_REPORT="${PARTITIONING_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  PartitionTypes.v
  PartitionStore.v
  WtoIterator.v
  LoopUnroll.v
  PartitionApi.v
  PartitionCompCertBridge.v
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

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" \
  "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR" "$ENGINE_ROCQ_DIR"; do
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
  "$WORK_DIR/model" "$WORK_DIR/engine" "$WORK_DIR/partitioning"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/partitioning/"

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
CACHE_FILES="$(find . "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" \
  "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR" "$ENGINE_ROCQ_DIR" \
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
    "PartitionTypes": "closed",
    "PartitionStore": "closed",
    "WtoIterator": "closed",
    "LoopUnroll": "closed",
    "NegativeWitnesses": "closed",
    "PartitionApi": "reals",
    "PartitionCompCertBridge": "reals_compcert",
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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every partitioning file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters "
    "(exec_stmt theorems), 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extraction: zero Obj.magic / assert false / == / mutable refs, identical to extracted/..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name partitioning_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce partitioning_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/partitioning_core_rocq.ml"),
    (sys.argv[3], "extracted/partitioning_core_rocq.mli"),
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
      "to extracted/partitioning_core_rocq.{ml,mli} (LF).")
PY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + Float shim + extracted OCaml + PARTITIONING_CORE interface & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/partitioning_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/partitioning_core_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/partitioning_core_rocq.mli" PartitionApi.v <<'PY'
import pathlib, re, sys

SIBLING_API_DEPENDENCIES = [
    "api_iv_inject_range",
    "api_cv_inject_ival",
    "api_menv",
    "api_actx",
    "api_sanitize",
    "api_cv_range",
    "api_init_temps",
    "api_init_mem",
    "api_init_state",
    "api_as_is_empty",
    "api_as_only_true",
    "api_as_find",
    "api_alarm_key",
    "api_obs_cval",
    "api_obs_temp",
    "api_obs_cell",
    "api_alarm_list",
]

PARTITIONING_CORE = """
api_p_policy api_p_actx api_p_sanitize_flow api_p_sanitize_store
api_p_init_flow api_p_init_store
api_p_flow_empty api_p_flow_top api_p_store_empty api_p_store_top
api_p_store_add api_p_store_join api_p_store_widen api_p_store_narrow
api_p_store_is_included api_p_store_collapse api_p_store_enforce_slevel
api_p_store_card api_p_store_is_empty
api_p_flow_add api_p_flow_union api_p_flow_widen api_p_flow_narrow
api_p_flow_is_included api_p_flow_collapse api_p_flow_enforce_slevel
api_p_flow_ration api_p_flow_split_branch api_p_flow_split_on_expr
api_p_flow_merge_split api_p_flow_merge_all api_p_flow_merge_after_loop
api_p_flow_tag_return api_p_flow_card api_p_flow_is_empty
api_p_flow_to_store api_p_store_to_flow
api_p_auto_loop_unroll api_p_compute_trip_count api_p_no_wraparound
api_p_should_widen api_p_wto_fixpoint_flow api_p_wto_eval
api_p_transfer_stmt api_p_analyze api_p_analyze_part
api_p_out_normal api_p_out_break api_p_out_continue api_p_out_return api_p_out_alarms
api_p_obs_flow_temp api_p_obs_flow_buckets_temp api_p_obs_flow_cell
api_p_key_empty
api_p_as_is_empty api_p_as_only_true api_p_as_find api_p_alarm_key api_p_alarm_list
api_p_exported_ops
""".split()

SMOKE = r"""
module BigZ = Z

open Partitioning_core_rocq

let z = BigZ.of_int
let i32 n = MEint (z n, MI32)
let tmp id = MEtemp (z id, MI32)
let var id base bits =
  { av_id = z id; av_base = z base; av_size = z bits; av_global = false; av_read_only = false }
let eng_cfg hints wfuel nfuel vars =
  { ac_hints = List.map z hints; ac_wfuel = z wfuel; ac_nfuel = z nfuel; ac_vars = vars }
let pcfg ?(slevel = 0) ?(merge_loop = false) ?(hsz = 0) ?(unroll = 0)
    ?(split_ret = SRNone) ?(delay = 3) ?(period = 1) ?(hints = []) ?(wfuel = 16)
    ?(nfuel = 2) ?(vars = []) () =
  {
    apc_engine = eng_cfg hints wfuel nfuel vars;
    apc_slevel = z slevel;
    apc_merge_after_loop = merge_loop;
    apc_history_size = z hsz;
    apc_auto_unroll_limit = z unroll;
    apc_split_return = split_ret;
    apc_widen_delay = z delay;
    apc_widen_period = z period;
  }
let itemp id lo hi = { tp_id = z id; tp_signed = true; tp_lo = z lo; tp_hi = z hi }

let is_int_range (o : api_obs) lo hi =
  o.ob_kind = VKInt && o.ob_lo = Some (z lo) && o.ob_hi = Some (z hi) && o.ob_init
let no_alarm a =
  api_p_as_is_empty a && api_p_as_only_true a && api_p_alarm_list a = []
let check name b = if not b then (Printf.printf "SMOKE FAILURE: %s\n" name; exit 1)

let () =
  let n = BigZ.to_int api_p_exported_ops in
  check "api_p_exported_ops" (n = __API_VALS__ - 1);

  (* 1. Trace partitioning under slevel=4, history_size=2 vs slevel=0:
        if (x < 5) y = 1; else y = 2; with x in [0, 9] *)
  let br_stmt =
    MSif (MEbinop (MBlt, tmp 1, i32 5, MI32), MSset (z 2, i32 1), MSset (z 2, i32 2))
  in
  let c_split = pcfg ~slevel:4 ~hsz:2 () in
  let f0 = api_p_init_flow c_split [ itemp 1 0 9 ] [] in
  let o_split = api_p_analyze c_split br_stmt f0 in
  let nf_split = api_p_out_normal o_split in
  check "branch split card=2" (BigZ.to_int (api_p_flow_card nf_split) = 2);
  check "branch split collapsed y in [1,2]" (is_int_range (api_p_obs_flow_temp c_split nf_split (z 2)) 1 2);
  check "branch split no alarms" (no_alarm (api_p_out_alarms o_split));
  let bobs = api_p_obs_flow_buckets_temp nf_split (z 2) in
  check "branch split exact buckets"
    (List.length bobs = 2
     && List.exists (fun o -> is_int_range o 1 1) bobs
     && List.exists (fun o -> is_int_range o 2 2) bobs);

  let c_merge = pcfg ~slevel:0 ~hsz:2 () in
  let o_merge = api_p_analyze c_merge br_stmt (api_p_init_flow c_merge [ itemp 1 0 9 ] []) in
  check "slevel=0 collapses to card=1" (BigZ.to_int (api_p_flow_card (api_p_out_normal o_merge)) = 1);

  (* 2. Dynamic value split (//@ split x;) + merge (//@ merge x;): x in [0, 2] *)
  let c_sp = pcfg ~slevel:8 () in
  let f_sp0 = api_p_init_flow c_sp [ itemp 1 0 2 ] [] in
  let ps_split = PSSplit (z 1, z 8, tmp 1) in
  let o_sp = api_p_analyze_part c_sp ps_split f_sp0 in
  let nf_sp = api_p_out_normal o_sp in
  check "split expr card=3" (BigZ.to_int (api_p_flow_card nf_sp) = 3);
  let o_mg = api_p_analyze_part c_sp (PSMerge (z 1)) nf_sp in
  check "merge expr card=1" (BigZ.to_int (api_p_flow_card (api_p_out_normal o_mg)) = 1);

  (* 3. auto_loop_unroll: exact bounds + volatile/alias/wraparound rejection *)
  let mk_spec ?(init = 0) ?(bound = 10) ?(step = 1) ?(cmp = CmpLt) ?(bits = 32)
      ?(signed = true) ?(vol = false) ?(alias = false) ?(inner = false) () =
    {
      lbs_counter = CKTemp (z 1);
      lbs_init = z init;
      lbs_bound = z bound;
      lbs_step = z step;
      lbs_cmp = cmp;
      lbs_bits = z bits;
      lbs_signed = signed;
      lbs_is_volatile = vol;
      lbs_may_alias = alias;
      lbs_inner_modified = inner;
    }
  in
  check "auto_unroll < 10" (api_p_auto_loop_unroll (mk_spec ()) (z 20) = UDUnroll 10);
  check "auto_unroll <= 10 step 2"
    (api_p_auto_loop_unroll (mk_spec ~bound:10 ~step:2 ~cmp:CmpLe ()) (z 20) = UDUnroll 6);
  check "auto_unroll rejects volatile"
    (api_p_auto_loop_unroll (mk_spec ~vol:true ()) (z 20) = UDNoUnroll);
  check "auto_unroll rejects alias"
    (api_p_auto_loop_unroll (mk_spec ~alias:true ()) (z 20) = UDNoUnroll);
  check "auto_unroll rejects uint8 wraparound"
    (api_p_auto_loop_unroll (mk_spec ~init:250 ~bound:260 ~step:4 ~bits:8 ~signed:false ()) (z 20)
     = UDNoUnroll);

  (* 4. Widening delay=3, period=2 schedule *)
  let sched = List.init 8 (fun i -> api_p_should_widen (z 3) (z 2) (z i)) in
  check "widening delay/period schedule"
    (sched = [ false; false; false; true; false; true; false; true ]);

  (* 5. Bounded unrolling + WTO loop fixpoint: i = 0; while (i < 10) i = i + 1; *)
  let loop_stmt =
    MSseq
      ( MSset (z 1, i32 0),
        MSwhile (MEbinop (MBlt, tmp 1, i32 10, MI32), MSset (z 1, MEbinop (MBadd, tmp 1, i32 1, MI32))) )
  in
  let c_unroll = pcfg ~slevel:16 ~unroll:10 ~merge_loop:true () in
  let o_u = api_p_analyze c_unroll loop_stmt (api_p_init_flow c_unroll [] []) in
  check "unrolled loop exit i=10" (is_int_range (api_p_obs_flow_temp c_unroll (api_p_out_normal o_u) (z 1)) 10 10);
  check "unrolled loop merge_after_loop card=1"
    (BigZ.to_int (api_p_flow_card (api_p_out_normal o_u)) = 1);
  check "unrolled loop 0 alarms" (no_alarm (api_p_out_alarms o_u));

  let c_wto = pcfg ~slevel:2 ~unroll:2 ~delay:2 ~period:1 () in
  let o_w = api_p_analyze c_wto loop_stmt (api_p_init_flow c_wto [] []) in
  check "wto residual loop exit i=10" (is_int_range (api_p_obs_flow_temp c_wto (api_p_out_normal o_w) (z 1)) 10 10);
  check "wto residual loop 0 alarms" (no_alarm (api_p_out_alarms o_w));

  (* 6. -eva-split-return: if (x < 5) return 0; else return 1; *)
  let ret_stmt =
    MSif (MEbinop (MBlt, tmp 1, i32 5, MI32), MSreturn (Some (i32 0)), MSreturn (Some (i32 1)))
  in
  let c_sr = pcfg ~slevel:4 ~hsz:2 ~split_ret:SRFull () in
  let o_sr = api_p_analyze c_sr ret_stmt (api_p_init_flow c_sr [ itemp 1 0 9 ] []) in
  check "split-return SRFull card=2" (BigZ.to_int (api_p_flow_card (api_p_out_return o_sr)) = 2);

  let c_nsr = pcfg ~slevel:4 ~hsz:2 ~split_ret:SRNone () in
  let o_nsr = api_p_analyze c_nsr ret_stmt (api_p_init_flow c_nsr [ itemp 1 0 9 ] []) in
  check "split-return SRNone card=1" (BigZ.to_int (api_p_flow_card (api_p_out_return o_nsr)) = 1);

  (* 7. Division by zero alarm detected under partitioned execution *)
  let div_stmt = MSset (z 3, MEbinop (MBdiv, i32 100, tmp 2, MI32)) in
  let o_div = api_p_analyze c_split div_stmt (api_p_init_flow c_split [ itemp 2 (-1) 1 ] []) in
  check "partitioned div alarm"
    (api_p_as_find (api_p_alarm_key AKDivisionByZero (z 1)) (api_p_out_alarms o_div) = STUnknown);

  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  print_endline "OCaml PARTITIONING_CORE interface + smoke checks passed."
"""

sig_names = PARTITIONING_CORE
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_p_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_p_* value in PARTITIONING_CORE")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
expected_mli = set(sig_names) | set(SIBLING_API_DEPENDENCIES)
if set(sig_names) & set(SIBLING_API_DEPENDENCIES):
    sys.exit("ERROR: a sibling api_* dependency is listed in PARTITIONING_CORE")
if expected_mli != set(mli_names):
    sys.exit(
        "ERROR: PARTITIONING_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - expected_mli)}, "
        f"extra {sorted(expected_mli - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_p_* definitions of PartitionApi.v differ from PARTITIONING_CORE: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )
code = SMOKE.replace("__API_VALS__", str(len(sig_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  PARTITIONING_CORE declares {len(sig_names)} api_p_* values (= PartitionApi.v = extracted interface "
      f"minus {len(SIBLING_API_DEPENDENCIES)} sibling api_* dependencies).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml partitioning_core_rocq.mli partitioning_core_rocq.ml sig_check.ml \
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
    sys.exit("ERROR: sig_check did not report api_p_exported_ops and a passed smoke test")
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
    "extracted/partitioning_core_rocq.ml",
    "extracted/partitioning_core_rocq.mli",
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
    if e.get("partitioning_core_sound") is not True or e.get("reproduced_live") is not True:
        sys.exit(f"ERROR: {e['bug_id']}: not reproduced live or Partitioning_core not sound in diff_report.json")
precond_ids = [e["bug_id"] for e in diff.get("documented_preconditions", [])]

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
    for t in d["refutations"]:
        st = re.search(r"^\s*Theorem\s+" + re.escape(t) + r"\s*:(.*?)^\s*Proof\.",
                       stripped["NegativeWitnesses.v"], re.M | re.S)
        if not st or not st.group(1).strip().startswith("~"):
            sys.exit(f"ERROR: {t} is not stated as the negation of a specification")

# ---- Clight bridge facts -------------------------------------------------
def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
for fname in rocq_files:
    for name, st in statements(fname):
        if re.search(r"\bexec_stmt\b", st):
            exec_stmt_theorems.append(fname[:-2] + "." + name)

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
part_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./partitioning/') and log_lines[i + 1].startswith("Warning:")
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
    "partitioning_build_warning_count": part_warnings,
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
        "bridge_theorem_count": theorems_by_file["PartitionCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["PartitionCompCertBridge.v"],
        "exec_stmt_theorems": exec_stmt_theorems,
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
        "extracted/partitioning_core_rocq.ml",
        "extracted/partitioning_core_rocq.mli",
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
