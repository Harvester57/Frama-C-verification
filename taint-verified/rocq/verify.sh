#!/usr/bin/env bash
# Offline verification of taint-verified (Rocq 9.2, Track B): Frama-C 34.0~beta
# Eva Taint domain (taint_domain.ml / taint_domain.mli), composed read-only on
# IvalVerified, FvalVerified, OffsetmapVerified, CvalueVerified and ModelVerified.
# Six gates; any failure exits non-zero. The source tree is only written in
# rocq_report.json (gate 6); extracted/ is compared, never rewritten. Extract.v
# extracts what Frama-C links (taint_core_rocq: the values a Frama-C file names);
# ExtractDiff.v extracts what the differential harness links (taint_diff_rocq:
# those and the operations no Frama-C file names), under the same directives.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

HPTMAP_ROCQ_DIR="${HPTMAP_ROCQ_DIR:-../../hptmap-verified/rocq}"
IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"

for dep_dir in "$HPTMAP_ROCQ_DIR" "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

ROCQ_FILES=(
  TaintZone.v
  TaintTypes.v
  TaintState.v
  TaintDomain.v
  TaintEngineHooks.v
  TaintCexp.v
  TaintApi.v
  TaintCompCertBridge.v
  NegativeWitnesses.v
  Extract.v
  ExtractDiff.v
)

WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
HOLES_JSON="$(mktemp)"
ASSUMP_JSON="$(mktemp)"
PARITY_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
cleanup() {
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" "$PARITY_JSON" \
    "$SIG_OUT"
}
trap cleanup EXIT

echo "[1/6] Checking for forbidden proof holes and declarations (comment-stripped)..."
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
    text = strip_coq_comments(raw.decode("utf-8"))
    for lineno, line in enumerate(text.splitlines(), 1):
        for m in pat.finditer(line):
            if m.group(1) == "Admitted":
                admitted += 1
            hits.append(f"{fname}:{lineno}: {line.strip()}")
if hits:
    print("ERROR: Found forbidden proof hole, declaration or encoding problem:")
    for h in hits:
        print("  " + h)
    sys.exit(1)
out_path.write_text(json.dumps({"admitted_count": admitted, "files": len(files)}) + chr(10),
                    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files (ASCII, LF, no tabs).")
PY

echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/hptmap" "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" "$WORK_DIR/model" "$WORK_DIR/taint"

copy_theory_no_extract() {
  local src="$1"
  local dst="$2"
  cp -f "$src/dune" "$dst/dune"
  for f in "$src"/*.v; do
    local base
    base="$(basename "$f")"
    if [ "$base" != "Extract.v" ] && [ "$base" != "ExtractDiff.v" ]; then
      cp -f "$f" "$dst/$base"
    fi
  done
}

copy_theory_no_extract "$HPTMAP_ROCQ_DIR" "$WORK_DIR/hptmap"
copy_theory_no_extract "$IVAL_ROCQ_DIR" "$WORK_DIR/ival"
copy_theory_no_extract "$FVAL_ROCQ_DIR" "$WORK_DIR/fval"
copy_theory_no_extract "$OFFSETMAP_ROCQ_DIR" "$WORK_DIR/offsetmap"
copy_theory_no_extract "$CVALUE_ROCQ_DIR" "$WORK_DIR/cvalue"
copy_theory_no_extract "$MODEL_ROCQ_DIR" "$WORK_DIR/model"
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/taint/"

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
CACHE_FILES="$(find . "$HPTMAP_ROCQ_DIR" "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR" \
  \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found in the source trees:"
  echo "$CACHE_FILES"
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s (source tree untouched, zero .cache pollution)."

echo "[3/6] Verifying Print Assumptions outputs (strict audit against every Theorem)..."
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

log_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
out_path = pathlib.Path(sys.argv[2])
rocq_files = sys.argv[3:]

extract_text = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract_text, re.M)
if not directives:
    sys.exit("ERROR: No Print Assumptions directives found in Extract.v")
dups = sorted({d for d in directives if directives.count(d) > 1})
if dups:
    sys.exit(f"ERROR: duplicate Print Assumptions directives: {dups}")

theorems = []
for fname in rocq_files:
    if fname in ("Extract.v", "ExtractDiff.v"):
        continue
    text = strip_coq_comments(pathlib.Path(fname).read_text(encoding="utf-8"))
    mod = fname[:-2]
    theorems += [f"{mod}.{t}" for t in re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", text, re.M)]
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

ALLOWED_COMPCERT_THMS = {
    "TaintCompCertBridge.bridge_eval_expr_noninterference",
    "TaintCompCertBridge.bridge_eval_lvalue_noninterference",
    "TaintCompCertBridge.bridge_eval_exprlist_noninterference",
    "TaintCompCertBridge.bridge_confined_sloop",
    "TaintCompCertBridge.bridge_ni_sskip",
    "TaintCompCertBridge.bridge_ni_sset",
    "TaintCompCertBridge.bridge_ni_sassign_strong",
    "TaintCompCertBridge.bridge_ni_sassign_weak",
    "TaintCompCertBridge.bridge_ni_ssequence",
    "TaintCompCertBridge.bridge_ni_sifthenelse_untainted",
    "TaintCompCertBridge.bridge_ni_sifthenelse_tainted",
    "TaintCompCertBridge.bridge_ni_sloop_lockstep",
    "TaintCompCertBridge.bridge_ni_sloop_confined",
    "TaintCompCertBridge.bridge_ni_eval_funcall_internal",
    "TaintCompCertBridge.bridge_ni_scall_untainted_callee",
    "TaintCompCertBridge.bridge_ni_scall_tainted_callee",
    "TaintCompCertBridge.bridge_example1_direct_flow_ni",
    "TaintCompCertBridge.bridge_example2_tainted_branch_ni",
}

ALLOWED_ALL_AXIOMS = ALLOWED_REALS_AXIOMS | UPSTREAM_COMPCERT_PARAMETERS

blocks = []
i = 0
n = len(log_lines)
ax_pat = re.compile(r"^([A-Za-z0-9_.']+)\s*:")
while i < n:
    line = log_lines[i]
    if line == "Closed under the global context":
        blocks.append(("closed", []))
        i += 1
    elif line == "Axioms:":
        axioms = []
        i += 1
        while i < n:
            cur = log_lines[i]
            if cur == "Closed under the global context" or cur == "Axioms:":
                break
            if cur.startswith("File ") or cur.startswith("Warning:"):
                break
            if cur and not cur[0].isspace():
                m = ax_pat.match(cur)
                if m:
                    axioms.append(m.group(1))
                else:
                    break
            i += 1
        blocks.append(("axioms", axioms))
    else:
        i += 1

if len(blocks) != len(directives):
    sys.exit(f"ERROR: Expected {len(directives)} Print Assumptions blocks, parsed {len(blocks)}")

closed_count = 0
reals_only_count = 0
non_closed = []
unexpected = []
for thm, (kind, axioms) in zip(directives, blocks):
    if kind == "closed":
        closed_count += 1
        continue
    if thm not in ALLOWED_COMPCERT_THMS:
        non_closed.append((thm, axioms))
    bad = [a for a in axioms if a not in ALLOWED_ALL_AXIOMS]
    if bad:
        unexpected.append({"theorem": thm, "axioms": bad})
    else:
        reals_only_count += 1

if non_closed:
    print("ERROR: Theorems unexpectedly depend on axioms:")
    for thm, axs in non_closed:
        print(f"  {thm}: {axs}")
    sys.exit(1)
if unexpected:
    print("ERROR: Unexpected axioms detected outside the Stdlib.Reals allowlist:")
    for item in unexpected:
        print(f"  {item}")
    sys.exit(1)

summary = {
    "assumptions_checked": len(directives),
    "closed_under_global_context_count": closed_count,
    "stdlib_reals_only_count": reals_only_count,
    "allowed_stdlib_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "allowed_upstream_compcert_parameters": sorted(UPSTREAM_COMPCERT_PARAMETERS),
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems: "
    f"{closed_count} Closed under the global context, "
    f"{reals_only_count} upstream CompCert/Stdlib.Reals-only, 0 unexpected axioms."
)
PY

echo "[4/6] Checking the fresh extractions: zero Obj.magic / assert false / == / mutable refs, identical to extracted/, Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (taint_core_rocq); ExtractDiff.v extracts what the
# differential harness links (taint_diff_rocq): the same values and the operations no Frama-C
# file names.
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name taint_core_rocq.ml | head -n 1)"
EXTRACTED_DIFF_ML="$(find "$BUILD_DIR/default" -name taint_diff_rocq.ml | head -n 1)"
for fresh in "$EXTRACTED_ML" "$EXTRACTED_DIFF_ML"; do
  if [ -z "$fresh" ] || [ ! -f "${fresh%.ml}.mli" ]; then
    echo "ERROR: extraction did not produce taint_core_rocq.ml/.mli and taint_diff_rocq.ml/.mli"
    exit 1
  fi
done
python3 - "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" "$EXTRACTED_DIFF_ML" "${EXTRACTED_DIFF_ML%.ml}.mli" <<'PY'
import pathlib, re, sys

EXPECTED = ("taint_core_rocq.ml", "taint_core_rocq.mli", "taint_diff_rocq.ml", "taint_diff_rocq.mli")
for src_s, name in zip(sys.argv[1:5], EXPECTED):
    dst_s = f"extracted/{name}"
    if pathlib.Path(src_s).name != name:
        sys.exit(f"ERROR: fresh extraction {src_s} is not {name}")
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
extras = sorted(p.name for p in pathlib.Path("extracted").iterdir() if p.name not in EXPECTED)
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh extractions "
      "byte-identical to extracted/taint_{core,diff}_rocq.{ml,mli} (LF).")
PY
python3 - "$PARITY_JSON" <<'PARITY'
import json, pathlib, re, sys

def strip_coq_comments(text):
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)

def directives(name):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    sentences = [" ".join(s.split()) for s in re.split(r"\.\s*\n", text)]
    return [s for s in sentences if s.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

for name in ("Extract.v", "ExtractDiff.v"):
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    if re.search(r"^\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s", text, re.M):
        sys.exit(f"ERROR: {name} must not state theorems or lemmas")
if re.search(r"^\s*Print\s+Assumptions\b", strip_coq_comments(pathlib.Path("ExtractDiff.v").read_text(encoding="utf-8")), re.M):
    sys.exit("ERROR: the axiom audit (Print Assumptions) belongs to Extract.v")
core_directives = directives("Extract.v")
if not core_directives or core_directives != directives("ExtractDiff.v"):
    sys.exit("ERROR: Extract.v and ExtractDiff.v state different extraction directives")

def split_blocks(text):
    lines = []
    for line in text.split("\n"):
        # A module header and its closing line are blocks of their own: two extractions of
        # the same module (Pos, Coq_Pos, N, Coq_N, Z) keep the items each needs.
        if re.match(r"^\s*(module \w+ [=:]|struct|sig|end)\s*$", line):
            lines += ["", line, ""]
        else:
            lines.append(line)
    return [b.strip("\n") for b in "\n".join(lines).split("\n\n") if b.strip()]

# Every block of the core module appears verbatim in the diff module: the code Frama-C links is
# the code the differential harness runs.
shared = {}
for ext in ("ml", "mli"):
    core = split_blocks(pathlib.Path(f"extracted/taint_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(split_blocks(pathlib.Path(f"extracted/taint_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of taint_core_rocq.{ext} are not in taint_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

def roots(name):
    # The roots are everything after the file name of the only Extraction command (qualified
    # names such as TaintApi.api_mt_join_hc or IntIntervals.insert_itv included), up to its
    # final period.
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    found = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    if len(found) != 1:
        sys.exit(f"ERROR: {name} must hold exactly one Extraction command")
    body = text[text.index(found[0]) + len(found[0]):].strip()
    if not body.endswith("."):
        sys.exit(f"ERROR: the Extraction command of {name} must end the file")
    names = body[:-1].split()
    if not names or any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)+", r) for r in names):
        sys.exit(f"ERROR: {name} must name its roots by qualified names: {names}")
    if len(set(names)) != len(names):
        sys.exit(f"ERROR: duplicate root in {name}")
    return names

core_roots, diff_roots = roots("Extract.v"), roots("ExtractDiff.v")
# The harness module names every root of the module Frama-C links.
not_in_diff = [r for r in core_roots if r not in diff_roots]
if not_in_diff:
    sys.exit(f"ERROR: roots of Extract.v that are not roots of ExtractDiff.v: {not_in_diff}")
pathlib.Path(sys.argv[1]).write_text(json.dumps({
    "directives": len(core_directives),
    "core_blocks_in_diff_module": shared,
    "core_roots": core_roots,
    "core_operations": len(core_roots),
    "diff_operations": len(diff_roots),
    "diff_api_operations": sum(1 for r in diff_roots if r.startswith("TaintApi.api_")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of taint_core_rocq found verbatim in taint_diff_rocq; "
      f"{len(core_roots)} roots in Extract.v, all among the {len(diff_roots)} of ExtractDiff.v.")
PARITY

echo "[5/6] Compiling Zarith shim + both extractions + TAINT_CORE / TAINT_DIFF interfaces..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/taint_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/taint_core_rocq.mli"
cp -f "$EXTRACTED_DIFF_ML" "$TMP_COMPILE/taint_diff_rocq.ml"
cp -f "${EXTRACTED_DIFF_ML%.ml}.mli" "$TMP_COMPILE/taint_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/taint_diff_rocq.mli" TaintApi.v \
  "$TMP_COMPILE/taint_core_rocq.mli" "$PARITY_JSON" <<'PY'
import json, pathlib, re, sys

# What Frama-C links: the 42 values of Taint_core_rocq that a Frama-C file names
# (dropin-integration/eva_plugins/verified_taint/verified_taint.ml with the overlay of
# dropin-integration/engine_patch/verified-taint-overlay.patch, the engine hooks of
# dropin-integration/engine_patch/verified-engine.patch, and the glue probe
# dropin-integration/glue_v10_patch/reproducers/v4_v6_engine/v4_v6_engine_glue_probe.ml,
# which the assessment of the verified fork compiles), with the types of the extracted
# interface. insert_itv is IntIntervals.insert_itv (OffsetmapVerified).
TAINT_CORE_SIG = """module type TAINT_CORE = sig
  open Taint_core_rocq
  val insert_itv :
    Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) list ->
    (Zarith_shim.z * Zarith_shim.z) list
  val api_z_bottom : tzone
  val api_z_top : tzone
  val api_z_inject : base_id0 -> int_intervals -> tzone
  val api_zone_memb : tzone -> base_id0 -> Zarith_shim.z -> bool
  val api_ss_empty : stmt_set
  val api_ts_empty : single_taint_state
  val api_ts_intersects : single_taint_state -> tzone -> bool
  val api_ts_filter_memexec : base_id0 list -> single_taint_state -> single_taint_state
  val api_ts_reuse_memexec : base_id0 list -> single_taint_state -> single_taint_state -> single_taint_state
  val api_mt_empty : multi_taint_state
  val api_mt_top : multi_taint_state
  val api_mt_relate : base_id0 list -> multi_taint_state -> base_set0
  val api_memexec_extend_bases : base_id0 list -> base_id0 list -> base_id0 list
  val api_partitions_must_merge : (stmt_id -> stmt_id -> bool) -> stmt_id -> stmt_id list list -> bool
  val api_tz_add_hc : taint_hc_hooks -> base_id0 -> int_intervals -> tzone -> tzone
  val api_tz_to_list : tzone -> (base_id0 * int_intervals) list option
  val api_ss_elements : stmt_set -> stmt_id list
  val api_mt_all_assumes : multi_taint_state -> stmt_id list list
  val api_mt_bindings : multi_taint_state -> (taint_ns * single_taint_state) list option
  val api_mt_join_hc : taint_hc_hooks -> multi_taint_state -> multi_taint_state -> multi_taint_state
  val api_mt_widen_hc : taint_hc_hooks -> multi_taint_state -> multi_taint_state -> multi_taint_state
  val api_mt_narrow_hc : taint_hc_hooks -> multi_taint_state -> multi_taint_state -> multi_taint_state
  val api_mt_is_included_hc : taint_hc_hooks -> multi_taint_state -> multi_taint_state -> bool
  val api_mt_filter_hc : taint_hc_hooks -> base_id0 list -> multi_taint_state -> multi_taint_state
  val api_mt_reuse_hc :
    taint_hc_hooks -> base_id0 list -> multi_taint_state -> multi_taint_state -> multi_taint_state
  val api_mt_start_call_hc :
    taint_hc_hooks -> (stmt_id -> stmt_id -> bool) -> stmt_id -> tzone -> (tzone * deps) list ->
    multi_taint_state -> multi_taint_state
  val api_mt_finalize_call_hc : taint_hc_hooks -> multi_taint_state -> multi_taint_state -> multi_taint_state
  val api_mt_start_recursive_call_hc :
    taint_hc_hooks -> (stmt_id -> stmt_id -> bool) -> stmt_id -> tzone -> (base_id0 * base_id0) list ->
    (tzone * deps) list -> multi_taint_state -> multi_taint_state
  val api_mt_finalize_recursive_call_hc :
    taint_hc_hooks -> (base_id0 * base_id0) list -> base_id0 list -> multi_taint_state -> multi_taint_state ->
    multi_taint_state
  val api_mt_enter_scope_hc : taint_hc_hooks -> bool -> tzone list -> multi_taint_state -> multi_taint_state
  val api_mt_leave_scope_hc : taint_hc_hooks -> bool -> base_id0 list -> multi_taint_state -> multi_taint_state
  val api_mt_acsl_taint_hc :
    taint_hc_hooks -> taint_ns list -> acsl_taint_kind -> tzone -> multi_taint_state -> multi_taint_state
  val api_mt_assign_interference_hc :
    taint_hc_hooks -> (stmt_id -> stmt_id -> bool) -> stmt_id -> tzone -> lval_info -> deps ->
    multi_taint_state -> bool * bool
  val api_mt_assume_interference_hc :
    taint_hc_hooks -> (stmt_id -> stmt_id -> bool) -> stmt_id -> tzone -> multi_taint_state -> bool
  val api_join_auto_target : auto_target -> auto_target -> auto_target
  val api_mt_apply_auto_taint_hc :
    taint_hc_hooks -> model_env -> taint_ns -> auto_target -> multi_taint_state -> multi_taint_state
  val api_eval_taint_pred_hc : taint_hc_hooks -> multi_taint_state -> taint_pred -> taint_truth
  val api_reduce_taint_pred_hc : taint_hc_hooks -> bool -> taint_pred -> multi_taint_state -> multi_taint_state
  val api_mt_assign_hc_opt :
    taint_hc_hooks -> (stmt_id -> stmt_id -> bool) -> ((stmt_id * lval_info) * deps) option ->
    multi_taint_state -> multi_taint_state
  val api_mt_assume_hc_opt :
    taint_hc_hooks -> (stmt_id -> stmt_id -> bool) -> (stmt_id * tzone) option -> multi_taint_state ->
    multi_taint_state
  val api_mt_logic_assign_deps_hc_opt :
    taint_hc_hooks -> (((logic_dep_item list * tzone option) * tzone) * multi_taint_state) option ->
    multi_taint_state -> multi_taint_state
end

(* What Frama-C links: the 42 roots of Extract.v. *)
module Core_check : TAINT_CORE = Taint_core_rocq
"""

# What the differential harness links (Taint_diff_rocq, ExtractDiff.v): every api_* definition
# of TaintApi.v.
TAINT_DIFF = """
api_taint_leb api_taint_eqb api_taint_join api_taint_meet api_taint_lat_ops api_tlmb_empty
api_tlmb_top api_tlmb_bottom api_tlmb_find api_tlmb_add_binding api_tlmb_add_binding_loc
api_tlmb_join api_tlmb_is_included api_tlmb_remove_base api_tlmb_filter_base api_ts_to_lmb
api_z_bottom api_z_top api_z_inject api_z_add api_z_join api_z_diff api_z_narrow api_z_is_included
api_z_intersects api_z_of_bases api_zone_memb api_ss_empty api_ss_add api_ss_union api_ss_inter
api_ss_included api_ss_mem api_ts_empty api_ts_top api_ts_join api_ts_widen api_ts_narrow
api_ts_is_included api_ts_intersects api_ts_is_in_tainted_scope api_ts_bit_taint api_ts_write
api_ts_remove_bases api_ts_filter_memexec api_ts_reuse_memexec api_mt_empty api_mt_top api_mt_join
api_mt_widen api_mt_narrow api_mt_is_included api_mt_is_tainted api_mt_taint_names_by_kind
api_mt_remove_bases api_mt_relate api_mt_filter api_mt_reuse api_ts_eval_deps api_et_kind
api_ts_filter_assumes api_ts_assume api_ts_assign_aux api_ts_assign api_ts_assign_loc
api_ts_start_call api_ts_finalize_call api_ts_rename_bases api_ts_start_recursive_call
api_ts_finalize_recursive_call api_mt_assign api_mt_assume api_mt_start_call api_mt_finalize_call
api_mt_start_recursive_call api_mt_finalize_recursive_call api_mt_enter_scope api_mt_leave_scope
api_ts_acsl_taint api_ts_acsl_untaint api_mt_acsl_taint api_mt_acsl_untaint api_ts_logic_assign
api_mt_logic_assign api_ts_auto_taint_buf api_mt_auto_taint_buf api_mt_leave_scope_upstream
api_ts_filter_upstream api_ts_is_included_upstream api_ts_start_call_upstream
api_ts_logic_assign_upstream api_ts_auto_taint_buf_upstream api_memexec_extend_bases
api_ss_scope_closes_at api_ts_scope_closes_at api_mt_scope_closes_at api_partitions_must_merge
api_ts_merge_partitions api_ts_partition_merge_assign api_ts_slevel_postdom_fixed
api_mk_taint_hc_hooks api_tzone_of_map_hc api_tz_add_hc api_tz_join_hc api_tz_narrow_hc
api_tz_diff_hc api_tz_is_included_hc api_tz_intersects_hc api_tz_to_list api_ss_elements
api_mt_all_assumes api_mt_bindings api_mt_find_ns api_mt_join_hc api_mt_widen_hc api_mt_narrow_hc
api_mt_is_included_hc api_mt_is_tainted_hc api_mt_remove_bases_hc api_mt_filter_hc api_mt_reuse_hc
api_mt_assign_hc api_mt_assume_hc api_mt_start_call_hc api_mt_finalize_call_hc
api_mt_start_recursive_call_hc api_mt_finalize_recursive_call_hc api_mt_enter_scope_hc
api_mt_leave_scope_hc api_mt_acsl_taint_hc api_mt_acsl_untaint_hc api_mt_logic_assign_hc
api_mt_auto_taint_buf_hc api_mt_assign_interference_hc api_mt_assume_interference_hc
api_mt_logic_assign_deps_hc api_join_auto_target api_mt_apply_auto_taint_hc api_eval_taint_pred_hc
api_reduce_taint_pred_hc api_mt_assign_hc_opt api_mt_assume_hc_opt api_mt_logic_assign_deps_hc_opt
api_exported_ops
""".split()

SMOKE = r"""
(* What the differential harness links: the roots of ExtractDiff.v. *)
module M = Taint_diff_rocq

let () =
  ignore Core_check.api_mt_empty;
  ignore M.api_exported_ops;
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("FRAMA_C_FACING_OPS=" ^ string_of_int __CORE_VALS__);
  print_endline "OCaml TAINT_CORE and TAINT_DIFF interfaces + compilation check passed."
"""

sig_names = TAINT_DIFF
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in TAINT_DIFF")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: TAINT_DIFF drifted from the extracted interface of taint_diff_rocq: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of TaintApi.v differ from TAINT_DIFF: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )

# TAINT_CORE names exactly the roots of Extract.v (the last component of each qualified root),
# and the core interface declares each of them.
core_names = re.findall(r"^  val\s+([a-z_][A-Za-z0-9_']*)\s*:", TAINT_CORE_SIG, re.M)
core_roots = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))["core_roots"]
expected = [r.rsplit(".", 1)[-1] for r in core_roots]
if sorted(core_names) != sorted(expected) or len(set(core_names)) != len(core_names):
    sys.exit(
        "ERROR: TAINT_CORE and the roots of Extract.v differ: "
        f"{sorted(set(core_names) ^ set(expected))}"
    )
if any(not (r == "IntIntervals.insert_itv" or r.startswith("TaintApi.api_")) for r in core_roots):
    sys.exit(f"ERROR: Extract.v names a root outside TaintApi.api_* and IntIntervals.insert_itv: {core_roots}")
if not set(n for n in expected if n.startswith("api_")) <= set(sig_names):
    sys.exit("ERROR: a root of Extract.v is not an operation of TAINT_DIFF")
core_mli = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
core_mli_names = set(re.findall(r"^val\s+([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
absent = sorted(set(core_names) - core_mli_names)
if absent:
    sys.exit(f"ERROR: the extracted taint_core_rocq.mli does not declare {absent}")

# The exported api_* count is the number of api_* values of the extracted interface of the diff
# module (= TaintApi.v = TAINT_DIFF, checked above).
code = TAINT_CORE_SIG + SMOKE.replace("__API_VALS__", str(len(mli_names))).replace(
    "__CORE_VALS__", str(len(core_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  TAINT_DIFF declares {len(sig_names)} api_* values (= TaintApi.v = taint_diff_rocq.mli); "
      f"TAINT_CORE declares the {len(core_names)} roots of Extract.v.")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml taint_core_rocq.mli taint_core_rocq.ml taint_diff_rocq.mli taint_diff_rocq.ml \
    sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

echo "[6/6] Writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$SIG_OUT" "$PARITY_JSON" "${ROCQ_FILES[@]}" <<'PY'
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
sig_out = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
parity = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))
rocq_files = sys.argv[6:]

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m:
    sys.exit("ERROR: sig_check did not report API_EXPORTED_OPS")
# The api_* values of taint_diff_rocq.mli are the TaintApi roots of ExtractDiff.v. The exported
# operations are all the roots of ExtractDiff.v (those and IntIntervals.insert_itv), which name
# every root of Extract.v (gate 4): tools/ledger counts the distinct roots of every Extraction
# command.
api_vals = int(m.group(1))
if api_vals != parity["diff_api_operations"]:
    sys.exit(f"ERROR: {api_vals} api_* values in taint_diff_rocq.mli, "
             f"{parity['diff_api_operations']} TaintApi roots in ExtractDiff.v")
exported_ops = parity["diff_operations"]
fm = re.search(r"^FRAMA_C_FACING_OPS=(\d+)$", sig_out, re.M)
if not fm or int(fm.group(1)) != parity["core_operations"]:
    sys.exit("ERROR: sig_check did not check the roots of Extract.v against TAINT_CORE")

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

nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witness_ids = re.findall(r"^\s*WITNESS\s+(bug_[A-Za-z0-9_]+)\s+diff=(\S+)\s*$", nw_raw, re.M)
ids = [w[0] for w in witness_ids]
if not ids or len(set(ids)) != len(ids):
    sys.exit(f"ERROR: missing or duplicate WITNESS ids in NegativeWitnesses.v: {ids}")
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", stripped["NegativeWitnesses.v"], re.M)
details = {bid: {"diff_report_id": diff, "refutations": [], "fixed_theorems": []}
           for bid, diff in witness_ids}
for t in nw_thms:
    for bid in ids:
        stem = bid[len("bug_"):]
        if t == "refute_buggy_" + stem:
            details[bid]["refutations"].append(t)
        elif t == "fixed_" + stem + "_satisfies_spec":
            details[bid]["fixed_theorems"].append(t)
for bid, d in details.items():
    if not d["refutations"] or not d["fixed_theorems"]:
        sys.exit(f"ERROR: {bid} needs refute_buggy_* and fixed_*_satisfies_spec Theorem")

ocaml_files = [
    "zarith_shim.ml",
    "extracted/taint_core_rocq.ml",
    "extracted/taint_core_rocq.mli",
    "extracted/taint_diff_rocq.ml",
    "extracted/taint_diff_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_axioms_core": True,
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "exported_operations_count": exported_ops,
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "stdlib_reals_only_count": assump["stdlib_reals_only_count"],
    "allowed_stdlib_reals_axioms": assump["allowed_stdlib_reals_axioms"],
    "unexpected_axioms": assump["unexpected_axioms"],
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
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_clight_bigstep_noninterference",
        "upstream_reference": "coq-compcert 3.18 (compcert.cfrontend.ClightBigstep, Clight, Cop, Ctypes; compcert.common.Memory, Values, Globalenvs, Events)",
        "bridge_theorem_count": theorems_by_file["TaintCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["TaintCompCertBridge.v"],
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "sibling_theories": siblings,
        "external_libraries": externals,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "extraction_directives_identical": True,
    "extraction_directive_count": parity["directives"],
    "core_blocks_in_diff_module": parity["core_blocks_in_diff_module"],
    "frama_c_facing_operations": parity["core_operations"],
    "diff_harness_operations": parity["diff_operations"],
    "extracted_files": [
        "extracted/taint_core_rocq.ml",
        "extracted/taint_core_rocq.mli",
        "extracted/taint_diff_rocq.ml",
        "extracted/taint_diff_rocq.mli",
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
