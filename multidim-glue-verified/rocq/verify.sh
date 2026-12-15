#!/usr/bin/env bash
# Offline verification of multidim-glue-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva "multidim" glue layer (BoundExp/CellOracle, CellLocation,
# CellMemory, MultidimDomain) proved against upstream CompCert 3.18 Clight,
# composed on IvalVerified, FvalVerified, OffsetmapVerified, CvalueVerified,
# ModelVerified, and MultidimVerified. Six gates; any failure exits non-zero
# and leaves a rocq_report.json with "status": "failed". Extract.v extracts
# what Frama-C links (multidim_glue_rocq: the values a Frama-C file names);
# ExtractDiff.v extracts what the differential harness links
# (multidim_glue_diff_rocq: those and the operations no Frama-C file names),
# under the same directives.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"
MULTIDIM_ROCQ_DIR="${MULTIDIM_ROCQ_DIR:-../../multidim-verified/rocq}"
HPTMAP_ROCQ_DIR="${HPTMAP_ROCQ_DIR:-../../hptmap-verified/rocq}"
DIFF_REPORT="${MULTIDIM_GLUE_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  BoundExp.v
  CellLocation.v
  CellMemory.v
  MultidimDomain.v
  MultidimGlueCexp.v
  MultidimGlueApi.v
  MultidimGlueCompCertBridge.v
  NegativeWitnesses.v
  Extract.v
  ExtractDiff.v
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
PARITY_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
CURRENT_GATE=0

finish() {
  rc=$?
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" \
    "$PARITY_JSON" "$SIG_OUT"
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

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" \
  "$MODEL_ROCQ_DIR" "$MULTIDIM_ROCQ_DIR" "$HPTMAP_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes/declarations, encoding, solver caches, shim..."
python3 - "$HOLES_JSON" "$FVAL_ROCQ_DIR/zarith_shim.ml" "${ROCQ_FILES[@]}" <<'PY'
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
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

out_path = pathlib.Path(sys.argv[1])
fval_shim = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

on_disk = sorted(p.name for p in pathlib.Path(".").glob("*.v"))
if sorted(files) != on_disk:
    sys.exit(f"ERROR: .v files on disk {on_disk} differ from audited list {sorted(files)}")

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
    hits.append(f"{c}: solver cache file in source tree")

outputs = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o"))
    or p.name == "_build"
)
for o in outputs:
    hits.append(f"{o}: build output in source tree")

shim = pathlib.Path("zarith_shim.ml")
if not shim.is_file() or not fval_shim.is_file():
    hits.append(f"zarith_shim.ml or {fval_shim} is missing")
elif shim.read_bytes() != fval_shim.read_bytes():
    hits.append(f"zarith_shim.ml is not byte-identical to {fval_shim}")
for stray in ("float_shim.ml", "float_shim_stubs.c"):
    if pathlib.Path(stray).exists():
        hits.append(f"{stray}: float shim in an integer-only domain")
for script in ("verify.sh",):
    raw = pathlib.Path(script).read_bytes()
    if b"\r" in raw or any(c > 127 for c in raw):
        hits.append(f"{script}: CR line ending or non-ASCII byte")

if hits:
    print("ERROR: Source hygiene failures:")
    for h in hits:
        print("  " + h)
    sys.exit(1)

out_path.write_text(
    json.dumps({
        "admitted_count": admitted,
        "files": len(files),
        "zarith_shim_sha256": hashlib.sha256(shim.read_bytes()).hexdigest(),
    }) + "\n",
    encoding="utf-8", newline="\n")
print(f"  Verified: 0 forbidden proof holes/declarations across {len(files)} .v files; shim parity OK.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 8-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" \
  "$WORK_DIR/model" "$WORK_DIR/multidim" "$WORK_DIR/hptmap" "$WORK_DIR/multidim_glue"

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

copy_theory_no_extract "$IVAL_ROCQ_DIR" "$WORK_DIR/ival"
copy_theory_no_extract "$FVAL_ROCQ_DIR" "$WORK_DIR/fval"
copy_theory_no_extract "$OFFSETMAP_ROCQ_DIR" "$WORK_DIR/offsetmap"
copy_theory_no_extract "$CVALUE_ROCQ_DIR" "$WORK_DIR/cvalue"
copy_theory_no_extract "$MODEL_ROCQ_DIR" "$WORK_DIR/model"
copy_theory_no_extract "$MULTIDIM_ROCQ_DIR" "$WORK_DIR/multidim"
copy_theory_no_extract "$HPTMAP_ROCQ_DIR" "$WORK_DIR/hptmap"
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/multidim_glue/"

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
  "$MODEL_ROCQ_DIR" "$MULTIDIM_ROCQ_DIR" "$HPTMAP_ROCQ_DIR" \( -name '*.lia.cache' -o -name '*.nia.cache' -o -name '*.nra.cache' \) -print)"
if [ -n "$CACHE_FILES" ]; then
  echo "ERROR: solver cache files found: $CACHE_FILES" >&2
  exit 1
fi
echo "  Dune build succeeded in ${BUILD_SECONDS}s."

CURRENT_GATE=3
echo "[3/6] Verifying Print Assumptions outputs (strict three-class audit against every Theorem)..."
python3 - "$BUILD_LOG" "$ASSUMP_JSON" "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

def strip_coq_comments(text: str) -> str:
    out, i, n, depth = [], 0, len(text), 0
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
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

log_text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
out_path = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

theorems_by_file = {}
lemmas_by_file = {}
lines_by_file = {}
declared_theorems = []
for fname in files:
    raw = pathlib.Path(fname).read_text(encoding="utf-8")
    lines_by_file[fname] = len(raw.splitlines())
    clean = strip_coq_comments(raw)
    thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", clean, re.M)
    lems = re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", clean, re.M)
    theorems_by_file[fname] = len(thms)
    lemmas_by_file[fname] = len(lems)
    mod = pathlib.Path(fname).stem
    for t in thms:
        declared_theorems.append(f"{mod}.{t}")

extract_clean = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
audited = re.findall(r"^\s*Print\s+Assumptions\s+([A-Za-z0-9_.']+)\s*\.", extract_clean, re.M)

if sorted(declared_theorems) != sorted(audited):
    missing = sorted(set(declared_theorems) - set(audited))
    extra = sorted(set(audited) - set(declared_theorems))
    sys.exit(f"ERROR: Print Assumptions mismatch. missing={missing} extra={extra}")

STDLIB_4 = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
}
EVENTS_2 = {
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
}

blocks = []
lines = log_text.splitlines()
i = 0
while i < len(lines):
    line = lines[i].strip()
    if line == "Closed under the global context":
        blocks.append(set())
        i += 1
    elif line == "Axioms:":
        axioms = set()
        i += 1
        while i < len(lines):
            l = lines[i]
            if l.strip() == "Closed under the global context" or l.strip() == "Axioms:" or l.startswith("File "):
                break
            m = re.match(r"^([A-Za-z0-9_.']+)\s*:", l)
            if m:
                axioms.add(m.group(1))
            i += 1
        blocks.append(axioms)
    else:
        i += 1

if len(blocks) != len(audited):
    sys.exit(f"ERROR: Parsed {len(blocks)} Print Assumptions outputs, expected {len(audited)}")

closed_cnt = 0
stdlib_only_cnt = 0
stdlib_events_cnt = 0
unexpected = []
for thm, axs in zip(audited, blocks):
    if not axs:
        closed_cnt += 1
    elif axs <= STDLIB_4:
        if not thm.startswith("MultidimGlueCompCertBridge."):
            unexpected.append({"theorem": thm, "axioms": sorted(axs)})
        else:
            stdlib_only_cnt += 1
    elif axs <= (STDLIB_4 | EVENTS_2):
        if not thm.startswith("MultidimGlueCompCertBridge."):
            unexpected.append({"theorem": thm, "axioms": sorted(axs)})
        else:
            stdlib_events_cnt += 1
    else:
        unexpected.append({"theorem": thm, "axioms": sorted(axs)})

if unexpected:
    sys.exit(f"ERROR: Unexpected axioms: {unexpected}")

out_path.write_text(json.dumps({
    "theorems_total": len(declared_theorems),
    "lemmas_total": sum(lemmas_by_file.values()),
    "proved_statements_total": len(declared_theorems) + sum(lemmas_by_file.values()),
    "lines_total": sum(lines_by_file.values()),
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "lines_by_file": lines_by_file,
    "closed_under_global_context": closed_cnt,
    "stdlib_4_axioms_only": stdlib_only_cnt,
    "stdlib_4_plus_compcert_events": stdlib_events_cnt,
    "unexpected_axioms": unexpected,
}) + "\n", encoding="utf-8", newline="\n")
print(f"  Verified: {len(declared_theorems)} theorems audited "
      f"({closed_cnt} closed, {stdlib_only_cnt} Stdlib-4 bridge, {stdlib_events_cnt} Stdlib-4+Events bridge, 0 unexpected).")
PY

CURRENT_GATE=4
echo "[4/6] Extraction hygiene, byte-identical parity with committed extracted/, Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (multidim_glue_rocq); ExtractDiff.v extracts what the
# differential harness links (multidim_glue_diff_rocq): the same values and the operations no
# Frama-C file names.
python3 - "$BUILD_DIR/default" "$EXTRACT_JSON" <<'PY'
import hashlib, json, pathlib, re, sys

gen_dir = pathlib.Path(sys.argv[1])
out_path = pathlib.Path(sys.argv[2])
comm_dir = pathlib.Path("extracted")
EXPECTED = (
    "multidim_glue_rocq.ml",
    "multidim_glue_rocq.mli",
    "multidim_glue_diff_rocq.ml",
    "multidim_glue_diff_rocq.mli",
)

stats = {}
for fname in EXPECTED:
    gen = gen_dir / fname
    comm = comm_dir / fname
    if not gen.is_file():
        sys.exit(f"ERROR: Freshly extracted file missing: {gen}")
    if not comm.is_file():
        sys.exit(f"ERROR: Committed extracted file missing: {comm}")
    gb = gen.read_bytes()
    cb = comm.read_bytes()
    if gb != cb:
        sys.exit(f"ERROR: Committed {comm} differs from fresh extraction {gen}")
    text = cb.decode("utf-8")
    for pat in (r"Obj\.magic", r"assert false", r"==", r"\bref\b", r":=", r"Float\."):
        if re.search(pat, text):
            sys.exit(f"ERROR: Forbidden pattern {pat!r} found in {comm}")
    stats[fname] = {
        "lines": len(text.splitlines()),
        "bytes": len(cb),
        "sha256": hashlib.sha256(cb).hexdigest(),
    }
extras = sorted(p.name for p in comm_dir.iterdir() if p.name not in EXPECTED)
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

out_path.write_text(json.dumps(stats) + "\n", encoding="utf-8", newline="\n")
print("  Verified: extracted/multidim_glue_{,diff_}rocq.{ml,mli} match the fresh build byte-for-byte; "
      "0 Obj.magic / assert false / == / ref / Float.")
PY
python3 - "$PARITY_JSON" <<'PARITY'
import json, pathlib, re, sys

def strip_coq_comments(text):
    # String-aware: a directive such as  Extract Inductive prod => "(*)"  opens no comment.
    out, i, n, depth, in_string = [], 0, len(text), 0, False
    while i < n:
        c = text[i]
        if in_string:
            if text.startswith('""', i):
                if depth == 0:
                    out.append('""')
                i += 2
                continue
            if c == '"':
                in_string = False
        elif c == '"':
            in_string = True
        elif text.startswith("(*", i):
            depth += 1
            i += 2
            continue
        elif text.startswith("*)", i) and depth > 0:
            depth -= 1
            i += 2
            continue
        if depth == 0 or c == "\n":
            out.append(c)
        i += 1
    if depth or in_string:
        sys.exit("ERROR: unterminated comment or string")
    return "".join(out)

SOURCES = {name: strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
           for name in ("Extract.v", "ExtractDiff.v")}

def sentences(name):
    return [" ".join(s.split()) for s in re.split(r"\.\s*\n", SOURCES[name]) if s.strip()]

def directives(name):
    # Every extraction setting: Extract Inductive / Constant / Inlined Constant, Extraction
    # Language / Blacklist / Inline ..., Set and Unset Extraction ...; the Extraction command
    # that names the roots is not one.
    return [s for s in sentences(name)
            if (s.startswith(("Extract ", "Extraction ", "Set Extraction ", "Unset Extraction "))
                and not s.startswith('Extraction "'))]

for name in SOURCES:
    if re.search(r"^\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s", SOURCES[name], re.M):
        sys.exit(f"ERROR: {name} must not state theorems or lemmas")
if re.search(r"^\s*Print\s+Assumptions\b", SOURCES["ExtractDiff.v"], re.M):
    sys.exit("ERROR: the axiom audit (Print Assumptions) belongs to Extract.v")
core_directives = directives("Extract.v")
if not core_directives or core_directives != directives("ExtractDiff.v"):
    sys.exit("ERROR: Extract.v and ExtractDiff.v state different extraction directives")
imports = [[s for s in sentences(name) if s.startswith("From ")] for name in SOURCES]
if imports[0] != imports[1]:
    sys.exit("ERROR: Extract.v and ExtractDiff.v import different modules")

QUALIFIED = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)+$")

def roots(name, target):
    # The roots are the qualified names after the file name of the one Extraction command
    # (IvalSpec.top, MultidimApi.api_mk_cfg, MultidimGlueApi.api_glue_...), up to its final
    # period, which ends the file.
    text = SOURCES[name]
    found = re.findall(r'^Extraction\s+"([^"]+)"', text, re.M)
    if found != [target]:
        sys.exit(f"ERROR: {name} must hold exactly one Extraction command, to {target}: {found}")
    start = re.search(r'^Extraction\s+"[^"]+"', text, re.M).end()
    body = text[start:].strip()
    if not body.endswith("."):
        sys.exit(f"ERROR: the Extraction command of {name} must end the file")
    names = body[:-1].split()
    bad = [r for r in names if not QUALIFIED.match(r)]
    if bad or not names:
        sys.exit(f"ERROR: {name} names roots that are not qualified identifiers: {bad}")
    if len(set(names)) != len(names):
        sys.exit(f"ERROR: duplicate root in {name}")
    return names

core_roots = roots("Extract.v", "multidim_glue_rocq.ml")
diff_roots = roots("ExtractDiff.v", "multidim_glue_diff_rocq.ml")
# The harness module names every root of the module Frama-C links.
not_in_diff = [r for r in core_roots if r not in diff_roots]
if not_in_diff:
    sys.exit(f"ERROR: roots of Extract.v that are not roots of ExtractDiff.v: {not_in_diff}")
short = [r.rsplit(".", 1)[1] for r in diff_roots]
if len(set(short)) != len(short):
    sys.exit("ERROR: two roots of ExtractDiff.v share an unqualified name")

def split_blocks(text):
    lines = []
    for line in text.split("\n"):
        # A module header and its closing line are blocks of their own: two extractions of
        # the same module (Nat, Pos, Coq_Pos, N, Coq_N, Z) keep the items each needs.
        if re.match(r"^\s*(module \w+ [=:]|struct|sig|end)\s*$", line):
            lines += ["", line, ""]
        else:
            lines.append(line)
    return [b.strip("\n") for b in "\n".join(lines).split("\n\n") if b.strip()]

# Every block of the core module appears verbatim in the diff module: the code Frama-C links is
# code the differential harness runs.
shared = {}
for ext in ("ml", "mli"):
    core = split_blocks(pathlib.Path(f"extracted/multidim_glue_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(split_blocks(pathlib.Path(f"extracted/multidim_glue_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of multidim_glue_rocq.{ext} are not in "
                 f"multidim_glue_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

pathlib.Path(sys.argv[1]).write_text(json.dumps({
    "directives": len(core_directives),
    "core_blocks_in_diff_module": shared,
    "core_roots": core_roots,
    "diff_roots": diff_roots,
    "core_operations": len(core_roots),
    "diff_operations": len(diff_roots),
}) + "\n", encoding="utf-8", newline="\n")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of multidim_glue_rocq found verbatim in "
      f"multidim_glue_diff_rocq; {len(core_roots)} roots in Extract.v, all among the {len(diff_roots)} "
      "of ExtractDiff.v.")
PARITY

CURRENT_GATE=5
echo "[5/6] Compiling both extractions against zarith_shim.ml, MULTIDIM_GLUE_CORE / MULTIDIM_GLUE_DIFF interfaces and smoke test..."
cp -f zarith_shim.ml extracted/multidim_glue_rocq.ml extracted/multidim_glue_rocq.mli \
  extracted/multidim_glue_diff_rocq.ml extracted/multidim_glue_diff_rocq.mli "$TMP_COMPILE/"
python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/multidim_glue_rocq.mli" \
  "$TMP_COMPILE/multidim_glue_diff_rocq.mli" MultidimGlueApi.v "$PARITY_JSON" <<'PY'
import json, pathlib, re, sys

# What Frama-C links: the 33 values of Multidim_glue_rocq that a Frama-C file names
# (dropin-integration/eva_plugins/verified_multidim/verified_multidim.ml), with the types of
# the extracted interface. top is IvalSpec.top.
MULTIDIM_GLUE_CORE_SIG = """module type MULTIDIM_GLUE_CORE = sig
  open Multidim_glue_rocq
  val top : itv
  val api_mk_cfg : bool -> int -> (comp_id -> field_id list) -> cfg
  val api_mv_to_bit : mval -> bit
  val api_glue_co_eval_exp : oracle -> bexp -> itv
  val api_glue_bound_of_exp_guarded : oracle -> bexp -> mbound option
  val api_glue_cloc_of_var : base_id0 -> mtyp -> cloc
  val api_glue_mk_cm_hc :
    (cm_entry ptree -> cm_entry ptree) -> (cm_entry ptree -> cm_entry ptree -> bool) ->
    (pset -> pset) -> (pset -> pset -> bool) -> (mem -> mem) -> (mem -> mem -> bool) ->
    (cm_entry -> cm_entry) -> (cm_entry -> cm_entry -> bool) -> cm_hc
  val api_glue_ps_empty : pset
  val api_glue_ps_add_hc : (pset -> pset) -> Zarith_shim.z -> pset -> pset
  val api_glue_cm_top : cm_state
  val api_glue_cm_is_empty : cm_state -> bool
  val api_glue_cm_cardinal : cm_state -> int
  val api_glue_cm_get : oracle -> cm_state -> cloc -> mval option
  val api_glue_cm_filter_ps_hc : cm_hc -> pset -> cm_state -> cm_state
  val api_glue_cm_is_included_hc : cm_hc -> cm_state -> cm_state -> bool
  val api_glue_cm_overwrite_ps_hc : cm_hc -> cfg -> pset -> cm_state -> cm_state -> cm_state
  val api_glue_dom_enter_scope_hc :
    cm_hc -> cfg -> (base_id0 -> bool) -> oracle -> (base_id0 * mtyp) list -> cm_state -> cm_state
  val api_glue_dom_leave_scope_hc : cm_hc -> cfg -> oracle -> base_id0 list -> cm_state -> cm_state
  val api_glue_cexp_cloc_of_var_raw : oracle -> base_id0 -> md_raw_offset -> cloc
  val api_glue_cexp_cloc_of_bases : base_id0 list -> cloc option
  val api_glue_cexp_extract_lval : bool -> bool -> oracle -> cm_state -> cloc option -> md_extract_res
  val api_glue_cexp_start_call_hc :
    cm_hc -> cfg -> (base_id0 -> bool) -> (base_id0 -> mtyp option) -> oracle -> bool ->
    dom_arg list -> cm_state -> cm_state
  val api_glue_cexp_finalize_call_hc : bool -> cm_state -> cm_state
  val api_glue_cexp_logic_assign_hc :
    cm_hc -> cfg -> (base_id0 -> bool) -> (base_id0 -> mtyp option) -> oracle -> cloc option ->
    bool -> cm_state -> cm_state
  val api_glue_cexp_init_var_hc :
    cm_hc -> cfg -> (base_id0 -> bool) -> (base_id0 -> mtyp option) -> oracle -> cloc option ->
    bool -> cm_state -> cm_state
  val api_glue_cexp_init_var_type_hc :
    cm_hc -> cfg -> (base_id0 -> bool) -> (base_id0 -> mtyp option) -> oracle -> base_id0 ->
    mtyp -> cm_state -> cm_state
  val api_glue_cm_join_fast_hc :
    cm_hc -> (cm_state -> cm_state -> bool) -> cfg -> bioracle -> cm_state -> cm_state -> cm_state
  val api_glue_cm_widen_fast_hc :
    cm_hc -> (cm_state -> cm_state -> bool) -> cfg -> bioracle -> (base_id0 -> Zarith_shim.z list) ->
    cm_state -> cm_state -> cm_state
  val api_glue_cm_narrow_fast_hc :
    cm_hc -> (cm_state -> cm_state -> bool) -> cm_state -> cm_state -> cm_state
  val api_glue_cexp_cloc_of_mem_raw_opt :
    comp_env -> (base_id0 -> mtyp option) -> oracle -> mtyp -> mbound option -> md_raw_offset ->
    (base_id0 * itv option) list option -> cloc option
  val api_glue_cexp_assume_step_hc_fold :
    cm_hc -> cfg -> (base_id0 -> bool) ->
    (cm_state -> (((oracle * cloc option) * mval) * bool) option) list -> cm_state -> cm_state option
  val api_glue_cexp_assign_hc_after_steps :
    cm_hc -> cfg -> (base_id0 -> bool) -> (base_id0 -> mtyp option) -> bool ->
    (cm_state -> (((oracle * cloc option) * mval) * bool) option) list ->
    (cm_state -> ((oracle * cloc option) * bexp option) * dom_assigned_val) -> cm_state ->
    cm_state option
  val api_glue_dom_acsl_extension_hc : cm_hc -> cfg -> md_acsl_ext -> cm_state -> cm_state
end

(* What Frama-C links: the 33 values of Extract.v. *)
module Core_check : MULTIDIM_GLUE_CORE = Multidim_glue_rocq
"""

# What the differential harness links (Multidim_glue_diff_rocq, ExtractDiff.v): IvalSpec.top,
# the 10 MultidimApi operations of the previous extraction and every api_* definition of
# MultidimGlueApi.v.
MULTIDIM_API_OPS = """
api_mk_cfg api_mv_top api_mv_of_int api_mv_of_itv api_mv_of_bit api_mv_to_bit
api_mv_to_integer api_mv_is_initialized api_mv_join api_mv_narrow
""".split()
MULTIDIM_GLUE_DIFF = MULTIDIM_API_OPS + """
api_glue_ityp_eval api_glue_be_eval api_glue_be_vars api_glue_be_linearity api_glue_co_eval_exp
api_glue_guard_no_wrap api_glue_bound_of_exp_guarded api_glue_incr_of_exp_guarded
api_glue_ao_in_bounds api_glue_add_index_checked api_glue_cloc_empty api_glue_cloc_singleton
api_glue_cloc_of_var api_glue_cloc_bases api_glue_cloc_to_singleton api_glue_cloc_is_singleton
api_glue_cloc_to_singleton_var api_glue_cloc_references api_glue_cloc_append_offset_checked
api_glue_cloc_of_lval_var api_glue_cloc_of_lval_mem api_glue_mk_cm_hc api_glue_ps_empty
api_glue_ps_add_hc api_glue_mem_vars api_glue_cm_top api_glue_cm_is_empty api_glue_cm_cardinal
api_glue_cm_find_mem api_glue_cm_find_refs api_glue_cm_add_references api_glue_cm_add_references_hc
api_glue_cm_write_base api_glue_cm_write_base_hc api_glue_cm_update_var_references
api_glue_cm_update_var_references_hc api_glue_cm_update_references api_glue_cm_update_references_hc
api_glue_cm_get api_glue_cm_extract api_glue_cm_set api_glue_cm_set_hc api_glue_cm_replace
api_glue_cm_replace_hc api_glue_cm_erase api_glue_cm_erase_hc api_glue_cm_reinforce
api_glue_cm_reinforce_hc api_glue_cm_segmentation_hint api_glue_cm_segmentation_hint_hc
api_glue_cm_remove api_glue_cm_remove_hc api_glue_cm_set_tracking api_glue_cm_set_tracking_hc
api_glue_cm_filter_ps_hc api_glue_cm_is_included api_glue_cm_is_included_hc api_glue_cm_join
api_glue_cm_join_hc api_glue_cm_widen api_glue_cm_widen_hc api_glue_cm_narrow api_glue_cm_narrow_hc
api_glue_cm_overwrite api_glue_cm_overwrite_hc api_glue_cm_overwrite_ps_hc api_glue_dom_assign
api_glue_dom_assign_hc api_glue_dom_assume api_glue_dom_assume_hc api_glue_dom_start_call
api_glue_dom_start_call_hc api_glue_dom_finalize_call api_glue_dom_finalize_call_hc
api_glue_dom_enter_scope api_glue_dom_enter_scope_hc api_glue_dom_leave_scope
api_glue_dom_leave_scope_hc api_glue_dom_array_partition api_glue_dom_array_partition_hc
api_glue_dom_eva_domain_scope api_glue_dom_eva_domain_scope_hc api_glue_dom_memexec_reuse
api_glue_dom_memexec_reuse_hc api_glue_cexp_bound_bounds api_glue_cexp_aoffset_of_raw
api_glue_cexp_bits_pts api_glue_cexp_cloc_of_var_raw api_glue_cexp_cloc_of_mem_raw
api_glue_cexp_cloc_of_bases api_glue_cexp_extract_lval api_glue_cexp_assume_step_hc
api_glue_cexp_assign_hc api_glue_cexp_start_call_hc api_glue_cexp_finalize_call_hc
api_glue_cexp_logic_assign_hc api_glue_cexp_init_var_hc api_glue_cexp_init_var_type_hc
api_glue_cm_join_fast_hc api_glue_cm_widen_fast_hc api_glue_cm_narrow_fast_hc
api_glue_cexp_cloc_of_mem_raw_opt api_glue_cexp_assume_step_hc_fold
api_glue_cexp_assign_hc_after_steps api_glue_dom_acsl_extension_hc
""".split()

def vals(path):
    return re.findall(r"^val\s+([a-z_][A-Za-z0-9_']*)\s*:", pathlib.Path(path).read_text(encoding="utf-8"), re.M)

core_mli, diff_mli = vals(sys.argv[2]), vals(sys.argv[3])
parity = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))
if len(set(MULTIDIM_GLUE_DIFF)) != len(MULTIDIM_GLUE_DIFF):
    sys.exit("ERROR: duplicate api_* value in MULTIDIM_GLUE_DIFF")
if len(set(diff_mli)) != len(diff_mli) or len(set(core_mli)) != len(core_mli):
    sys.exit("ERROR: duplicate value in an extracted interface")
diff_api = [v for v in diff_mli if v.startswith("api_")]
if set(diff_api) != set(MULTIDIM_GLUE_DIFF):
    sys.exit(
        "ERROR: MULTIDIM_GLUE_DIFF drifted from the extracted interface of multidim_glue_diff_rocq: "
        f"missing {sorted(set(diff_api) - set(MULTIDIM_GLUE_DIFF))}, "
        f"extra {sorted(set(MULTIDIM_GLUE_DIFF) - set(diff_api))}"
    )
glue_defs = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", pathlib.Path(sys.argv[4]).read_text(encoding="utf-8"), re.M)
if sorted(glue_defs) != sorted(n for n in MULTIDIM_GLUE_DIFF if n not in MULTIDIM_API_OPS):
    sys.exit(
        "ERROR: the api_* definitions of MultidimGlueApi.v differ from MULTIDIM_GLUE_DIFF: "
        f"{sorted(set(glue_defs) ^ (set(MULTIDIM_GLUE_DIFF) - set(MULTIDIM_API_OPS)))}"
    )
# The roots of ExtractDiff.v are IvalSpec.top and these operations, qualified by their module.
expected_diff_roots = ["IvalSpec.top"] + [
    ("MultidimApi." if n in MULTIDIM_API_OPS else "MultidimGlueApi.") + n for n in MULTIDIM_GLUE_DIFF
]
if parity["diff_roots"] != expected_diff_roots:
    sys.exit(f"ERROR: the roots of ExtractDiff.v differ from MULTIDIM_GLUE_DIFF: "
             f"{sorted(set(parity['diff_roots']) ^ set(expected_diff_roots))}")
if "top" not in diff_mli:
    sys.exit("ERROR: the extracted multidim_glue_diff_rocq.mli does not declare top")

# MULTIDIM_GLUE_CORE names exactly the roots of Extract.v (IvalSpec.top is extracted as top),
# and the core interface declares each of them.
core_names = re.findall(r"^  val\s+([a-z_][A-Za-z0-9_']*)\s*:", MULTIDIM_GLUE_CORE_SIG, re.M)
core_roots = parity["core_roots"]
expected = [r.rsplit(".", 1)[1] for r in core_roots]
if sorted(core_names) != sorted(expected) or len(set(core_names)) != len(core_names):
    sys.exit(f"ERROR: MULTIDIM_GLUE_CORE and the roots of Extract.v differ: {sorted(set(core_names) ^ set(expected))}")
if not set(core_roots) <= set(expected_diff_roots):
    sys.exit("ERROR: a root of Extract.v is not a root of ExtractDiff.v")
absent = sorted(set(core_names) - set(core_mli))
if absent:
    sys.exit(f"ERROR: the extracted multidim_glue_rocq.mli does not declare {absent}")

uses = "\n".join(f"  ignore Multidim_glue_diff_rocq.{n};" for n in ["top", *MULTIDIM_GLUE_DIFF])
code = MULTIDIM_GLUE_CORE_SIG + f"""
(* What the differential harness links: every value of MULTIDIM_GLUE_DIFF and top. *)
let () =
{uses}
  ignore Core_check.api_glue_cm_top;
  print_endline "DIFF_HARNESS_OPS={len(expected_diff_roots)}";
  print_endline "FRAMA_C_FACING_OPS={len(core_names)}";
  print_endline "  OCaml MULTIDIM_GLUE_CORE signature and MULTIDIM_GLUE_DIFF values checked."
"""
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline="\n")
print(f"  MULTIDIM_GLUE_DIFF declares {len(MULTIDIM_GLUE_DIFF)} api_* values (= multidim_glue_diff_rocq.mli; "
      f"{len(glue_defs)} of MultidimGlueApi.v); MULTIDIM_GLUE_CORE declares the {len(core_names)} roots of Extract.v.")
PY
cat > "$TMP_COMPILE/smoke.ml" <<'ML'
let z = Z.of_int
let z_of_string = Z.of_string
let z_equal = Z.equal
(* The smoke test runs on the harness module, which holds every definition of the module
   Frama-C links (gate 4) and the operations below that no Frama-C file names. *)
open Multidim_glue_diff_rocq

let o_top _ = { min = None; max0 = None; rem = z 0; modu = z 1 }
let cfg = api_mk_cfg false 8 (fun _ -> [])

let () =
  (* 1. Total oracle on AddrDiff *)
  let ad = BEAddrDiff (z 10, [BEVar (z 0)], [BEConst (z 0)]) in
  let _iv = api_glue_co_eval_exp o_top ad in
  (* 2. Linearity on AddrDiff detects dependency on var 0 *)
  (match api_glue_be_linearity (z 0) ad with
   | Some k when z_equal k (z 1) -> ()
   | _ -> failwith "linearity_addrof smoke failed");
  (* 3. Unsigned wraparound guard blocks wrapping bound & incr *)
  let wrap_e = BEAdd (IUnsigned (z 32), BEVar (z 0), BEConst (z_of_string "4294967295")) in
  (match api_glue_bound_of_exp_guarded o_top wrap_e with
   | None -> ()
   | Some _ -> failwith "bound_unsigned_wrap smoke failed");
  let decr_e = BESub (IUnsigned (z 32), BEVar (z 0), BEConst (z 1)) in
  (match api_glue_incr_of_exp_guarded o_top (z 0) decr_e with
   | None -> ()
   | Some _ -> failwith "incr_unsigned_wrap smoke failed");
  (* 4. Checked inner-array indexing rejects out-of-range p[5] on int[4][4] *)
  let tint = TInt (z 32, true) in
  let mat = TArr (TArr (tint, Some (z 4)), Some (z 4)) in
  let m00 = AIndex (BConst (z 0), BConst (z 0), TArr (tint, Some (z 4)),
              AIndex (BConst (z 0), BConst (z 0), tint, ANoOffset tint)) in
  (match api_glue_add_index_checked o_top mat m00 (BConst (z 5)) with
   | None -> ()
   | Some _ -> failwith "add_index_checked smoke failed");
  (match api_glue_add_index_checked o_top mat m00 (BConst (z 3)) with
   | Some _ -> ()
   | None -> failwith "add_index_checked valid smoke failed");
  (* 5. Copy preserves referers, scope preserves referers, narrow preserves referers *)
  let arr_t = TArr (tint, Some (z 10)) in
  let arr_m = MArray (tint, (BConst (z 0), z 0),
    [(MRaw BUninit, (BVar (z 0, z 0), z 0));
     (MScalar (api_mv_of_int (z 7), tint), (BVar (z 0, z 1), z 0));
     (MRaw BUninit, (BConst (z 10), z 0))], BUninit) in
  let st = api_glue_cm_write_base api_glue_cm_top (z 1) arr_m in
  let st_cp = api_glue_cm_replace cfg (fun _ -> false) o_top st
    (api_glue_cloc_of_var (z 2) arr_t) (api_glue_cloc_of_var (z 1) arr_t) in
  let refs_cp = api_glue_cm_find_refs st_cp (z 0) in
  if not (List.exists (z_equal (z 2)) refs_cp) then failwith "copy_loses_referers smoke failed";
  let st_sc = api_glue_cm_set_tracking st [z 1] in
  let refs_sc = api_glue_cm_find_refs st_sc (z 0) in
  if not (List.exists (z_equal (z 1)) refs_sc) then failwith "scope_drops_referers smoke failed";
  let st_ov = api_glue_cm_overwrite cfg [z 0] st api_glue_cm_top in
  if api_glue_mem_vars (api_glue_cm_find_mem st_ov (z 1)) <> [] then
    failwith "memexec_stale_bounds smoke failed";
  print_endline "  Smoke test passed: all 8 glue/guard fixes verified at runtime."
ML
(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml
  ocamlfind ocamlopt -package zarith -c multidim_glue_rocq.mli
  ocamlfind ocamlopt -package zarith -c multidim_glue_rocq.ml
  ocamlfind ocamlopt -package zarith -c multidim_glue_diff_rocq.mli
  ocamlfind ocamlopt -package zarith -c multidim_glue_diff_rocq.ml
  ocamlfind ocamlopt -package zarith -linkpkg zarith_shim.cmx multidim_glue_rocq.cmx \
    multidim_glue_diff_rocq.cmx sig_check.ml -o sig_check
  ./sig_check
  ocamlfind ocamlopt -package zarith -linkpkg zarith_shim.cmx multidim_glue_diff_rocq.cmx smoke.ml -o smoke
  ./smoke
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Checking NegativeWitnesses metadata and writing rocq_report.json..."
python3 - "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" "$DIFF_REPORT" "$BUILD_SECONDS" \
  "$PARITY_JSON" "$SIG_OUT" <<'PY'
import json, pathlib, re, subprocess, sys

holes = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
assump = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
extract = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
diff_path = pathlib.Path(sys.argv[4])
build_seconds = float(sys.argv[5])
parity = json.loads(pathlib.Path(sys.argv[6]).read_text(encoding="utf-8"))
sig_out = pathlib.Path(sys.argv[7]).read_text(encoding="utf-8")

# Gate 5 checked both interfaces against the roots that gate 4 read from Extract.v and
# ExtractDiff.v.
for key, label in (("core_operations", "FRAMA_C_FACING_OPS"), ("diff_operations", "DIFF_HARNESS_OPS")):
    m = re.search(rf"^{label}=(\d+)$", sig_out, re.M)
    if not m or int(m.group(1)) != parity[key]:
        sys.exit(f"ERROR: sig_check did not check the {parity[key]} roots behind {label}")
if "Smoke test passed" not in sig_out:
    sys.exit("ERROR: the smoke test did not report a pass")

nw_text = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witnesses = []
for m in re.finditer(
    r"WITNESS\s+stem=(\S+)\s+class=(\S+)\s+file=(\S+)\s+lines=(\S+)\s+diff=(\S+)",
    nw_text,
):
    stem, cls, ufile, lines, diff_id = m.groups()
    if f"Theorem refute_{stem}" not in nw_text:
        sys.exit(f"ERROR: Missing Theorem refute_{stem} in NegativeWitnesses.v")
    if f"Theorem fixed_{stem}_satisfies_spec" not in nw_text:
        sys.exit(f"ERROR: Missing Theorem fixed_{stem}_satisfies_spec in NegativeWitnesses.v")
    witnesses.append({
        "stem": stem, "class": cls, "file": ufile, "lines": lines, "diff": diff_id
    })

notes = []
if diff_path.is_file():
    diff = json.loads(diff_path.read_text(encoding="utf-8"))
    by_id = {b["bug_id"]: b for b in diff.get("known_bugs", [])}
    for w in witnesses:
        if w["class"] == "bug":
            entry = by_id.get(w["diff"])
            if entry is None:
                notes.append(f"diff_report missing bug_id {w['diff']}")
            elif not entry.get("reproduced_live"):
                sys.exit(f"ERROR: bug witness {w['diff']} not reproduced_live in diff_report.json")
else:
    notes.append("diff_report.json not yet generated")

rocq_ver = subprocess.check_output(["coqc", "--version"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

report = {
    "track": "B",
    "tool": "rocq",
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "status": "passed",
    "gates_passed": 6,
    "gates_total": 6,
    "build_seconds": build_seconds,
    "admitted_count": holes["admitted_count"],
    "zarith_shim_sha256": holes["zarith_shim_sha256"],
    "theorems_total": assump["theorems_total"],
    "lemmas_total": assump["lemmas_total"],
    "proved_statements_total": assump["proved_statements_total"],
    "lines_total": assump["lines_total"],
    "theorems_by_file": assump["theorems_by_file"],
    "lemmas_by_file": assump["lemmas_by_file"],
    "lines_by_file": assump["lines_by_file"],
    "axiom_audit": {
        "closed_under_global_context": assump["closed_under_global_context"],
        "stdlib_4_axioms_only": assump["stdlib_4_axioms_only"],
        "stdlib_4_plus_compcert_events": assump["stdlib_4_plus_compcert_events"],
        "unexpected_axioms": assump["unexpected_axioms"],
    },
    "extraction": extract,
    "extraction_directives_identical": True,
    "extraction_directive_count": parity["directives"],
    "core_blocks_in_diff_module": parity["core_blocks_in_diff_module"],
    "frama_c_facing_operations": parity["core_operations"],
    "diff_harness_operations": parity["diff_operations"],
    "negative_witnesses": witnesses,
    "notes": notes,
}
pathlib.Path("rocq_report.json").write_text(
    json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n"
)
print(f"  Wrote rocq_report.json ({len(witnesses)} witnesses, {len(notes)} notes). ALL 6/6 GATES PASSED.")
PY
