#!/usr/bin/env bash
# Offline verification of gauges-verified (Rocq 9.2, Track B): Frama-C 34.0~beta
# Eva "gauges" abstract domain (affine relations between variables and loop
# counters: bounds, gauges, loop lifecycle, join, widening, expression
# translation, assignment, backward reduction) proved against upstream
# CompCert 3.18 Clight, composed on HptmapVerified, IvalVerified, FvalVerified,
# OffsetmapVerified and CvalueVerified.  Six gates; any failure exits non-zero
# and leaves a rocq_report.json with "status": "failed".  The source tree is
# only written in rocq_report.json (gate 6); extracted/ is compared, never
# rewritten.  Extract.v extracts what Frama-C links (gauges_core_rocq: the
# values a Frama-C file names); ExtractDiff.v extracts what the differential
# harness links (gauges_diff_rocq: those and the operations no Frama-C file
# names), under the same directives.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

HPTMAP_ROCQ_DIR="${HPTMAP_ROCQ_DIR:-../../hptmap-verified/rocq}"
IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
DIFF_REPORT="${GAUGES_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  GaugesTypes.v
  GaugesBounds.v
  GaugesLattice.v
  GaugesTransfer.v
  GaugesCexp.v
  GaugesApi.v
  GaugesCompCertBridge.v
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

# A report of an earlier run must never survive a failing run.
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
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" \
    "$EXTRACT_JSON" "$PARITY_JSON" "$SIG_OUT"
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

for dep_dir in "$HPTMAP_ROCQ_DIR" "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

CURRENT_GATE=1
echo "[1/6] Source hygiene: forbidden proof holes and declarations (comment-stripped), encoding, solver caches, shim..."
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
            elif text[i] == chr(10):
                out.append(chr(10))
            i += 1
    return "".join(out)

out_path = pathlib.Path(sys.argv[1])
fval_shim = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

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
    if bytes([13]) in raw:
        hits.append(f"{fname}: CR line ending")
    if bytes([9]) in raw:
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
outputs = sorted(
    str(p) for p in pathlib.Path(".").rglob("*")
    if p.name.endswith((".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o"))
    or p.name == "_build"
)
for o in outputs:
    hits.append(f"{o}: build output in the source tree")

# Integer-only domain: the only shim is the audited Zarith shim of fval-verified.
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
        "zarith_shim_sha256": hashlib.sha256(shim.read_bytes()).hexdigest(),
    }) + chr(10),
    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      "(ASCII, LF, no tabs, no solver cache, no build output); zarith_shim.ml byte-identical "
      "to fval-verified, no float shim.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/hptmap" "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" \
  "$WORK_DIR/cvalue" "$WORK_DIR/gauges"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/gauges/"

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
CACHE_FILES="$(find . "$HPTMAP_ROCQ_DIR" "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" \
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
    if fname in ("Extract.v", "ExtractDiff.v"):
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
#   reals           only the 4 standard Stdlib.Reals axioms (bridge theorems
#                   over Values, Cop and Clight.eval_expr)
#   reals_compcert  those plus only the 2 CompCert parameters (bridge
#                   theorems over ClightBigstep.exec_stmt)
# Every theorem outside GaugesCompCertBridge.v must be closed.
FILE_MAX_CLASS = {
    "GaugesTypes": "closed",
    "GaugesBounds": "closed",
    "GaugesLattice": "closed",
    "GaugesTransfer": "closed",
    "GaugesCexp": "closed",
    "GaugesApi": "closed",
    "NegativeWitnesses": "closed",
    "GaugesCompCertBridge": "reals_compcert",
}
RANK = {"closed": 0, "reals": 1, "reals_compcert": 2}
for fname in rocq_files:
    if fname not in ("Extract.v", "ExtractDiff.v") and fname[:-2] not in FILE_MAX_CLASS:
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
incomplete = []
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
    # A non-closed theorem carries exactly the 4 Stdlib.Reals axioms, and the
    # CompCert class exactly those plus the 2 Events parameters.
    want = set()
    if cls != "closed":
        want |= ALLOWED_REALS_AXIOMS
    if cls == "reals_compcert":
        want |= UPSTREAM_COMPCERT_PARAMETERS
    if axs != want:
        incomplete.append((thm, cls, sorted(axs)))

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
if incomplete:
    print("ERROR: Theorems whose axiom set is not exactly the set of their class:")
    for thm, cls, axs in incomplete:
        print(f"  {thm}: class {cls}: {axs}")
    sys.exit(1)

by_file = {}
for cls, names in classes.items():
    for thm in names:
        mod = thm.split(".", 1)[0]
        by_file.setdefault(mod + ".v", {"closed": 0, "reals": 0, "reals_compcert": 0})[cls] += 1

core_not_closed = [t for cls in ("reals", "reals_compcert") for t in classes[cls]
                   if not t.startswith("GaugesCompCertBridge.")]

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
    "zero_axioms_core": not core_not_closed,
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every gauges file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "every theorem outside GaugesCompCertBridge.v closed, 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extractions: zero Obj.magic / assert false / == / mutable refs, identical to extracted/, Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (gauges_core_rocq); ExtractDiff.v extracts what the
# differential harness links (gauges_diff_rocq): the same values and the operations no Frama-C
# file names.
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name gauges_core_rocq.ml | head -n 1)"
EXTRACTED_DIFF_ML="$(find "$BUILD_DIR/default" -name gauges_diff_rocq.ml | head -n 1)"
for fresh in "$EXTRACTED_ML" "$EXTRACTED_DIFF_ML"; do
  if [ -z "$fresh" ] || [ ! -f "${fresh%.ml}.mli" ]; then
    echo "ERROR: extraction did not produce gauges_core_rocq.ml/.mli and gauges_diff_rocq.ml/.mli"
    exit 1
  fi
done
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" \
  "$EXTRACTED_DIFF_ML" "${EXTRACTED_DIFF_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

EXPECTED = ("gauges_core_rocq.ml", "gauges_core_rocq.mli", "gauges_diff_rocq.ml", "gauges_diff_rocq.mli")
sha = {}
for src_s, name in zip(sys.argv[2:6], EXPECTED):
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
    if any(c > 127 for c in fresh):
        sys.exit(f"ERROR: non-ASCII byte in {dst_s}")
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
        # Integer-only domain: no float primitive may be extracted.
        if "Float_shim" in text:
            sys.exit(f"ERROR: Found a reference to Float_shim in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
extras = sorted(p.name for p in pathlib.Path("extracted").iterdir() if p.name not in EXPECTED)
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 float primitives; fresh "
      "extractions byte-identical to extracted/gauges_{core,diff}_rocq.{ml,mli} (LF).")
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
    core = split_blocks(pathlib.Path(f"extracted/gauges_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(split_blocks(pathlib.Path(f"extracted/gauges_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of gauges_core_rocq.{ext} are not in gauges_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

def roots(name):
    # The roots are everything after the file name of the last command (qualified names such as
    # GaugesApi.api_gb_make included), up to its final period.
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    found = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    if len(found) != 1:
        sys.exit(f"ERROR: {name} must hold exactly one Extraction command")
    body = text[text.index(found[0]) + len(found[0]):].strip()
    if not body.endswith("."):
        sys.exit(f"ERROR: the Extraction command of {name} must end the file")
    names = body[:-1].split()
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
    "diff_api_operations": sum(1 for r in diff_roots if r.startswith("GaugesApi.api_")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of gauges_core_rocq found verbatim in gauges_diff_rocq; "
      f"{len(core_roots)} roots in Extract.v, all among the {len(diff_roots)} of ExtractDiff.v.")
PARITY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + both extractions + GAUGES_CORE / GAUGES_DIFF interfaces & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/gauges_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/gauges_core_rocq.mli"
cp -f "$EXTRACTED_DIFF_ML" "$TMP_COMPILE/gauges_diff_rocq.ml"
cp -f "${EXTRACTED_DIFF_ML%.ml}.mli" "$TMP_COMPILE/gauges_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/gauges_diff_rocq.mli" GaugesApi.v \
  "$TMP_COMPILE/gauges_core_rocq.mli" "$PARITY_JSON" <<'PY'
import json, pathlib, re, sys

# What Frama-C links: the 35 values of Gauges_core_rocq that a Frama-C file names
# (dropin-integration/eva_plugins/verified_gauges/verified_gauges.ml), with the types of the
# extracted interface. base_null0 is GaugesTypes.base_null (CvalTypes.base_null is extracted too).
GAUGES_CORE_SIG = """module type GAUGES_CORE = sig
  open Gauges_core_rocq
  val base_null0 : base_id0
  val api_gb_equal : gbounds -> gbounds -> bool
  val api_gv_base : gval -> base_id0
  val api_gv_itv : gval -> itv
  val api_state_values : gstate -> (base_id0 * gval) list
  val api_state_loops : gstate -> (loop_id * iter_info) list
  val api_config_make : bool -> bool -> Zarith_shim.z -> gconfig
  val api_typ_int : Zarith_shim.z -> bool -> gtyp
  val api_typ_ptr : gtyp
  val api_typ_other : gtyp
  val api_dest_var : base_id0 -> gdest
  val api_dest_bases : base_id0 list -> gdest
  val api_dest_top : gdest
  val api_gauges_ext_top : gstate_ext
  val api_gauges_ext_empty : gstate_ext
  val api_gauges_narrow_checked : gstate_ext -> gstate_ext -> gstate_ext
  val api_gauges_enter_loop_checked : loop_id -> gstate_ext -> gstate_ext * bool
  val api_gauges_top_preserve_loops : gstate_ext -> gstate_ext
  val api_gauges_gv_make_checked : bool -> base_id0 -> itv -> gval option
  val api_mk_gauges_hc_hooks :
    (gval ptree -> gval ptree) -> (gval ptree -> gval ptree -> bool) -> (gval -> gval -> bool) ->
    (gbounds ptree -> gbounds ptree) -> (gbounds ptree -> gbounds ptree -> bool) ->
    (gbounds -> gbounds -> bool) -> gauges_hc_hooks
  val api_gv_eqb : gval -> gval -> bool
  val api_mc_cardinal : gbounds amap -> int
  val api_ps_empty : pset
  val api_ps_of_list_hc : (pset -> pset) -> base_id0 list -> pset
  val api_gauges_is_included_checked_hc : gauges_hc_hooks -> gstate_ext -> gstate_ext -> bool
  val api_gauges_inc_checked_hc : gauges_hc_hooks -> gstate_ext -> gstate_ext
  val api_gauges_leave_loop_checked_hc : gauges_hc_hooks -> loop_id -> gstate_ext -> gstate_ext
  val api_gauges_kill_bases_checked_hc : gauges_hc_hooks -> base_id0 list -> gstate_ext -> gstate_ext
  val api_gauges_kill_pset_checked_hc : gauges_hc_hooks -> pset -> gstate_ext -> gstate_ext
  val api_gauges_start_call_checked_hc : gauges_hc_hooks -> (base_id0 * gval option) list -> gstate_ext
  val api_gauges_join_checked_hc_fast :
    gauges_hc_hooks -> (gstate_ext -> gstate_ext -> bool) -> gstate_ext -> gstate_ext -> gstate_ext
  val api_gauges_widen_checked_hc_fast :
    gauges_hc_hooks -> (gstate_ext -> gstate_ext -> bool) -> loop_id -> gstate_ext -> gstate_ext ->
    gstate_ext
  val api_gauges_assume_list : gstate_ext -> (base_id0 * gval) list -> gstate_ext option
  val api_gauges_assign_cexp_after_assume_hc :
    gauges_hc_hooks -> gconfig -> gstate_ext -> (base_id0 * gval) list -> gdest -> gauge_cexp ->
    gstate_ext option
  val api_gauges_eval_opt_var : gstate_ext -> base_id0 option -> gval option
end

(* What Frama-C links: the 35 values of Extract.v. *)
module Core_check : GAUGES_CORE = Gauges_core_rocq
"""

# What the differential harness links (Gauges_diff_rocq, ExtractDiff.v): every api_* definition
# of GaugesApi.v.
GAUGES_DIFF = """
api_gb_make api_gb_lo api_gb_hi api_gb_zero api_gb_singleton api_gb_inject_range
api_gb_enlarge api_gb_equal api_gb_is_included api_gb_delta api_gb_join api_gb_add
api_gb_narrow api_gb_succ api_gb_neg api_gb_mul_ct api_gb_mul api_gb_widen
api_gb_to_itv api_gb_from_itv api_gb_classify_sign
api_div_towards_minus_infty api_div_towards_plus_infty api_gb_backward_nb
api_gv_make api_gv_base api_gv_itv api_gv_of_int api_gv_of_itv api_gv_add api_gv_neg
api_gv_scale api_gv_shift api_gv_project_int
api_gauge_make api_gauge_ct_part api_gauge_coeffs api_gauge_ct api_gauge_neg
api_gauge_mul_ct api_gauge_mul api_gauge_add api_gauge_sub
api_iter_precise api_iter_multiple api_state_make api_state_values api_state_loops
api_empty api_top api_find_value api_coeffs_of api_extract_gauge api_eval_gauge
api_store_gauge api_kill_base
api_config_make api_config_default api_typ_int api_typ_ptr api_typ_other
api_exp_leaf api_exp_var api_exp_cast api_exp_neg api_exp_bin
api_fits_in_type api_fits_in_type_upstream api_gauge_from_state_upstream
api_translate_exp api_translate_exp_upstream
api_dest_var api_dest_bases api_dest_top api_assign api_assign_upstream
api_kill_list api_eval_var api_backward_loop api_assume api_bind_arg api_start_call
api_enter_loop api_inc api_leave_loop api_join api_join_upstream api_is_included
api_widen api_widen_upstream api_narrow api_kill_bases
api_gauges_ext_top api_gauges_ext_empty api_gauges_canon_state
api_gauges_is_included_checked api_gauges_join_checked api_gauges_widen_checked api_gauges_narrow_checked
api_gauges_enter_loop_checked api_gauges_leave_loop_checked api_gauges_inc_checked
api_gauges_kill_bases_checked api_gauges_top_preserve_loops api_gauges_eval_var_checked
api_gauges_assume_checked api_gauges_start_call_checked api_gauges_gv_make_checked
api_gauges_translate_cexp api_gauges_assign_cexp
api_mk_gauges_hc_hooks api_gv_eqb api_mc_cardinal api_mc_to_list
api_ps_empty api_ps_of_list_hc
api_gauges_is_included_checked_hc api_gauges_join_checked_hc api_gauges_widen_checked_hc
api_gauges_inc_checked_hc api_gauges_leave_loop_checked_hc
api_gauges_kill_bases_checked_hc api_gauges_kill_pset_checked_hc
api_gauges_start_call_checked_hc api_gauges_assign_cexp_hc
api_gauges_join_checked_hc_fast api_gauges_widen_checked_hc_fast api_gauges_assume_list
api_gauges_assign_cexp_after_assume_hc api_gauges_eval_opt_var
""".split()

SMOKE = r"""
(* Gauges_diff_rocq defines its own modules Z, Pos, ...: alias Zarith before
   opening it. *)
module BigZ = Z

open Gauges_diff_rocq

let z = BigZ.of_int
let some n = Some (z n)
let gb lo hi = api_gb_make lo hi
let range lo hi = inject_range (some lo) (some hi)
let ivar n = api_gv_of_int (z n)
let i32 = api_typ_int (z 32) true

let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let get name = function
  | Some x -> x
  | None -> print_endline ("SMOKE FAILURE: unexpected None: " ^ name); exit 1

let is_range (v : gval option) base lo hi =
  match v with
  | Some v -> v.gv_base = z base && v.gv_itv.min = lo && v.gv_itv.max = hi
  | None -> false

let () =
  let x = z 1 in
  let loop = z 7 in
  let cfg = api_config_default in

  (* 1. x = 0; while (...) x += 3;  inferred slope 3, join, widening,
        post-fixpoint, backward reduction by the guard x <= 30, loop exit. *)
  let incr3 =
    api_exp_bin i32 None GPlusA (api_exp_var i32 None x) (api_exp_leaf i32 (Some (ivar 3)))
  in
  let step s = api_assign cfg s (api_dest_var x) incr3 in
  let s0 = api_start_call [ (x, Some (ivar 0)) ] in
  check "s0 value" (is_range (api_eval_var s0 x) 0 (some 0) (some 0));
  let e0 = api_enter_loop loop s0 in
  check "enter_loop" (api_state_loops e0 = [ (loop, PreciseIteration (z 0)) ]);
  let b1 = get "inc 1" (api_inc (step e0)) in
  check "first iteration" (api_state_loops b1 = [ (loop, PreciseIteration (z 1)) ]);
  let j1 = get "join" (api_join e0 b1) in
  check "join slope"
    (match api_state_loops j1 with
     | [ (l, MultipleIterations (nb, cs)) ] ->
       l = loop && nb = gb (some 0) (some 1)
       && api_mc_cardinal cs = 1
       && api_mc_to_list cs = [ (x, gb (some 3) (some 3)) ]
     | _ -> false);
  check "join value" (is_range (api_eval_var j1 x) 0 (some 0) (some 3));
  check "join includes operands" (api_is_included j1 j1);
  let b2 = get "inc 2" (api_inc (step j1)) in
  let w = get "widen" (api_widen loop j1 b2) in
  check "widen includes b2" (api_is_included b2 w);
  check "widen is strict" (not (api_is_included w j1));
  check "widen value" (is_range (api_eval_var w x) 0 (some 0) None);
  let b3 = get "inc 3" (api_inc (step w)) in
  check "post-fixpoint" (api_is_included b3 w);
  let guard = api_gv_of_itv (api_gb_to_itv (gb None (some 30))) in
  let wg = get "assume" (api_assume w x guard) in
  check "assume value" (is_range (api_eval_var wg x) 0 (some 0) (some 30));
  check "assume counter"
    (match api_state_loops wg with
     | [ (_, MultipleIterations (nb, _)) ] -> nb = gb (some 0) (some 10)
     | _ -> false);
  let out = get "leave" (api_leave_loop loop wg) in
  check "leave_loop" (api_state_loops out = [] && is_range (api_eval_var out x) 0 (some 0) (some 30));

  (* 2. NegativeWitnesses, join_iterations_swap: the upstream join gives the
        constant part [-100..6], which excludes 10; the verified join does
        not. *)
  let cex1 =
    api_state_make [ (x, api_gv_make (z 0) (range 0 4)) ]
      [ (z 10, PreciseIteration (z 1)); (z 20, PreciseIteration (z 1)) ]
  in
  let cex2 =
    api_state_make [ (x, api_gv_make (z 0) (range 0 10)) ]
      [ (z 10, api_iter_multiple (gb (some 1) (some 1)) [ (x, gb (some 100) (some 100)) ]);
        (z 20, PreciseIteration (z 0)) ]
  in
  let up = get "join_upstream" (api_join_upstream cex1 cex2) in
  check "join_upstream constant part" (is_range (api_find_value up x) 0 (some (-100)) (some 6));
  check "widen_upstream" (api_widen_upstream (z 10) cex1 cex2 = Some up);
  let fx = get "join cex" (api_join cex1 cex2) in
  check "join keeps 10"
    (match api_find_value fx x with
     | Some { gv_base = b; gv_itv = { min = Some lo; max = Some hi; _ } } ->
       b = z 0 && BigZ.leq lo (z 10) && BigZ.leq (z 10) hi
     | _ -> false);

  (* 3. messy_join: different loop stacks; no join, no widening, inclusion
        false, never an exception; inc and leave_loop outside a loop. *)
  let messy = api_state_make [ (x, ivar 5) ] [ (loop, PreciseIteration (z 2)) ] in
  check "messy join" (api_join messy api_empty = None && api_join api_empty messy = None);
  check "messy widen" (api_widen loop messy api_empty = None);
  check "messy is_included" (not (api_is_included messy api_empty));
  check "top keeps the stack" (api_state_loops (api_top messy) = api_state_loops messy);
  check "inc outside a loop" (api_inc api_empty = None);
  check "leave outside a loop" (api_leave_loop loop api_empty = None);

  (* 4. pointer_narrow_cast: (signed char) p with p the address of base 2. *)
  let pst = api_state_make [ (x, api_gv_make (z 2) (inject_singleton (z 0))) ] [] in
  let cast = api_exp_cast (api_typ_int (z 8) true) None (api_exp_var api_typ_ptr None x) in
  check "narrow cast refused" (api_translate_exp cfg pst cast = None);
  check "narrow cast upstream keeps the pointer"
    (match api_translate_exp_upstream cfg pst cast with
     | Some g -> (api_gauge_ct_part g).gv_base = z 2
     | None -> false);
  check "narrow cast assign forgets"
    (api_find_value (api_assign cfg pst (api_dest_var (z 3)) cast) (z 3) = None);
  check "narrow cast assign_upstream stores the pointer"
    (match api_find_value (api_assign_upstream cfg pst (api_dest_var (z 3)) cast) (z 3) with
     | Some v -> v.gv_base = z 2
     | None -> false);

  (* 5. absolute_pointer_wrap: p - 1 with p null and the unsigned overflow
        alarm on. *)
  let wcfg = api_config_make true true (z 64) in
  let nst = api_state_make [ (x, ivar 0) ] [] in
  let pm1 =
    api_exp_bin api_typ_ptr None (GMinusPI (z 1)) (api_exp_var api_typ_ptr None x)
      (api_exp_leaf i32 (Some (ivar 1)))
  in
  check "pointer wrap refused" (api_translate_exp wcfg nst pm1 = None);
  check "pointer wrap upstream says -1"
    (match api_translate_exp_upstream wcfg nst pm1 with
     | Some g -> is_range (Some (api_gauge_ct_part g)) 0 (some (-1)) (some (-1))
     | None -> false);
  check "pointer wrap upstream, default options" (api_translate_exp_upstream cfg nst pm1 = None);

  (* 6. gauge_from_state_truncation: the outer coefficient is lost. *)
  let tst =
    api_state_make [ (x, ivar 0) ]
      [ (z 10, api_iter_multiple (gb (some 0) (some 5)) []);
        (z 20, api_iter_multiple (gb (some 0) (some 5)) [ (x, gb (some 1) (some 1)) ]) ]
  in
  check "truncated gauge"
    (match api_gauge_from_state_upstream tst x with
     | Some g -> api_gauge_coeffs g = []
     | None -> false);
  check "total gauge"
    (match api_extract_gauge tst x with
     | Some g -> api_gauge_coeffs g = [ api_gb_zero; gb (some 1) (some 1) ]
     | None -> false);
  check "total evaluation" (is_range (api_eval_var tst x) 0 (some 0) (some 5));

  (* 7. backward_loop_distinct_ids: with distinct identifiers the reduction
        lands on the outer loop. *)
  let dst =
    api_state_make [ (x, ivar 0) ]
      [ (z 7, api_iter_multiple (gb (some 0) (some 5)) [ (x, api_gb_zero) ]);
        (z 8, api_iter_multiple (gb (some 0) (some 9)) [ (x, gb (some 1) (some 1)) ]) ]
  in
  check "backward_loop"
    (match api_backward_loop dst x (ivar 8) with
     | GBReduced s ->
       (match api_state_loops s with
        | [ (_, MultipleIterations (nb1, _)); (_, MultipleIterations (nb2, _)) ] ->
          nb1 = gb (some 0) (some 5) && nb2 = gb (some 8) (some 8)
        | _ -> false)
     | _ -> false);

  (* 8. bounds_delta_not_pointwise, store_gauge_precise_coeff,
        mul_ct_zero_imprecise. *)
  check "delta" (api_gb_delta (gb (some 0) (some 1)) (gb (some 0) (some 10)) = gb (some 0) (some 9));
  check "store_gauge on a precise loop"
    (api_store_gauge x
       (api_gauge_make (ivar 0) [ gb (some 1) (some 1) ])
       (api_state_make [] [ (loop, PreciseIteration (z 0)) ])
     = None);
  check "mul_ct 0" (api_gb_mul_ct (z 0) (gb (some 5) None) = gb None (some 0));
  check "mul" (api_gb_mul (gb (some 0) (some 1)) (gb (some 3) None) = gb None None);

  (* 9. Checked loop-stack re-entry guard, weak base rejection & gauge_cexp lowering *)
  let gs1, warn1 = api_gauges_enter_loop_checked loop api_gauges_ext_empty in
  check "enter_loop_checked fresh" (not warn1 && gs1 <> GSTop);
  let gs2, warn2 = api_gauges_enter_loop_checked loop gs1 in
  check "enter_loop_checked non-natural re-entry -> GSTop" (warn2 && gs2 = GSTop);
  check "leave_loop_checked outside -> GSTop"
    (api_gauges_leave_loop_checked loop api_gauges_ext_empty = GSTop);
  check "gv_make_checked rejects weak base"
    (api_gauges_gv_make_checked true (z 2) (inject_singleton (z 0)) = None);
  let ce_narrow = GCCast (api_typ_int (z 8) true, None, GCVar (api_typ_ptr, None, x)) in
  check "gauge_cexp #18 narrow cast refused" (api_gauges_translate_cexp cfg pst ce_narrow = None);

  (* 10. HptmapVerified parametric *_hc hooks and pset kill *)
  let hooks =
    api_mk_gauges_hc_hooks
      (fun t -> t) (fun _ _ -> false) (fun _ _ -> false)
      (fun t -> t) (fun _ _ -> false) (fun _ _ -> false)
  in
  let gs_s0 = api_gauges_start_call_checked_hc hooks [ (x, Some (ivar 0)) ] in
  let gs_e0, w_e0 = api_gauges_enter_loop_checked loop gs_s0 in
  check "hc enter_loop" (not w_e0);
  let ce_incr3 =
    GCBin (i32, None, GCPlusA, GCVar (i32, None, x), GCLeaf (i32, Some (ivar 3)))
  in
  let gs_b1 = api_gauges_inc_checked_hc hooks (api_gauges_assign_cexp_hc hooks cfg gs_e0 (api_dest_var x) ce_incr3) in
  let gs_j1 = api_gauges_join_checked_hc hooks gs_e0 gs_b1 in
  check "hc join matches checked" (gs_j1 = api_gauges_join_checked gs_e0 gs_b1);
  check "hc is_included refl" (api_gauges_is_included_checked_hc hooks gs_j1 gs_j1);
  let gs_b2 = api_gauges_inc_checked_hc hooks (api_gauges_assign_cexp_hc hooks cfg gs_j1 (api_dest_var x) ce_incr3) in
  let gs_w = api_gauges_widen_checked_hc hooks loop gs_j1 gs_b2 in
  check "hc is_included widen" (api_gauges_is_included_checked_hc hooks gs_b2 gs_w && not (api_gauges_is_included_checked_hc hooks gs_w gs_j1));
  check "hc widen matches checked"
    (gs_w = api_gauges_widen_checked loop gs_j1
      (api_gauges_inc_checked (api_gauges_assign_cexp cfg gs_j1 (api_dest_var x) ce_incr3)));
  let ps_x = api_ps_of_list_hc (fun t -> t) [ x ] in
  check "hc kill_pset matches kill_bases"
    (api_gauges_kill_pset_checked_hc hooks ps_x gs_j1
     = api_gauges_kill_bases_checked_hc hooks [ x ] gs_j1);
  check "hc kill_pset empty is noop"
    (api_gauges_kill_pset_checked_hc hooks api_ps_empty gs_j1 = gs_j1);
  check "hc leave_loop matches checked"
    (api_gauges_leave_loop_checked_hc hooks loop gs_j1
     = api_gauges_leave_loop_checked loop gs_j1);
  check "gv_eqb reflexive" (api_gv_eqb (ivar 3) (ivar 3) && not (api_gv_eqb (ivar 3) (ivar 4)));

  ignore Core_check.api_gauges_ext_empty;
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("FRAMA_C_FACING_OPS=" ^ string_of_int __CORE_VALS__);
  print_endline "OCaml GAUGES_CORE and GAUGES_DIFF interfaces + smoke checks passed."
"""

sig_names = GAUGES_DIFF
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in GAUGES_DIFF")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: GAUGES_DIFF drifted from the extracted interface of gauges_diff_rocq: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of GaugesApi.v differ from GAUGES_DIFF: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )

# GAUGES_CORE names exactly the roots of Extract.v (GaugesTypes.base_null is extracted as
# base_null0), and the core interface declares each of them.
core_names = re.findall(r"^  val\s+([a-z_][A-Za-z0-9_']*)\s*:", GAUGES_CORE_SIG, re.M)
core_roots = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))["core_roots"]
expected = ["base_null0" if r == "GaugesTypes.base_null" else r.split(".")[-1] for r in core_roots]
if sorted(core_names) != sorted(expected) or len(set(core_names)) != len(core_names):
    sys.exit(
        "ERROR: GAUGES_CORE and the roots of Extract.v differ: "
        f"{sorted(set(core_names) ^ set(expected))}"
    )
if any(not (r == "GaugesTypes.base_null" or r.startswith("GaugesApi.api_")) for r in core_roots):
    sys.exit(f"ERROR: Extract.v names a root outside GaugesApi.api_* and GaugesTypes.base_null: {core_roots}")
if not set(n for n in expected if n.startswith("api_")) <= set(sig_names):
    sys.exit("ERROR: a root of Extract.v is not an operation of GAUGES_DIFF")
core_mli = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
core_mli_names = set(re.findall(r"^val\s+([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
absent = sorted(set(core_names) - core_mli_names)
if absent:
    sys.exit(f"ERROR: the extracted gauges_core_rocq.mli does not declare {absent}")

# The exported operation count is the number of api_* values of the extracted
# interface of the diff module (= GaugesApi.v = GAUGES_DIFF, checked above).
code = GAUGES_CORE_SIG + SMOKE.replace("__API_VALS__", str(len(mli_names))).replace(
    "__CORE_VALS__", str(len(core_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  GAUGES_DIFF declares {len(sig_names)} api_* values (= GaugesApi.v = gauges_diff_rocq.mli); "
      f"GAUGES_CORE declares the {len(core_names)} roots of Extract.v.")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml gauges_core_rocq.mli gauges_core_rocq.ml gauges_diff_rocq.mli gauges_diff_rocq.ml \
    sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

CURRENT_GATE=6
echo "[6/6] Checking the negative-witness catalogue against diff_report.json and writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" "$SIG_OUT" "$DIFF_REPORT" \
  "$BUILD_LOG" "$PARITY_JSON" "${ROCQ_FILES[@]}" <<'PY'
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
parity = json.loads(pathlib.Path(sys.argv[8]).read_text(encoding="utf-8"))
rocq_files = sys.argv[9:]

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m or "smoke checks passed" not in sig_out:
    sys.exit("ERROR: sig_check did not report the exported operations and a passed smoke test")
# The api_* values of gauges_diff_rocq.mli are the GaugesApi roots of ExtractDiff.v. The exported
# operations are all the roots of ExtractDiff.v (those and GaugesTypes.base_null), which name every
# root of Extract.v (gate 4): tools/ledger counts the distinct roots of every Extraction command.
api_vals = int(m.group(1))
if api_vals != parity["diff_api_operations"]:
    sys.exit(f"ERROR: {api_vals} api_* values in gauges_diff_rocq.mli, "
             f"{parity['diff_api_operations']} GaugesApi roots in ExtractDiff.v")
exported_ops = parity["diff_operations"]
fm = re.search(r"^FRAMA_C_FACING_OPS=(\d+)$", sig_out, re.M)
if not fm or int(fm.group(1)) != parity["core_operations"]:
    sys.exit("ERROR: sig_check did not check the roots of Extract.v against GAUGES_CORE")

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
    "extracted/gauges_core_rocq.ml",
    "extracted/gauges_core_rocq.mli",
    "extracted/gauges_diff_rocq.ml",
    "extracted/gauges_diff_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())
if total_theorems != assump["assumptions_checked"]:
    sys.exit("ERROR: theorem count differs from the number of audited theorems")

# ---- The catalogue of NegativeWitnesses.v ---------------------------------
# One line "WITNESS stem=<stem> class=<class> lines=<lines> diff=<id|none>"
# per entry, inside the header comment.  The identifier of an entry is
# <class>_<stem>; its theorems are named after the stem only, so that a
# reclassification is the edit of one line.
CLASSES = {
    "bug": "defect confirmed on live Frama-C by the differential probe",
    "design": "design assumption or latent defect, proved on the model only, not shown reachable",
    "precond": "documented precondition (assert of the source), total answer of the model",
    "cand": "rejected candidate",
}
nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
entries = re.findall(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([0-9,-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
    nw_raw, re.M)
if len(entries) != len(re.findall(r"^\s*WITNESS\b", nw_raw, re.M)):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")
stems = [e[0] for e in entries]
if not stems or len(set(stems)) != len(stems):
    sys.exit(f"ERROR: missing or duplicate WITNESS stems in NegativeWitnesses.v: {stems}")
for stem, cls, _lines, _diff in entries:
    if cls not in CLASSES:
        sys.exit(f"ERROR: WITNESS {stem}: unknown class {cls} (expected one of {sorted(CLASSES)})")

nw_text = stripped["NegativeWitnesses.v"]
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", nw_text, re.M)
closed = set(assump["classes"]["closed"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems not Closed under the global context: {not_closed}")

def owner(name):
    """(stem, kind) of a theorem; the longest matching stem wins."""
    best = None
    for stem in stems:
        for kind, prefix, suffix in (("refutations", "refute_", ""),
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
        sys.exit(f"ERROR: NegativeWitnesses theorem {t} belongs to no WITNESS entry "
                 "(expected refute_<stem>[_x], fixed_<stem>[_x]_satisfies_spec or companion_<stem>_x)")
    details[o[0]][o[1]].append(t)

def statement(name):
    st = re.search(r"^\s*Theorem\s+" + re.escape(name) + r"\s*:(.*?)^\s*Proof\.",
                   nw_text, re.M | re.S)
    return st.group(1).strip() if st else None

for stem, cls, _lines, _diff in entries:
    d = details[stem]
    if cls == "cand":
        if not (d["refutations"] or d["fixed_theorems"] or d["companions"]):
            sys.exit(f"ERROR: {cls}_{stem} has no theorem")
    elif not d["refutations"] or not d["fixed_theorems"]:
        sys.exit(f"ERROR: {cls}_{stem} needs at least one refute_* and one fixed_*_satisfies_spec Theorem")
    # A refutation states the negation of a specification; the theorem on
    # the verified operation does not (comment-stripped statements).
    for t in d["refutations"]:
        st = statement(t)
        if st is None or not st.startswith("~"):
            sys.exit(f"ERROR: {t} is not stated as the negation of a specification")
    for t in d["fixed_theorems"]:
        st = statement(t)
        if st is None or st.startswith("~"):
            sys.exit(f"ERROR: {t} is stated as a negation")

# ---- diff_report.json (optional, read defensively) -------------------------
def as_list(x):
    return x if isinstance(x, list) else []

def ids_of(items):
    return {e.get("bug_id"): e for e in as_list(items) if isinstance(e, dict) and e.get("bug_id")}

diff_summary = {"present": False, "path": str(diff_path)}
known = {}
rejected = {}
preconds = {}
notes = []
if diff_path.is_file():
    try:
        diff = json.loads(diff_path.read_text(encoding="utf-8"))
    except ValueError as exc:
        sys.exit(f"ERROR: {diff_path} is not valid JSON: {exc}")
    if not isinstance(diff, dict):
        sys.exit(f"ERROR: {diff_path} is not a JSON object")
    known = ids_of(diff.get("known_bugs"))
    rejected = ids_of(diff.get("rejected_candidates"))
    preconds = ids_of(diff.get("documented_preconditions"))
    core = diff.get("part_e_gauges_core")
    core = core if isinstance(core, dict) else {}
    framac = diff.get("framac")
    framac = framac if isinstance(framac, dict) else {}
    core_samples = as_list(diff.get("gauges_core_failure_samples"))

    def count(d, key):
        v = d.get(key)
        return v if isinstance(v, int) and not isinstance(v, bool) else 0

    # The only failures of the report that fail this gate: a soundness or
    # crash failure of Gauges_core itself.
    core_failures = []
    for key in ("soundness_failures", "crashes", "failures", "value_failures",
                "reachability_failures"):
        if count(core, key) > 0:
            core_failures.append(f"part_e_gauges_core.{key} = {core.get(key)}")
    if core_samples:
        core_failures.append(f"gauges_core_failure_samples has {len(core_samples)} entries")
    for bid, e in known.items():
        if e.get("gauges_core_sound") is False:
            core_failures.append(f"known_bugs {bid}: gauges_core_sound is false")
    if core_failures:
        print("ERROR: diff_report.json reports a soundness or crash failure of Gauges_core:")
        for f in core_failures:
            print("  " + f)
        sys.exit(1)
    diff_summary = {
        "present": True,
        "path": str(diff_path),
        "schema_version": diff.get("schema_version"),
        "status": diff.get("status"),
        "passed": diff.get("passed"),
        "frama_c_version": diff.get("frama_c_version"),
        "known_bug_ids": sorted(known),
        "known_bugs_reproduced_live": sorted(b for b, e in known.items()
                                             if e.get("reproduced_live") is True),
        "rejected_candidate_ids": sorted(rejected),
        "documented_precondition_ids": sorted(preconds),
        "gauges_core": {
            "available": core.get("available"),
            "status": core.get("status"),
            "checks": core.get("checks"),
            "soundness_failures": core.get("soundness_failures"),
            "crashes": core.get("crashes"),
            "failure_samples": len(core_samples),
        },
        "framac": {k: framac.get(k) for k in sorted(framac)},
        "top_level_keys": sorted(diff),
    }
    if diff.get("status") != "passed" or diff.get("passed") is not True:
        notes.append("diff_report.json is not a passed report "
                     f"(status {diff.get('status')!r}, passed {diff.get('passed')!r})")
    if core.get("available") is not True:
        notes.append("diff_report.json has no Gauges_core differential section yet "
                     f"(part_e_gauges_core.available = {core.get('available')!r})")
else:
    notes.append(f"differential report not found: {diff_path} (live classification not cross-checked)")

witnesses = []
unbacked = []
contradictions = []
for stem, cls, lines, diff_id in entries:
    d = details[stem]
    if not diff_path.is_file():
        live = "not_checked_no_diff_report"
    elif diff_id == "none":
        live = "no_diff_report_entry"
    elif diff_id in known:
        rl = known[diff_id].get("reproduced_live")
        live = ("confirmed_live" if rl is True
                else "known_bug_not_reproduced_live" if rl is False
                else "known_bug_live_reproduction_not_stated")
    elif diff_id in rejected:
        live = "rejected_candidate_not_reached_live"
    elif diff_id in preconds:
        live = "documented_precondition"
    else:
        live = "diff_id_not_found"
    if diff_path.is_file():
        # A defect is labelled "bug" on the authority of the live probe.  The
        # gate fails on a positive contradiction only (the schema of the
        # report may move: a missing key or identifier is a NOTE).
        if cls == "bug":
            if diff_id in rejected or diff_id in preconds:
                contradictions.append(
                    f"bug_{stem}: diff_report.json lists {diff_id} as rejected or as a precondition")
            elif diff_id in known and known[diff_id].get("reproduced_live") is False:
                contradictions.append(
                    f"bug_{stem}: diff_report.json says {diff_id} is not reproduced live")
            elif live != "confirmed_live":
                unbacked.append(f"bug_{stem} (diff={diff_id}: {live})")
        elif diff_id in known and known[diff_id].get("reproduced_live") is True:
            contradictions.append(
                f"{cls}_{stem}: diff_report.json lists {diff_id} in known_bugs, reproduced live")
        if live == "diff_id_not_found":
            notes.append(f"{cls}_{stem}: diff id {diff_id} not found in diff_report.json")
    elif cls == "bug":
        unbacked.append(f"bug_{stem} (diff={diff_id}: diff_report.json absent)")
    witnesses.append({
        "id": f"{cls}_{stem}",
        "stem": stem,
        "classification": cls,
        "upstream_file": "src/plugins/eva/domains/gauges/gauges_domain.ml",
        "upstream_lines": lines,
        "diff_report_id": None if diff_id == "none" else diff_id,
        "live_status": live,
        "category": (known.get(diff_id) or rejected.get(diff_id) or preconds.get(diff_id)
                     or {}).get("category"),
        "refutations": d["refutations"],
        "fixed_theorems": d["fixed_theorems"],
        "companions": d["companions"],
    })
for u in unbacked:
    notes.append(f"classified as a live defect, not confirmed by diff_report.json: {u}")
if contradictions:
    sys.exit(f"ERROR: classification contradicts diff_report.json: {contradictions}")
used = {e[3] for e in entries}
for bid in sorted(set(known) - used):
    notes.append(f"known bug of diff_report.json without WITNESS entry: {bid}")
for n_ in notes:
    print("  NOTE: " + n_)

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

# ---- CompCert bridge facts -------------------------------------------------
def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
eval_expr_theorems = []
for name, st in statements("GaugesCompCertBridge.v"):
    if re.search(r"\bexec_stmt\b", st):
        exec_stmt_theorems.append("GaugesCompCertBridge." + name)
    if re.search(r"\beval_expr\b|\beval_lvalue\b", st):
        eval_expr_theorems.append("GaugesCompCertBridge." + name)
bridge_counts = assump["class_counts_by_file"].get(
    "GaugesCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
gauges_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./gauges/') and log_lines[i + 1].startswith("Warning:")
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
    "gauges_build_warning_count": gauges_warnings,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_axioms_core": assump["zero_axioms_core"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "zero_float_primitives": True,
    "zarith_shim_identical_to_fval": True,
    "zarith_shim_sha256": holes["zarith_shim_sha256"],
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
    "negative_witness_classes": CLASSES,
    "negative_witness_count": len(witnesses),
    "negative_witness_ids_by_class": by_class,
    "negative_witnesses": witnesses,
    "diff_report": diff_summary,
    "notes": notes,
    "compcert_bridge": {
        "mode": "upstream_coq_compcert_3_18_clight_bigstep",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.Integers, compcert.common.Values, "
                              "compcert.cfrontend.Clight, ClightBigstep, Cop, Ctypes)",
        "bridge_theorem_count": theorems_by_file["GaugesCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["GaugesCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("GaugesCompCertBridge.")],
        "theorems_naming_exec_stmt_in_statement": exec_stmt_theorems,
        "theorems_naming_eval_expr_in_statement_count": len(eval_expr_theorems),
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "sibling_theories": siblings,
        "external_libraries": externals,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "smoke_test_ok": True,
    "extraction_directives_identical": True,
    "extraction_directive_count": parity["directives"],
    "core_blocks_in_diff_module": parity["core_blocks_in_diff_module"],
    "frama_c_facing_operations": parity["core_operations"],
    "diff_harness_operations": parity["diff_operations"],
    "extracted_files": [
        "extracted/gauges_core_rocq.ml",
        "extracted/gauges_core_rocq.mli",
        "extracted/gauges_diff_rocq.ml",
        "extracted/gauges_diff_rocq.mli",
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
echo "VERIFY PASSED: 6/6 gates."
