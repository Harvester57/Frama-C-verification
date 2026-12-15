#!/usr/bin/env bash
# Offline verification of equality-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva "equality" abstract domain (equivalence classes, canonical
# partitions, memory-zone invalidation, assignments, IEEE-754 signed-zero
# and volatile guards, scope/call transfers) proved against upstream
# CompCert 3.18 Clight, composed on HptmapVerified, IvalVerified, FvalVerified,
# OffsetmapVerified, CvalueVerified and ModelVerified.  Six gates; any
# failure exits non-zero and leaves a rocq_report.json with "status": "failed".
# The source tree is only written in rocq_report.json (gate 6); extracted/ is
# compared, never rewritten.  Extract.v extracts what Frama-C links
# (equality_core_rocq: the values a Frama-C file names); ExtractDiff.v extracts
# what the differential harness links (equality_diff_rocq: those and the
# operations no Frama-C file names), under the same directives.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

HPTMAP_ROCQ_DIR="${HPTMAP_ROCQ_DIR:-../../hptmap-verified/rocq}"
IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"
DIFF_REPORT="${EQUALITY_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  EqTypes.v
  EqPartition.v
  EqDomain.v
  EqCexp.v
  EqApi.v
  EqCompCertBridge.v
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

for dep_dir in "$HPTMAP_ROCQ_DIR" "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR"; do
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

shim = pathlib.Path("zarith_shim.ml")
if not shim.is_file() or not fval_shim.is_file():
    hits.append(f"zarith_shim.ml or {fval_shim} is missing")
elif shim.read_bytes() != fval_shim.read_bytes():
    hits.append(f"zarith_shim.ml is not byte-identical to {fval_shim}")
for stray in ("float_shim.ml", "float_shim_stubs.c"):
    if pathlib.Path(stray).exists():
        hits.append(f"{stray}: float shim in a Zarith-only domain")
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
mkdir -p "$WORK_DIR/hptmap" "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" \
  "$WORK_DIR/model" "$WORK_DIR/equality"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/equality/"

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
UPSTREAM_COMPCERT_PARAMETERS = {
    "Events.external_functions_sem",
    "Events.inline_assembly_sem",
}
FILE_MAX_CLASS = {
    "EqTypes": "closed",
    "EqPartition": "closed",
    "EqDomain": "closed",
    "EqCexp": "closed",
    "EqApi": "closed",
    "NegativeWitnesses": "closed",
    "EqCompCertBridge": "reals_compcert",
}
RANK = {"closed": 0, "reals": 1, "reals_compcert": 2}
for fname in rocq_files:
    if fname not in ("Extract.v", "ExtractDiff.v") and fname[:-2] not in FILE_MAX_CLASS:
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

core_not_closed = [t for cls in ("reals", "reals_compcert") for t in classes[cls]
                   if not t.startswith("EqCompCertBridge.")]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every equality file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "every theorem outside EqCompCertBridge.v closed, 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extractions: zero Obj.magic / assert false / == / mutable refs, identical to extracted/, Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (equality_core_rocq); ExtractDiff.v extracts what the
# differential harness links (equality_diff_rocq): the same values and the operations no Frama-C
# file names.
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name equality_core_rocq.ml | head -n 1)"
EXTRACTED_DIFF_ML="$(find "$BUILD_DIR/default" -name equality_diff_rocq.ml | head -n 1)"
for fresh in "$EXTRACTED_ML" "$EXTRACTED_DIFF_ML"; do
  if [ -z "$fresh" ] || [ ! -f "${fresh%.ml}.mli" ]; then
    echo "ERROR: extraction did not produce equality_core_rocq.ml/.mli and equality_diff_rocq.ml/.mli"
    exit 1
  fi
done
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" \
  "$EXTRACTED_DIFF_ML" "${EXTRACTED_DIFF_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

EXPECTED = ("equality_core_rocq.ml", "equality_core_rocq.mli", "equality_diff_rocq.ml", "equality_diff_rocq.mli")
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
        if "Float_shim" in text:
            sys.exit(f"ERROR: Found a reference to Float_shim in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
extras = sorted(p.name for p in pathlib.Path("extracted").iterdir() if p.name not in EXPECTED)
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, 0 float primitives; fresh "
      "extractions byte-identical to extracted/equality_{core,diff}_rocq.{ml,mli} (LF).")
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
    core = split_blocks(pathlib.Path(f"extracted/equality_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(split_blocks(pathlib.Path(f"extracted/equality_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of equality_core_rocq.{ext} are not in equality_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

QUALIFIED = re.compile(r"^(?:[A-Z][A-Za-z0-9_']*\.)+[a-z_][A-Za-z0-9_']*$")

def roots(name):
    # The roots are everything after the file name of the last command, up to its final period.
    # Each is a qualified name (Module.value or Library.Module.value): EqApi.api_eqd_empty,
    # EqTypes.unop_tag, IntIntervals.insert_itv, MemoryZone.z_top.
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    found = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    if len(found) != 1:
        sys.exit(f"ERROR: {name} must hold exactly one Extraction command")
    body = text[text.index(found[0]) + len(found[0]):].strip()
    if not body.endswith("."):
        sys.exit(f"ERROR: the Extraction command of {name} must end the file")
    names = body[:-1].split()
    bad = [r for r in names if not QUALIFIED.match(r)]
    if bad:
        sys.exit(f"ERROR: roots of {name} that are not qualified value names: {bad}")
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
    "diff_api_operations": sum(1 for r in diff_roots if r.startswith("EqApi.api_")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of equality_core_rocq found verbatim in equality_diff_rocq; "
      f"{len(core_roots)} roots in Extract.v, all among the {len(diff_roots)} of ExtractDiff.v.")
PARITY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith shim + both extractions + EQUALITY_CORE / EQUALITY_DIFF interfaces & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/equality_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/equality_core_rocq.mli"
cp -f "$EXTRACTED_DIFF_ML" "$TMP_COMPILE/equality_diff_rocq.ml"
cp -f "${EXTRACTED_DIFF_ML%.ml}.mli" "$TMP_COMPILE/equality_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/equality_diff_rocq.mli" EqApi.v \
  "$TMP_COMPILE/equality_core_rocq.mli" "$PARITY_JSON" <<'PY'
import json, pathlib, re, sys

# What Frama-C links: the 36 values of Equality_core_rocq that a Frama-C file names
# (dropin-integration/eva_plugins/verified_equality/verified_equality.ml), with the types of the
# extracted interface: 29 EqApi operations, EqTypes.unop_tag / binop_tag,
# IntIntervals.insert_itv / itv_of_list and MemoryZone.z_bottom / z_top / z_join.
EQUALITY_CORE_SIG = """module type EQUALITY_CORE = sig
  open Equality_core_rocq
  val unop_tag : unop -> Zarith_shim.z
  val binop_tag : binop -> Zarith_shim.z
  val insert_itv :
    Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) list ->
    (Zarith_shim.z * Zarith_shim.z) list
  val itv_of_list : (Zarith_shim.z * Zarith_shim.z) list -> int_intervals
  val z_bottom : zone
  val z_top : zone
  val z_join : zone -> zone -> zone
  val api_sym_expr_cmp : sym_expr -> sym_expr -> int
  val api_sym_expr_eqb : sym_expr -> sym_expr -> bool
  val api_zone_eqb : zone -> zone -> bool
  val api_mk_eq_hc_hooks :
    (eq_set -> eq_set) -> (eq_set -> eq_set -> bool) -> (eq_bucket -> eq_bucket -> bool) ->
    (dep_map -> dep_map) -> (dep_map -> dep_map -> bool) -> (dep_bucket -> dep_bucket -> bool) ->
    (rev_map -> rev_map) -> (rev_map -> rev_map -> bool) -> (sym_expr list -> sym_expr list -> bool) ->
    (zone -> zone) -> (zone -> zone -> bool) -> eq_hc_hooks
  val api_eqs_is_empty : eq_set -> bool
  val api_eqs_find : sym_expr -> eq_set -> eq_class option
  val api_eqs_classes : eq_set -> eq_class list
  val api_eqd_empty : eq_domain_state
  val api_eqd_top : eq_domain_state
  val api_eqd_prune_empty_deps : eq_domain_state -> eq_domain_state
  val api_eqd_is_included_hc : eq_hc_hooks -> eq_domain_state -> eq_domain_state -> bool
  val api_eqd_assign_hc :
    eq_hc_hooks -> sym_expr -> sym_expr -> zone -> eq_domain_state -> eq_domain_state
  val api_eqd_find_equivalents : sym_expr -> eq_domain_state -> sym_expr list
  val api_eqd_start_call_hc :
    eq_hc_hooks -> call_init_mode -> ((sym_expr * sym_expr) * zone) list -> eq_domain_state ->
    eq_domain_state
  val api_eqd_finalize_call_hc :
    eq_hc_hooks -> call_init_mode -> eq_domain_state -> eq_domain_state -> eq_domain_state
  val api_eqd_start_recursive_call_hc :
    eq_hc_hooks -> call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
    eq_domain_state -> eq_domain_state
  val api_eqd_finalize_recursive_call_hc :
    eq_hc_hooks -> call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
    eq_domain_state -> eq_domain_state -> eq_domain_state
  val api_eqd_relate : eq_domain_state -> base_set0
  val api_eq_zone_of_vars : (base_id0 * zone) list -> zone
  val api_eq_encode_cexp : eq_cexp -> (sym_expr * (sym_expr * zone) list) option
  val api_eq_encode_clval : eq_clval -> (sym_expr * (sym_expr * zone) list) option
  val api_eq_register_deps_hc :
    eq_hc_hooks -> (sym_expr * zone) list -> eq_domain_state -> eq_domain_state
  val api_eqd_join_fast_hc :
    eq_hc_hooks -> (eq_domain_state -> eq_domain_state -> bool) -> eq_domain_state ->
    eq_domain_state -> eq_domain_state
  val api_eqd_widen_fast_hc :
    eq_hc_hooks -> (eq_domain_state -> eq_domain_state -> bool) -> eq_domain_state ->
    eq_domain_state -> eq_domain_state
  val api_eqd_narrow_fast_hc :
    eq_hc_hooks -> (eq_domain_state -> eq_domain_state -> bool) -> eq_domain_state ->
    eq_domain_state -> eq_domain_state
  val api_eqd_kill_prune_hc : eq_hc_hooks -> kill_type -> zone -> eq_domain_state -> eq_domain_state
  val api_eqd_enter_scope_fast_hc : eq_hc_hooks -> zone -> eq_domain_state -> eq_domain_state
  val api_eqd_leave_scope_fast_hc : eq_hc_hooks -> zone -> eq_domain_state -> eq_domain_state
  val api_eqd_assume_eq_hc_opt :
    eq_hc_hooks -> (((sym_expr * sym_expr) * bool) * (sym_expr * zone) list) option ->
    eq_domain_state -> eq_domain_state
end

(* What Frama-C links: the 36 values of Extract.v. *)
module Core_check : EQUALITY_CORE = Equality_core_rocq
"""

# What the differential harness links (Equality_diff_rocq, ExtractDiff.v): every api_* definition
# of EqApi.v.
EQUALITY_DIFF = """
api_ty_int api_ty_float api_ty_ptr
api_econst_int api_econst_float api_elvar api_elmem api_eaddrof api_eunop api_ebinop api_ecast
api_is_lval api_expr_ty api_expr_height api_expr_is_volatile
api_scalar_ty_cmp api_scalar_ty_eqb api_sym_expr_cmp api_sym_expr_eqb
api_sym_expr_hash api_zone_eqb
api_ieee_neg_zero api_ieee_is_nan api_ieee_is_zero api_cval_c99_eq
api_eq_hc_default api_mk_eq_hc_hooks
api_dep_empty api_dep_bindings api_dep_find
api_dep_add api_dep_add_hc api_dep_remove api_dep_remove_hc api_dep_join api_dep_join_hc
api_expr_deps
api_eq_pair api_eq_mem api_eq_add api_eq_remove api_eq_union api_eq_inter
api_eq_intersects api_eq_subset api_eq_equal api_eq_filter api_eq_choose api_eq_cardinal
api_eqs_empty api_eqs_is_empty api_eqs_find api_eqs_contains api_eqs_mem api_eqs_classes
api_eqs_unite api_eqs_unite_hc api_eqs_union api_eqs_union_hc api_eqs_inter api_eqs_inter_hc
api_eqs_subset api_eqs_subset_fast api_eqs_equal api_eqs_equal_fast
api_eqs_remove_expr api_eqs_remove_expr_hc
api_eqs_filter_exprs api_eqs_filter_exprs_hc
api_eqs_kill_zone api_eqs_kill_zone_hc
api_rev_empty api_rev_build api_rev_build_hc
api_eqs_kill_zone_indexed api_eqs_kill_zone_indexed_hc
api_eqs_cardinal api_eqs_choose
api_state_make api_state_eqs api_state_deps api_state_modified api_state_rev
api_eqd_empty api_eqd_top api_eqd_prune_empty_deps api_eqd_add_dep api_eqd_add_dep_hc
api_eqd_is_included api_eqd_is_included_hc
api_eqd_join api_eqd_join_hc api_eqd_widen api_eqd_widen_hc
api_eqd_narrow api_eqd_narrow_hc api_eqd_concat api_eqd_concat_hc
api_eqd_kill_zone api_eqd_kill_zone_hc
api_eqd_assign api_eqd_assign_hc api_eqd_assume_eq api_eqd_assume_eq_hc
api_eqd_find_equivalents api_eqd_substitute
api_eqd_enter_scope api_eqd_enter_scope_hc api_eqd_leave_scope api_eqd_leave_scope_hc
api_eqd_start_call api_eqd_start_call_hc api_eqd_finalize_call api_eqd_finalize_call_hc
api_eqd_start_recursive_call api_eqd_start_recursive_call_hc
api_eqd_finalize_recursive_call api_eqd_finalize_recursive_call_hc
api_eqd_relate
api_eq_sentinel api_eq_zone_of_vars api_eq_encode_cexp api_eq_encode_clval
api_eq_register_deps api_eq_register_deps_hc
api_eqd_kill_zone_upstream api_eqd_leave_scope_upstream api_eqd_finalize_call_upstream
api_eqd_finalize_recursive_call_upstream
api_eqs_union_upstream api_eqs_choose_upstream
api_eqd_join_fast_hc api_eqd_widen_fast_hc api_eqd_narrow_fast_hc api_eqd_kill_prune_hc
api_eqd_enter_scope_fast_hc api_eqd_leave_scope_fast_hc
api_eqd_assume_eq_hc_opt
""".split()

SMOKE = r"""
(* Equality_diff_rocq defines its own modules Z, Pos, ...: alias Zarith before
   opening it. *)
module BigZ = Z

open Equality_diff_rocq

let z = BigZ.of_int
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  let i32 = api_ty_int (z 32) true in
  let f64 = api_ty_float true in
  let ptr_ty = api_ty_ptr in
  let e0 = api_elvar (z 0) i32 false in
  let e1 = api_elvar (z 1) i32 false in
  let e2 = api_elvar (z 2) i32 false in
  let z_bot = ZMap [] in
  let z1 = ZMap [ (z 1, IItvTop) ] in
  let z2 = ZMap [ (z 2, IItvTop) ] in
  let z1_32 = ZMap [ (z 1, IItvList [ (z 0, z 31) ]) ] in
  let z2_32 = ZMap [ (z 2, IItvList [ (z 0, z 31) ]) ] in

  (* 1. Partition & lattice operations *)
  let p1 = api_eqs_unite e0 e1 api_eqs_empty in
  let p2 = api_eqs_unite e1 e2 p1 in
  check "transitive unite" (api_eqs_contains e0 p2 && api_eqs_contains e2 p2);
  check "eqs_inter join" (api_eqs_equal (api_eqs_inter p1 p2) p1);
  check "eqs_subset" (api_eqs_subset p1 p2);
  (* dependency maps: search trees, bindings in increasing key order *)
  let many = List.fold_left (fun dm i -> api_dep_add (api_elvar (z i) i32 false) z1 dm)
               api_dep_empty (List.init 300 (fun i -> 299 - i)) in
  check "300 dep bindings, sorted"
    (List.map fst (api_dep_bindings many) = List.init 300 (fun i -> api_elvar (z i) i32 false));
  check "dep_find after overwrite"
    (api_dep_find e2 (api_dep_add e2 z2 many) = Some z2 && api_dep_find e1 many = Some z1);
  check "dep_join on common keys"
    (List.length (api_dep_bindings (api_dep_join many (api_dep_add e1 z2 api_dep_empty))) = 1);

  (* 2. Bug 1: stale EAddrOf (ELMem ptr) on KModified *)
  let ptr_var = api_elvar (z 1) ptr_ty false in
  let p_var = api_elvar (z 2) ptr_ty false in
  let addr_e = api_eaddrof (api_elmem ptr_var i32 false) in
  let dm1 = api_dep_add ptr_var z1 (api_dep_add p_var z2 api_dep_empty) in
  let s1 = api_state_make (api_eqs_unite p_var addr_e api_eqs_empty) dm1 z_bot in
  let s1_fixed = api_eqd_kill_zone KModified z1 s1 in
  let s1_up = api_eqd_kill_zone_upstream KModified z1 s1 in
  check "bug1 fixed kills EAddrOf" (not (api_eqs_contains addr_e (api_state_eqs s1_fixed)));
  check "bug1 upstream keeps stale EAddrOf" (api_eqs_contains addr_e (api_state_eqs s1_up));

  (* 3. Bug 2: recursive unscope z_diff in leave_scope + finalize_call *)
  let dm2 = api_dep_add e1 z1_32 (api_dep_add e2 z2_32 api_dep_empty) in
  let pre2 = api_state_make (api_eqs_unite e1 e2 api_eqs_empty) dm2 z_bot in
  let post_raw = api_state_make api_eqs_empty api_dep_empty z1_32 in
  let fin_fixed = api_eqd_finalize_call CallISFormals pre2 (api_eqd_leave_scope z1_32 post_raw) in
  let fin_up = api_eqd_finalize_call_upstream CallISFormals pre2 (api_eqd_leave_scope_upstream z1_32 post_raw) in
  check "bug2 fixed kills x==y" (not (api_eqs_contains e1 (api_state_eqs fin_fixed)));
  check "bug2 upstream keeps stale x==y" (api_eqs_contains e1 (api_state_eqs fin_up));

  (* 4. Bug 3: eqs_union_upstream partition corruption *)
  let ua = api_eqs_unite e1 e2 api_eqs_empty in
  let ub = api_eqs_unite e0 e1 api_eqs_empty in
  check "bug3 fixed merges to 1 class" (api_eqs_cardinal (api_eqs_union ua ub) = 1);
  check "bug3 upstream leaves 2 overlapping classes" (api_eqs_cardinal (api_eqs_union_upstream ua ub) = 2);

  (* 5. Bug 4: eqs_choose_upstream returns empty class on dep-only entry *)
  let ap1 = api_ebinop BAdd e1 (api_econst_int (z 1) (z 32) true) i32 in
  let s4 = api_state_make (api_eqs_unite e2 ap1 api_eqs_empty) (api_dep_add e1 z1 api_dep_empty) z_bot in
  check "bug4 fixed returns nontrivial class"
    (match api_eqs_choose s4 with Some c -> api_eq_cardinal c >= 2 | None -> false);
  check "bug4 upstream returns empty class"
    (api_eqs_choose_upstream s4 = Some []);

  (* 6. Precond 5: IEEE-754 +0.0 == -0.0 guarded by eqd_assume_eq *)
  let f1 = api_elvar (z 10) f64 false in
  let f2 = api_elvar (z 11) f64 false in
  check "precond5 c99 +0.0 == -0.0"
    (api_cval_c99_eq (CVFloat (z 0, true)) (CVFloat (api_ieee_neg_zero true, true)) = Some true);
  check "precond5 blocked when nsz=false"
    (api_eqs_is_empty (api_state_eqs (api_eqd_assume_eq f1 f2 false api_eqd_empty)));
  check "precond5 allowed when nsz=true"
    (api_eqs_contains f1 (api_state_eqs (api_eqd_assume_eq f1 f2 true api_eqd_empty)));

  (* 7. Precond 6: volatile guard *)
  let v1 = api_elvar (z 1) i32 true in
  let c5 = api_econst_int (z 5) (z 32) true in
  let sv = api_eqd_assign v1 c5 z1 api_eqd_empty in
  check "precond6 volatile assign not united" (api_eqs_is_empty (api_state_eqs sv));
  check "precond6 volatile assume not united"
    (api_eqs_is_empty (api_state_eqs (api_eqd_assume_eq v1 c5 true api_eqd_empty)));

  (* 8. Substitute picks smaller height *)
  let sub_s = api_state_make (api_eqs_unite e2 ap1 api_eqs_empty) api_dep_empty z_bot in
  check "substitute reduces height" (api_eqd_substitute ap1 sub_s = e2);
  check "find_equivalents" (api_eqd_find_equivalents e2 sub_s = [ ap1 ]);

  (* 9. GH #181: recursive finalize_call with base substitution *)
  let z3_32 = ZMap [ (z 3, IItvList [ (z 0, z 31) ]) ] in
  let post_rec = api_state_make api_eqs_empty api_dep_empty z3_32 in
  let fin_rec_fixed =
    api_eqd_finalize_recursive_call CallISFormals [ (z 3, z 1) ] [ z 2 ] pre2 post_rec
  in
  let fin_rec_up =
    api_eqd_finalize_recursive_call_upstream CallISFormals [ (z 3, z 1) ] [ z 2 ] pre2 post_rec
  in
  check "gh181 fixed kills a==b" (not (api_eqs_contains e1 (api_state_eqs fin_rec_fixed)));
  check "gh181 upstream keeps stale a==b" (api_eqs_contains e1 (api_state_eqs fin_rec_up));
  check "eqd_relate empty" (api_eqd_relate api_eqd_empty = BSFin []);
  check "eqd_relate nonempty" (api_eqd_relate pre2 = BSTop);

  (* 10. HptmapVerified *_hc hooks, reverse-index kill, and signed-zero key distinction *)
  let hc =
    api_mk_eq_hc_hooks
      (fun x -> x) ( == ) ( == )
      (fun x -> x) ( == ) ( == )
      (fun x -> x) ( == ) ( == )
      (fun z -> z) ( == )
  in
  let sh0 = api_eqd_add_dep_hc hc e1 z1_32 (api_eqd_add_dep_hc hc e2 z2_32 api_eqd_empty) in
  let sh1 = api_eqd_assign_hc hc e1 e2 z1_32 sh0 in
  check "hc assign unites e1 == e2" (api_eqs_contains e1 (api_state_eqs sh1));
  check "hc is_included reflexive" (api_eqd_is_included_hc hc sh1 sh1);
  let sh_join = api_eqd_join_hc hc sh1 sh1 in
  check "hc join idempotent" (api_eqs_equal (api_state_eqs sh_join) (api_state_eqs sh1));
  let sh_killed = api_eqd_kill_zone_hc hc KModified z1_32 sh1 in
  check "hc indexed kill drops e1" (not (api_eqs_contains e1 (api_state_eqs sh_killed)));
  check "eqs_classes empty after kill" (api_eqs_classes (api_state_eqs sh_killed) = []);
  let fpos0 = api_econst_float (z 0) true in
  let fneg0 = api_econst_float (api_ieee_neg_zero true) true in
  check "issue #117 signed zeros distinct eqb" (not (api_sym_expr_eqb fpos0 fneg0));
  check "issue #117 signed zeros distinct hash"
    (not (BigZ.equal (api_sym_expr_hash fpos0) (api_sym_expr_hash fneg0)));
  let dm_f = api_dep_add fpos0 z1 (api_dep_add fneg0 z2 api_dep_empty) in
  check "issue #117 signed zeros distinct in dep_map"
    (api_dep_find fpos0 dm_f = Some z1 && api_dep_find fneg0 dm_f = Some z2);

  (* 11. Verified EqCexp #117 signed zero + #21 AddrOf index dependency extraction *)
  (match api_eq_encode_cexp (ECConstF64 (z 0)),
         api_eq_encode_cexp (ECConstF64 (api_ieee_neg_zero true)) with
   | Some (kp, _), Some (kn, _) -> check "eq_cexp #117 +0.0 vs -0.0 distinct" (not (api_sym_expr_eqb kp kn))
   | _ -> check "eq_cexp #117 encode failed" false);
  let idx_lv = ECLVar (z 1, ECOffNo, i32, false, z1_32) in
  let arr_addr = ECAddrOf (ECLVar (z 2, ECOffIndex (ECLval idx_lv, z 32, ECOffNo), i32, false, z2_32)) in
  (match api_eq_encode_cexp arr_addr with
   | Some (ka, ds) ->
     let s_deps = api_eq_register_deps_hc hc ds (api_eq_register_deps ds api_eqd_empty) in
     let s_eq = api_state_make (api_eqs_unite e0 ka api_eqs_empty) (api_state_deps s_deps) z_bot in
     let s_killed = api_eqd_kill_zone_hc hc KModified z1_32 s_eq in
     check "eq_cexp #21 AddrOf index killed" (not (api_eqs_contains ka (api_state_eqs s_killed)))
   | None -> check "eq_cexp #21 encode failed" false);

  (* 12. Verified indexed partition kill, incremental dep growth, and concat dep preservation *)
  let z0_32 = ZMap [ (z 0, IItvList [ (z 0, z 31) ]) ] in
  let dm_idx = api_dep_add e0 z0_32 (api_dep_add e1 z1_32 (api_dep_add e2 z2_32 api_dep_empty)) in
  let eqs_3 = api_eqs_unite e1 e2 (api_eqs_unite e0 e1 api_eqs_empty) in
  let rev_3 = api_rev_build_hc hc eqs_3 dm_idx in
  let eqs_3_idx, rev_3' = api_eqs_kill_zone_indexed_hc hc dm_idx z0_32 eqs_3 rev_3 in
  let eqs_3_ref = api_eqs_kill_zone_hc hc dm_idx z0_32 eqs_3 in
  check "indexed kill matches linear kill (3->2)" (api_eqs_equal eqs_3_idx eqs_3_ref);
  check "indexed kill keeps e1==e2" (api_eqs_contains e1 eqs_3_idx && api_eqs_contains e2 eqs_3_idx);
  let eqs_3_nil, _ = api_eqs_kill_zone_indexed_hc hc dm_idx z_bot eqs_3_idx rev_3' in
  check "indexed kill z_bottom is no-op" (api_eqs_equal eqs_3_nil eqs_3_idx);
  let eqs_3_fin, _ = api_eqs_kill_zone_indexed dm_idx (ZTop (BSFin [ z 1 ], z 0)) eqs_3_idx rev_3' in
  check "indexed kill ZTop BSFin collapses class" (api_eqs_is_empty eqs_3_fin);
  let eqs_3_top, _ = api_eqs_kill_zone_indexed dm_idx (ZTop (BSTop, z 0)) eqs_3 rev_3 in
  check "indexed kill ZTop BSTop kills var equalities" (api_eqs_is_empty eqs_3_top);
  (* Incremental dep growth: e1 footprint grows from {1} to {1, 2}; killing {2} must kill e0==e1 *)
  let sg0 = api_eqd_add_dep_hc hc e0 z0_32 (api_eqd_add_dep_hc hc e1 z1_32 api_eqd_empty) in
  let sg1 = api_eqd_assume_eq_hc hc e0 e1 true sg0 in
  let z12_32 = ZMap [ (z 1, IItvList [ (z 0, z 31) ]); (z 2, IItvList [ (z 0, z 31) ]) ] in
  let sg2 = api_eqd_add_dep_hc hc e1 z12_32 sg1 in
  let sg3 = api_eqd_kill_zone_hc hc KModified z2_32 sg2 in
  check "incremental dep growth triggers indexed kill on new base"
    (not (api_eqs_contains e1 (api_state_eqs sg3)));
  (* Concat with empty pre preserves post deps & rev without spilling to eri_top *)
  let sp0 = api_eqd_add_dep_hc hc e0 z0_32 (api_eqd_add_dep_hc hc e1 z1_32 api_eqd_empty) in
  let sp1 = api_eqd_assign_hc hc e0 e1 z0_32 sp0 in
  let sc = api_eqd_concat_hc hc api_eqd_empty sp1 in
  check "concat empty pre preserves post deps" (api_dep_find e0 (api_state_deps sc) = Some z0_32);
  let sc_k = api_eqd_kill_zone_hc hc KModified z2_32 sc in
  check "concat post equalities survive unrelated kill" (api_eqs_contains e0 (api_state_eqs sc_k));

  ignore Core_check.api_eqd_empty;
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("FRAMA_C_FACING_OPS=" ^ string_of_int __CORE_VALS__);
  print_endline "OCaml EQUALITY_CORE and EQUALITY_DIFF interfaces + smoke checks passed."
"""

sig_names = EQUALITY_DIFF
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in EQUALITY_DIFF")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: EQUALITY_DIFF drifted from the extracted interface of equality_diff_rocq: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of EqApi.v differ from EQUALITY_DIFF: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )

# EQUALITY_CORE names exactly the roots of Extract.v (the OCaml name of a root is the last
# component of its qualified name), and the core interface declares each of them.
NON_API_CORE_ROOTS = {
    "EqTypes.unop_tag", "EqTypes.binop_tag", "IntIntervals.insert_itv", "IntIntervals.itv_of_list",
    "MemoryZone.z_bottom", "MemoryZone.z_top", "MemoryZone.z_join",
}
core_names = re.findall(r"^  val\s+([a-z_][A-Za-z0-9_']*)\s*:", EQUALITY_CORE_SIG, re.M)
core_roots = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))["core_roots"]
expected = [r.rsplit(".", 1)[1] for r in core_roots]
if sorted(core_names) != sorted(expected) or len(set(core_names)) != len(core_names):
    sys.exit(
        "ERROR: EQUALITY_CORE and the roots of Extract.v differ: "
        f"{sorted(set(core_names) ^ set(expected))}"
    )
if any(not (r in NON_API_CORE_ROOTS or r.startswith("EqApi.api_")) for r in core_roots):
    sys.exit(f"ERROR: Extract.v names a root outside EqApi.api_* and the seven listed values: {core_roots}")
if not set(n for n in expected if n.startswith("api_")) <= set(sig_names):
    sys.exit("ERROR: a root of Extract.v is not an operation of EQUALITY_DIFF")
core_mli = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
core_mli_names = set(re.findall(r"^val\s+([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
absent = sorted(set(core_names) - core_mli_names)
if absent:
    sys.exit(f"ERROR: the extracted equality_core_rocq.mli does not declare {absent}")

# The exported operation count is the number of api_* values of the extracted
# interface of the diff module (= EqApi.v = EQUALITY_DIFF, checked above).
code = EQUALITY_CORE_SIG + SMOKE.replace("__API_VALS__", str(len(mli_names))).replace(
    "__CORE_VALS__", str(len(core_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  EQUALITY_DIFF declares {len(sig_names)} api_* values (= EqApi.v = equality_diff_rocq.mli); "
      f"EQUALITY_CORE declares the {len(core_names)} roots of Extract.v.")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml equality_core_rocq.mli equality_core_rocq.ml equality_diff_rocq.mli equality_diff_rocq.ml \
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
# The api_* values of equality_diff_rocq.mli are the EqApi roots of ExtractDiff.v. The exported
# operations are all the roots of ExtractDiff.v (those and the seven other roots of Extract.v),
# which name every root of Extract.v (gate 4): tools/ledger counts the distinct roots of every
# Extraction command.
api_vals = int(m.group(1))
if api_vals != parity["diff_api_operations"]:
    sys.exit(f"ERROR: {api_vals} api_* values in equality_diff_rocq.mli, "
             f"{parity['diff_api_operations']} EqApi roots in ExtractDiff.v")
exported_ops = parity["diff_operations"]
fm = re.search(r"^FRAMA_C_FACING_OPS=(\d+)$", sig_out, re.M)
if not fm or int(fm.group(1)) != parity["core_operations"]:
    sys.exit("ERROR: sig_check did not check the roots of Extract.v against EQUALITY_CORE")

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
    "extracted/equality_core_rocq.ml",
    "extracted/equality_core_rocq.mli",
    "extracted/equality_diff_rocq.ml",
    "extracted/equality_diff_rocq.mli",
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
entries = re.findall(
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
    nw_raw, re.M)
if len(entries) != len(re.findall(r"^\s*WITNESS\b", nw_raw, re.M)):
    sys.exit("ERROR: malformed WITNESS line in NegativeWitnesses.v")
stems = [e[0] for e in entries]
if not stems or len(set(stems)) != len(stems):
    sys.exit(f"ERROR: missing or duplicate WITNESS stems in NegativeWitnesses.v: {stems}")
for stem, cls, _lines, _diff in entries:
    if cls not in CLASSES:
        sys.exit(f"ERROR: WITNESS {stem}: unknown class {cls}")

nw_text = stripped["NegativeWitnesses.v"]
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", nw_text, re.M)
closed = set(assump["classes"]["closed"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems not Closed under the global context: {not_closed}")

def owner(name):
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
        sys.exit(f"ERROR: NegativeWitnesses theorem {t} belongs to no WITNESS entry")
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
    for t in d["refutations"]:
        st = statement(t)
        if st is None or not st.startswith("~"):
            sys.exit(f"ERROR: {t} is not stated as the negation of a specification")
    for t in d["fixed_theorems"]:
        st = statement(t)
        if st is None or st.startswith("~"):
            sys.exit(f"ERROR: {t} is stated as a negation")

diff_summary = {"present": False, "path": str(diff_path)}
confirmed_live = set()
notes = []
if diff_path.is_file():
    diff = json.loads(diff_path.read_text(encoding="utf-8"))
    for d_item in diff.get("live_defects", []):
        if isinstance(d_item, dict) and d_item.get("id") and d_item.get("reproduced_with_equality") is True:
            confirmed_live.add(d_item["id"])
    part_d = diff.get("part_d_direct_ocaml", {})
    if isinstance(part_d, dict):
        for k, v in part_d.items():
            if v is True:
                confirmed_live.add(k)
    diff_summary = {
        "present": True,
        "path": str(diff_path),
        "status": diff.get("status"),
        "oracle_programs": diff.get("oracle_programs"),
        "confirmed_live_ids": sorted(confirmed_live),
    }
else:
    notes.append(f"differential report not found: {diff_path}")

witnesses = []
unbacked = []
for stem, cls, lines, diff_id in entries:
    d = details[stem]
    if not diff_path.is_file():
        live = "not_checked_no_diff_report"
    elif diff_id == "none":
        live = "no_diff_report_entry"
    elif diff_id.startswith("dropin_"):
        live = "confirmed_live_dropin"
    elif diff_id in confirmed_live:
        live = "confirmed_live"
    else:
        live = "diff_id_not_found"
    if cls == "bug" and live not in ("confirmed_live", "confirmed_live_dropin"):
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
for n_ in notes:
    print("  NOTE: " + n_)

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
eval_expr_theorems = []
for name, st in statements("EqCompCertBridge.v"):
    if re.search(r"\bexec_stmt\b", st):
        exec_stmt_theorems.append("EqCompCertBridge." + name)
    if re.search(r"\beval_expr\b|\beval_lvalue\b", st):
        eval_expr_theorems.append("EqCompCertBridge." + name)
bridge_counts = assump["class_counts_by_file"].get(
    "EqCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
equality_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./equality/') and log_lines[i + 1].startswith("Warning:")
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
    "equality_build_warning_count": equality_warnings,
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
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Integers,Floats}, compcert.common.{Values,Memory}, "
                              "compcert.cfrontend.{Clight,ClightBigstep,Cop,Ctypes})",
        "bridge_theorem_count": theorems_by_file["EqCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["EqCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("EqCompCertBridge.")],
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
        "extracted/equality_core_rocq.ml",
        "extracted/equality_core_rocq.mli",
        "extracted/equality_diff_rocq.ml",
        "extracted/equality_diff_rocq.mli",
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
