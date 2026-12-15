#!/usr/bin/env bash
# Offline verification of symbolic-locs-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva "symbolic-locations" abstract domain (key/value and key/zone
# maps with reverse dependency indexes, lattice, zone invalidation,
# assignments, scope/call/recursion transfers, Mem_exec replay) proved
# against upstream CompCert 3.18 Clight, composed on IvalVerified,
# FvalVerified, OffsetmapVerified, CvalueVerified and ModelVerified.  Six
# gates; any failure exits non-zero and leaves a rocq_report.json with
# "status": "failed".  The source tree is only written in rocq_report.json
# (gate 6); extracted/ is compared, never rewritten.  Extract.v extracts what
# Frama-C links (symbolic_locs_core_rocq: the values a Frama-C file names);
# ExtractDiff.v extracts what the differential harness links
# (symbolic_locs_diff_rocq: those and the operations no Frama-C file names),
# under the same directives.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

HPTMAP_ROCQ_DIR="${HPTMAP_ROCQ_DIR:-../../hptmap-verified/rocq}"
IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"
DIFF_REPORT="${SYMBOLIC_LOCS_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  SymLocTypes.v
  SymLocState.v
  SymLocDomain.v
  SymLocsCexp.v
  SymLocApi.v
  SymLocCompCertBridge.v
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

SHIMS = ("zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c")
shim_sha = {}
for name in SHIMS:
    mine = pathlib.Path(name)
    ref = fval_dir / name
    if not mine.is_file() or not ref.is_file():
        hits.append(f"{name} or {ref} is missing")
    elif mine.read_bytes() != ref.read_bytes():
        hits.append(f"{name} is not byte-identical to {ref}")
    else:
        shim_sha[name] = hashlib.sha256(mine.read_bytes()).hexdigest()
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
    }) + chr(10),
    encoding="utf-8", newline=chr(10))
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files "
      "(ASCII, LF, no tabs, no solver cache, no build output); zarith_shim.ml, float_shim.ml "
      "and float_shim_stubs.c byte-identical to fval-verified.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/hptmap" "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" \
  "$WORK_DIR/model" "$WORK_DIR/symlocs"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/symlocs/"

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
    "SymLocTypes": "reals",
    "SymLocState": "reals",
    "SymLocDomain": "reals",
    "SymLocsCexp": "reals",
    "SymLocApi": "reals",
    "NegativeWitnesses": "reals",
    "SymLocCompCertBridge": "reals_compcert",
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

core_not_closed = [t for t in classes["reals_compcert"]
                   if not t.startswith("SymLocCompCertBridge.")]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every symbolic-locations file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "no CompCert parameter outside SymLocCompCertBridge.v, 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extractions: zero Obj.magic / assert false / == / mutable refs, identical to extracted/, Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (symbolic_locs_core_rocq); ExtractDiff.v extracts what the
# differential harness links (symbolic_locs_diff_rocq): the same values and the operations no
# Frama-C file names.
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name symbolic_locs_core_rocq.ml | head -n 1)"
EXTRACTED_DIFF_ML="$(find "$BUILD_DIR/default" -name symbolic_locs_diff_rocq.ml | head -n 1)"
for fresh in "$EXTRACTED_ML" "$EXTRACTED_DIFF_ML"; do
  if [ -z "$fresh" ] || [ ! -f "${fresh%.ml}.mli" ]; then
    echo "ERROR: extraction did not produce symbolic_locs_core_rocq.ml/.mli and symbolic_locs_diff_rocq.ml/.mli"
    exit 1
  fi
done
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" \
  "$EXTRACTED_DIFF_ML" "${EXTRACTED_DIFF_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

EXPECTED = ("symbolic_locs_core_rocq.ml", "symbolic_locs_core_rocq.mli",
            "symbolic_locs_diff_rocq.ml", "symbolic_locs_diff_rocq.mli")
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
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
extras = sorted(p.name for p in pathlib.Path("extracted").iterdir() if p.name not in EXPECTED)
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")
pathlib.Path(sys.argv[1]).write_text(json.dumps(sha) + chr(10), encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh "
      "extractions byte-identical to extracted/symbolic_locs_{core,diff}_rocq.{ml,mli} (LF).")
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
        # the same module (Pos, Coq_Pos, N, Coq_N, Z, Coq_Z) keep the items each needs.
        if re.match(r"^\s*(module \w+ [=:]|struct|sig|end)\s*$", line):
            lines += ["", line, ""]
        else:
            lines.append(line)
    return [b.strip("\n") for b in "\n".join(lines).split("\n\n") if b.strip()]

# Every block of the core module appears verbatim in the diff module: the code Frama-C links is
# the code the differential harness runs.
shared = {}
for ext in ("ml", "mli"):
    core = split_blocks(pathlib.Path(f"extracted/symbolic_locs_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(split_blocks(pathlib.Path(f"extracted/symbolic_locs_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of symbolic_locs_core_rocq.{ext} are not in "
                 f"symbolic_locs_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

def roots(name):
    # The roots are everything after the file name of the single Extraction command (qualified
    # names such as SymLocApi.api_top included), up to its final period.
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
    "diff_api_operations": sum(1 for r in diff_roots if r.startswith("SymLocApi.api_")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of symbolic_locs_core_rocq found verbatim in "
      f"symbolic_locs_diff_rocq; {len(core_roots)} roots in Extract.v, all among the {len(diff_roots)} of ExtractDiff.v.")
PARITY

CURRENT_GATE=5
echo "[5/6] Compiling Zarith and float shims + both extractions + SYMBOLIC_LOCS_CORE / SYMBOLIC_LOCS_DIFF interfaces & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f float_shim.ml "$TMP_COMPILE/float_shim.ml"
cp -f float_shim_stubs.c "$TMP_COMPILE/float_shim_stubs.c"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/symbolic_locs_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/symbolic_locs_core_rocq.mli"
cp -f "$EXTRACTED_DIFF_ML" "$TMP_COMPILE/symbolic_locs_diff_rocq.ml"
cp -f "${EXTRACTED_DIFF_ML%.ml}.mli" "$TMP_COMPILE/symbolic_locs_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/symbolic_locs_diff_rocq.mli" SymLocApi.v \
  "$TMP_COMPILE/symbolic_locs_core_rocq.mli" "$PARITY_JSON" <<'PY'
import json, pathlib, re, sys

# What Frama-C links: the 34 values of Symbolic_locs_core_rocq that a Frama-C file names
# (dropin-integration/eva_plugins/verified_symbolic_locs/verified_symbolic_locs.ml), with the
# types of the extracted interface: 29 SymLocApi operations and five SymLocTypes functions that
# the adapter's hash-consing tables call.
SYMBOLIC_LOCS_CORE_SIG = """module type SYMBOLIC_LOCS_CORE = sig
  open Symbolic_locs_core_rocq
  val sym_expr_hash : sym_expr -> Zarith_shim.z
  val aval_eqb : cval -> cval -> bool
  val zone_eqb : zone -> zone -> bool
  val klist_eqb : sym_expr list -> sym_expr list -> bool
  val bkt_eqb : ('a1 -> 'a1 -> bool) -> (sym_expr * 'a1) list -> (sym_expr * 'a1) list -> bool
  val api_sym_expr_eqb : sym_expr -> sym_expr -> bool
  val api_zone_bottom : zone
  val api_top : sl_state
  val api_empty : sl_state
  val api_narrow : sl_state -> sl_state -> sl_state
  val api_entry : sym_expr -> cval -> zone -> val_entry
  val api_interesting_exp : (sym_expr -> bool) -> (sym_expr -> bool) -> sym_expr -> bool
  val api_is_included_hc : sl_hc_hooks -> sl_state -> sl_state -> bool
  val api_update_hc : sl_hc_hooks -> val_entry list -> sl_state -> sl_state
  val api_assume_hc : sl_hc_hooks -> val_entry list -> sl_state -> sl_state
  val api_assign_lval_hc :
    sl_hc_hooks -> val_entry list -> sym_expr option -> zone -> zone -> cval option -> bool -> bool ->
    bool -> sl_state -> sl_state
  val api_logic_assign_dispatch_hc :
    sl_hc_hooks -> bool -> Zarith_shim.z list option -> zone -> sl_state -> sl_state
  val api_enter_scope_hc : sl_hc_hooks -> Zarith_shim.z list -> sl_state -> sl_state
  val api_leave_scope_hc : sl_hc_hooks -> Zarith_shim.z list -> sl_state -> sl_state
  val api_overwrite_hc : sl_hc_hooks -> Zarith_shim.z list -> sl_state -> sl_state
  val api_start_call_hc :
    sl_hc_hooks -> val_entry list -> Zarith_shim.z list option -> sl_state -> sl_state
  val api_finalize_call_hc : sl_hc_hooks -> Zarith_shim.z list option -> sl_state -> sl_state
  val api_filter_hc : sl_hc_hooks -> Zarith_shim.z list -> sl_state -> sl_state
  val api_reuse_hc : sl_hc_hooks -> Zarith_shim.z list -> sl_state -> sl_state -> sl_state
  val api_lower_cexp_tagged : sl_cexp -> (sym_expr * (sym_expr * Zarith_shim.z) list) option
  val api_lower_cexp : sl_cexp -> sym_expr option
  val api_lower_clval : sl_clval -> sym_expr option
  val api_zone_of_bit_entries :
    (Zarith_shim.z * (Zarith_shim.z * Zarith_shim.z) list option) list -> zone
  val api_values_sorted : sl_state -> (sym_expr * cval) list
  val api_join_fast_hc :
    sl_hc_hooks -> (sl_state -> sl_state -> bool) -> Zarith_shim.z -> sl_state -> sl_state -> sl_state
  val api_widen_fast_hc :
    sl_hc_hooks -> (sl_state -> sl_state -> bool) -> Zarith_shim.z -> Zarith_shim.z list -> sl_state ->
    sl_state -> sl_state
  val api_expr_fkind : sym_expr -> bool option
  val api_extract_opt : sym_expr option -> sl_state -> cval option
  val api_zone_top : zone
end

(* What Frama-C links: the 34 values of Extract.v. *)
module Core_check : SYMBOLIC_LOCS_CORE = Symbolic_locs_core_rocq
"""

# The five SymLocTypes roots of Extract.v (the other roots are SymLocApi.api_* operations).
CORE_TYPES_ROOTS = (
    "SymLocTypes.sym_expr_hash",
    "SymLocTypes.aval_eqb",
    "SymLocTypes.zone_eqb",
    "SymLocTypes.klist_eqb",
    "SymLocTypes.bkt_eqb",
)

# What the differential harness links (Symbolic_locs_diff_rocq, ExtractDiff.v): every api_*
# definition of SymLocApi.v.
SYMBOLIC_LOCS_DIFF = """
api_ty_int api_ty_float api_ty_ptr api_econst_int
api_econst_float api_elvar api_elmem api_eaddrof
api_eunop api_ebinop api_ecast api_is_lval
api_expr_ty api_expr_is_volatile api_sym_expr_cmp api_sym_expr_eqb
api_sym_expr_hash api_key_vars api_conc_int api_conc_ptr api_conc_float
api_conc_view api_wrap_int api_eval_unop api_eval_binop
api_eval_cast api_conc_eq api_mem_make api_mem_write
api_mem_kill api_mem_cell api_raw_eval api_eval_addr
api_aval_int api_aval_ints api_aval_ptr api_aval_join
api_aval_is_included api_aval_bases api_zone_bottom api_zone_base
api_zone_range api_zone_join api_zone_intersects api_zone_bases
api_top api_empty api_find api_find_zone
api_keys api_cardinal api_deps_of api_syn_of
api_add_key api_remove_key api_kill api_remove_bases
api_prune api_join api_widen api_narrow
api_is_included api_entry api_interesting_exp api_update
api_assume api_extract api_store_value api_store_indeterminate
api_assign api_logic_assign api_enter_scope api_leave_scope
api_free api_overwrite api_start_call api_finalize_call
api_filter api_rebuild api_reuse api_leave_scope_upstream
api_free_upstream api_start_call_upstream api_finalize_call_upstream api_reuse_upstream
api_widen_upstream
api_hc_default api_add_key_hc api_remove_key_hc api_kill_hc
api_remove_bases_hc api_prune_hc api_join_hc api_widen_hc
api_is_included_hc api_update_hc api_assume_hc api_store_value_hc
api_store_indeterminate_hc api_assign_hc api_assign_lval_hc api_logic_assign_hc
api_logic_assign_dispatch_hc api_enter_scope_hc api_leave_scope_hc api_free_hc
api_overwrite_hc api_start_call_hc api_finalize_call_hc api_filter_hc
api_rebuild_hc api_reuse_hc api_lower_cexp_tagged api_lower_cexp
api_lower_clval_tagged api_lower_clval api_zone_of_bit_entries api_state_cmp
api_state_eqb api_state_hash api_values_sorted
api_join_fast_hc api_widen_fast_hc api_expr_fkind api_extract_opt api_zone_top
""".split()

SMOKE = r"""
(* Symbolic_locs_diff_rocq defines its own modules Z, Pos, ...: alias Zarith before
   opening it. *)
module BigZ = Z

open Symbolic_locs_diff_rocq

let z = BigZ.of_int
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  let ptr = api_ty_ptr in
  let i32 = api_ty_int (z 32) true in
  let t = api_elvar (z 3) ptr false in
  let p = api_elvar (z 4) ptr false in
  let deref = api_elmem p i32 false in
  let zt = api_zone_base (z 3) in
  let z1 = api_zone_base (z 1) in
  let z4 = api_zone_base (z 4) in
  let zderef = api_zone_join z1 z4 in
  let sc = z 8 in
  let px = api_aval_ptr (z 1) (z 0) in
  let py = api_aval_ptr (z 2) (z 0) in
  let seven = api_aval_int (z 7) in

  (* 1. State and lattice *)
  let s_tx = api_add_key t px zt api_top in
  check "find after add" (api_find t s_tx = Some px);
  check "top has no key" (api_find t api_top = None);
  check "kill removes the key" (api_find t (api_kill zt s_tx) = None);
  check "kill elsewhere keeps the key" (api_find t (api_kill (api_zone_base (z 9)) s_tx) = Some px);
  check "volatile key rejected"
    (BigZ.equal (api_cardinal (api_add_key (api_elvar (z 3) ptr true) seven zt api_top)) BigZ.zero);
  check "join keeps common keys" (api_find t (api_join sc s_tx s_tx) = Some px);
  check "join drops one-sided keys" (api_find t (api_join sc s_tx api_top) = None);
  check "is_included" (api_is_included s_tx api_top && not (api_is_included api_top s_tx));
  check "narrow is the first argument" (api_find t (api_narrow s_tx api_top) = Some px);

  (* 2. Mem_exec replay: stale key (upstream) and merge abort (upstream) *)
  let prev = api_filter [ z 1 ] s_tx in
  check "memexec_stale_reuse: upstream keeps the stale key"
    (match api_reuse_upstream [ z 1 ] api_top prev with
     | Some s -> api_find t s = Some px
     | None -> false);
  check "memexec_stale_reuse: fixed drops the key" (api_find t (api_reuse [ z 1 ] api_top prev) = None);
  let cur = api_add_key t py zt api_top in
  check "memexec_merge_crash: upstream aborts" (api_reuse_upstream [ z 1 ] cur prev = None);
  check "memexec_merge_crash: fixed keeps the current binding"
    (api_find t (api_reuse [ z 1 ] cur prev) = Some py);

  (* 3. free *)
  check "free_dangling: upstream keeps the key" (api_find t (api_free_upstream [ z 1 ] s_tx) = Some px);
  check "free_dangling: fixed drops the key" (api_find t (api_free [ z 1 ] s_tx) = None);

  (* 4. Recursion and scopes *)
  let s_d = api_add_key deref seven zderef api_top in
  let rb = Some [ z 1; z 2 ] in
  check "recursive_finalize_stale: upstream keeps the key"
    (api_find deref (api_finalize_call_upstream rb s_d) = Some seven);
  check "recursive_finalize_stale: fixed drops the key" (api_find deref (api_finalize_call rb s_d) = None);
  check "recursive_start_stale: upstream keeps the key"
    (api_find deref (api_start_call_upstream [] rb s_d) = Some seven);
  check "recursive_start_stale: fixed drops the key" (api_find deref (api_start_call [] rb s_d) = None);
  check "leave_scope_syntactic: upstream keeps the key"
    (api_find deref (api_leave_scope_upstream [ z 1 ] s_d) = Some seven);
  check "leave_scope_syntactic: fixed drops the key" (api_find deref (api_leave_scope [ z 1 ] s_d) = None);
  check "non-recursive finalize is the identity" (api_find deref (api_finalize_call None s_d) = Some seven);

  (* 5. Assignment *)
  check "assign_self_reference: not recorded"
    (api_find deref (api_store_value deref z4 z4 seven false api_top) = None);
  check "weak assignment recorded" (api_find deref (api_store_value deref z1 z4 seven false api_top) = Some seven);
  check "exact assignment not recorded" (api_find deref (api_store_value deref z1 z4 seven true api_top) = None);
  check "volatile assignment only invalidates"
    (api_find t (api_assign [] t zt api_zone_bottom (Some seven) false true true s_tx) = None);
  check "update binds the valuation" (api_find t (api_update [ api_entry t px zt ] api_top) = Some px);

  (* 6. Concrete semantics *)
  check "3-bit unsigned bitfield wraps" (BigZ.equal (api_wrap_int (z 9) (z 3) false) (z 1));
  check "5-bit signed bitfield wraps" (BigZ.equal (api_wrap_int (z 17) (z 5) true) (z (-15)));
  let st =
    api_mem_make [ ((z 4, z 0), api_conc_ptr (z 1) (z 0)); ((z 1, z 0), api_conc_int (z 7)) ] []
  in
  check "raw_eval reads through a pointer"
    (match api_raw_eval st deref with
     | Some c -> api_conc_view c = (z 0, (z 7, z 0))
     | None -> false);
  check "raw_eval fails on a dead base" (api_raw_eval (api_mem_kill [ z 1 ] st) deref = None);
  check "eval_addr" (api_eval_addr st deref = Some (z 1, z 0));
  let pz = api_conc_view (api_conc_float BigZ.zero true) in
  let nz = api_conc_view (api_conc_float (BigZ.shift_left BigZ.one 63) true) in
  check "binary64 signed zeros are distinct" (pz <> nz);
  let pz32 = api_conc_view (api_conc_float BigZ.zero false) in
  let nz32 = api_conc_view (api_conc_float (BigZ.shift_left BigZ.one 31) false) in
  check "binary32 signed zeros are distinct" (pz32 <> nz32);

  ignore Core_check.api_empty;
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("FRAMA_C_FACING_OPS=" ^ string_of_int __CORE_VALS__);
  print_endline "OCaml SYMBOLIC_LOCS_CORE and SYMBOLIC_LOCS_DIFF interfaces + smoke checks passed."
"""

sig_names = SYMBOLIC_LOCS_DIFF
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in SYMBOLIC_LOCS_DIFF")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: SYMBOLIC_LOCS_DIFF drifted from the extracted interface of symbolic_locs_diff_rocq: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of SymLocApi.v differ from SYMBOLIC_LOCS_DIFF: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )

# SYMBOLIC_LOCS_CORE names exactly the roots of Extract.v (no root is renamed by extraction), and
# the core interface declares each of them.
core_names = re.findall(r"^  val\s+([a-z_][A-Za-z0-9_']*)\s*:", SYMBOLIC_LOCS_CORE_SIG, re.M)
core_roots = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))["core_roots"]
expected = [r.split(".")[-1] for r in core_roots]
if sorted(core_names) != sorted(expected) or len(set(core_names)) != len(core_names):
    sys.exit(
        "ERROR: SYMBOLIC_LOCS_CORE and the roots of Extract.v differ: "
        f"{sorted(set(core_names) ^ set(expected))}"
    )
if any(not (r in CORE_TYPES_ROOTS or r.startswith("SymLocApi.api_")) for r in core_roots):
    sys.exit(f"ERROR: Extract.v names a root outside SymLocApi.api_* and {list(CORE_TYPES_ROOTS)}: {core_roots}")
if not set(n for n in expected if n.startswith("api_")) <= set(sig_names):
    sys.exit("ERROR: a root of Extract.v is not an operation of SYMBOLIC_LOCS_DIFF")
core_mli = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
core_mli_names = set(re.findall(r"^val\s+([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
absent = sorted(set(core_names) - core_mli_names)
if absent:
    sys.exit(f"ERROR: the extracted symbolic_locs_core_rocq.mli does not declare {absent}")

# API_EXPORTED_OPS is the number of api_* values of the extracted interface of the diff module
# (= SymLocApi.v = SYMBOLIC_LOCS_DIFF, checked above).
code = SYMBOLIC_LOCS_CORE_SIG + SMOKE.replace("__API_VALS__", str(len(mli_names))).replace(
    "__CORE_VALS__", str(len(core_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  SYMBOLIC_LOCS_DIFF declares {len(sig_names)} api_* values (= SymLocApi.v = symbolic_locs_diff_rocq.mli); "
      f"SYMBOLIC_LOCS_CORE declares the {len(core_names)} roots of Extract.v.")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml symbolic_locs_core_rocq.mli symbolic_locs_core_rocq.ml \
    symbolic_locs_diff_rocq.mli symbolic_locs_diff_rocq.ml sig_check.ml \
    float_shim_stubs.o -cclib -lm -o sig_check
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
# The api_* values of symbolic_locs_diff_rocq.mli are the SymLocApi roots of ExtractDiff.v. The
# exported operations are all the roots of ExtractDiff.v (those and the five SymLocTypes functions of
# Extract.v), which name every root of Extract.v (gate 4): tools/ledger counts the distinct roots of
# every Extraction command.
api_vals = int(m.group(1))
if api_vals != parity["diff_api_operations"]:
    sys.exit(f"ERROR: {api_vals} api_* values in symbolic_locs_diff_rocq.mli, "
             f"{parity['diff_api_operations']} SymLocApi roots in ExtractDiff.v")
exported_ops = parity["diff_operations"]
fm = re.search(r"^FRAMA_C_FACING_OPS=(\d+)$", sig_out, re.M)
if not fm or int(fm.group(1)) != parity["core_operations"]:
    sys.exit("ERROR: sig_check did not check the roots of Extract.v against SYMBOLIC_LOCS_CORE")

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
    "extracted/symbolic_locs_core_rocq.ml",
    "extracted/symbolic_locs_core_rocq.mli",
    "extracted/symbolic_locs_diff_rocq.ml",
    "extracted/symbolic_locs_diff_rocq.mli",
]
ocaml_loc ={f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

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
closed = set(assump["classes"]["closed"]) | set(assump["classes"]["reals"])
not_closed = [t for t in nw_thms if "NegativeWitnesses." + t not in closed]
if not_closed:
    sys.exit(f"ERROR: NegativeWitnesses theorems depend on a CompCert parameter: {not_closed}")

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
        if isinstance(d_item, dict) and d_item.get("id") and d_item.get("reproduced_with_symbolic_locations") is True:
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
for n_ in notes:
    print("  NOTE: " + n_)

by_class = {c: sorted(w["id"] for w in witnesses if w["classification"] == c) for c in CLASSES}

def statements(fname):
    return re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)\s*:(.*?)^\s*Proof\.", stripped[fname], re.M | re.S)

exec_stmt_theorems = []
eval_expr_theorems = []
for name, st in statements("SymLocCompCertBridge.v"):
    if re.search(r"\bexec_stmt\b", st):
        exec_stmt_theorems.append("SymLocCompCertBridge." + name)
    if re.search(r"\beval_expr\b|\beval_lvalue\b", st):
        eval_expr_theorems.append("SymLocCompCertBridge." + name)
bridge_counts = assump["class_counts_by_file"].get(
    "SymLocCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
stage_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./symlocs/') and log_lines[i + 1].startswith("Warning:")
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
    "symbolic_locs_build_warning_count": stage_warnings,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_compcert_parameters_core": assump["zero_compcert_parameters_core"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "shims_identical_to_fval": True,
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
        "bridge_theorem_count": theorems_by_file["SymLocCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["SymLocCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("SymLocCompCertBridge.")],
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
        "extracted/symbolic_locs_core_rocq.ml",
        "extracted/symbolic_locs_core_rocq.mli",
        "extracted/symbolic_locs_diff_rocq.ml",
        "extracted/symbolic_locs_diff_rocq.mli",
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
