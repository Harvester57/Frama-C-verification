#!/usr/bin/env bash
# Offline verification of inout-sign-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva "inout" and "sign" domains and their shared infrastructure
# (Sign_val / Sign_value, Simple_memory, Simpler_domains, Inout_domain,
# Hcexprs) proved against upstream CompCert 3.18 (Integers, Cop, Memory,
# Clight, ClightBigstep), composed on IvalVerified, FvalVerified,
# OffsetmapVerified, CvalueVerified and ModelVerified.  Six
# gates; any failure exits non-zero and leaves a rocq_report.json with
# "status": "failed".  The source tree is only written in rocq_report.json
# (gate 6); extracted/ is compared, never rewritten.  Extract.v extracts what
# Frama-C links (inout_sign_core_rocq: the values a Frama-C file names);
# ExtractDiff.v extracts what the differential harness links
# (inout_sign_diff_rocq: those and the operations no Frama-C file names),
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
DIFF_REPORT="${INOUT_SIGN_DIFF_REPORT:-../diff/diff_report.json}"

ROCQ_FILES=(
  SignValue.v
  SimpleMemory.v
  SignCexp.v
  InoutDomain.v
  HcexprsSpec.v
  InoutSignApi.v
  InoutSignCompCertBridge.v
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

SHIMS = ("zarith_shim.ml",)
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
      "(ASCII, LF, no tabs, no solver cache, no build output); zarith_shim.ml byte-identical "
      "to fval-verified.")
PY

CURRENT_GATE=2
echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/hptmap" "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" \
  "$WORK_DIR/model" "$WORK_DIR/inoutsign"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/inoutsign/"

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
    "SignValue": "reals",
    "SimpleMemory": "reals",
    "SignCexp": "closed",
    "InoutDomain": "reals",
    "HcexprsSpec": "reals",
    "InoutSignApi": "reals",
    "NegativeWitnesses": "reals",
    "InoutSignCompCertBridge": "reals_compcert",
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
                   if not t.startswith("InoutSignCompCertBridge.")]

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
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every InoutSign_core file): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters; "
    "no CompCert parameter outside InoutSignCompCertBridge.v, 0 unexpected axioms."
)
PY

CURRENT_GATE=4
echo "[4/6] Checking the fresh extractions: zero Obj.magic / assert false / == / mutable refs, identical to extracted/, Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (inout_sign_core_rocq); ExtractDiff.v extracts what the
# differential harness links (inout_sign_diff_rocq): the same values and the operations no
# Frama-C file names.
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name inout_sign_core_rocq.ml | head -n 1)"
EXTRACTED_DIFF_ML="$(find "$BUILD_DIR/default" -name inout_sign_diff_rocq.ml | head -n 1)"
for fresh in "$EXTRACTED_ML" "$EXTRACTED_DIFF_ML"; do
  if [ -z "$fresh" ] || [ ! -f "${fresh%.ml}.mli" ]; then
    echo "ERROR: extraction did not produce inout_sign_core_rocq.ml/.mli and inout_sign_diff_rocq.ml/.mli"
    exit 1
  fi
done
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" \
  "$EXTRACTED_DIFF_ML" "${EXTRACTED_DIFF_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

EXPECTED = ("inout_sign_core_rocq.ml", "inout_sign_core_rocq.mli",
            "inout_sign_diff_rocq.ml", "inout_sign_diff_rocq.mli")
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
      "extractions byte-identical to extracted/inout_sign_{core,diff}_rocq.{ml,mli} (LF).")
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
        # the same module (Pos, Coq_Pos, N, Coq_N, Z, Nat) keep the items each needs.
        if re.match(r"^\s*(module \w+ [=:]|struct|sig|end)\s*$", line):
            lines += ["", line, ""]
        else:
            lines.append(line)
    return [b.strip("\n") for b in "\n".join(lines).split("\n\n") if b.strip()]

# Every block of the core module appears verbatim in the diff module: the code Frama-C links is
# the code the differential harness runs.
shared = {}
for ext in ("ml", "mli"):
    core = split_blocks(pathlib.Path(f"extracted/inout_sign_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(split_blocks(pathlib.Path(f"extracted/inout_sign_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of inout_sign_core_rocq.{ext} are not in "
                 f"inout_sign_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

def roots(name):
    # The roots are everything after the file name of the single Extraction command (qualified
    # names such as InoutSignApi.api_io or SignValue.s_top), up to its final period.
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    found = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    if len(found) != 1:
        sys.exit(f"ERROR: {name} must hold exactly one Extraction command")
    body = text[text.index(found[0]) + len(found[0]):].strip()
    if not body.endswith("."):
        sys.exit(f"ERROR: the Extraction command of {name} must end the file")
    names = body[:-1].split()
    if not names or any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)+", r) for r in names):
        sys.exit(f"ERROR: a root of {name} is not a qualified name: {names}")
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
    "diff_api_operations": sum(1 for r in diff_roots if r.startswith("InoutSignApi.api_")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of inout_sign_core_rocq found verbatim in "
      f"inout_sign_diff_rocq; {len(core_roots)} roots in Extract.v, all among the {len(diff_roots)} of ExtractDiff.v.")
PARITY

CURRENT_GATE=5
echo "[5/6] Compiling the Zarith shim + both extractions + INOUT_SIGN_CORE / INOUT_SIGN_DIFF interfaces & smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/inout_sign_core_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/inout_sign_core_rocq.mli"
cp -f "$EXTRACTED_DIFF_ML" "$TMP_COMPILE/inout_sign_diff_rocq.ml"
cp -f "${EXTRACTED_DIFF_ML%.ml}.mli" "$TMP_COMPILE/inout_sign_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/inout_sign_diff_rocq.mli" InoutSignApi.v \
  "$TMP_COMPILE/inout_sign_core_rocq.mli" "$PARITY_JSON" <<'PY'
import json, pathlib, re, sys

# What Frama-C links: the 42 values of Inout_sign_core_rocq that a Frama-C file names, with the
# types of the extracted interface. dropin-integration/eva_plugins/verified_sign/verified_sign.ml
# calls 12 SignValue functions and constants and 22 InoutSignApi operations; inout_domain.ml (as
# patched by dropin-integration/eva_tail_v10_patch/patches/inout_domain_v10.patch) calls the
# IntIntervals functions insert_itv and itv_of_list and 6 InoutSignApi operations.
INOUT_SIGN_CORE_SIG = """module type INOUT_SIGN_CORE = sig
  open Inout_sign_core_rocq
  val s_top : sign
  val s_zerov : sign
  val sign_eqb : sign -> sign -> bool
  val s_is_included : sign -> sign -> bool
  val s_join : sign -> sign -> sign
  val s_narrow : sign -> sign -> sign option
  val inject_int : Zarith_shim.z -> sign
  val forward_binop : binop -> sign -> sign -> sign option
  val rewrap_integer : irange -> sign -> sign
  val forward_cast : scalar_typ -> scalar_typ -> sign -> sign
  val assume_non_zero : sign -> sign_truth
  val backward_binop : binop -> sign -> sign -> sign -> (sign option * sign option) option
  val insert_itv :
    Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) list -> (Zarith_shim.z * Zarith_shim.z) list
  val itv_of_list : (Zarith_shim.z * Zarith_shim.z) list -> int_intervals
  val api_sm_top : sign state
  val api_ps_empty : pset
  val api_ps_add : Zarith_shim.z -> pset -> pset
  val api_sm_bindings : sign state -> (Zarith_shim.z * sign) list
  val api_sm_remove_hc : (sign state -> sign state) -> sloc -> sign state -> sign state
  val api_sm_remove_variables_hc : (sign state -> sign state) -> Zarith_shim.z list -> sign state -> sign state
  val api_sm_join_hc :
    (sign state -> sign state) -> (sign state -> sign state -> bool) -> (sign -> sign -> bool) -> sign state ->
    sign state -> sign state
  val api_sm_widen_hc :
    (sign state -> sign state) -> (sign state -> sign state -> bool) -> (sign -> sign -> bool) -> sign state ->
    sign state -> sign state
  val api_sm_is_included_hc :
    (sign state -> sign state -> bool) -> (sign -> sign -> bool) -> sign state -> sign state -> bool
  val api_sm_narrow_hc :
    (sign state -> sign state) -> (sign state -> sign state -> bool) -> (sign -> sign -> bool) -> sign state ->
    sign state -> sign state option
  val api_sm_filter_shape_hc : (sign state -> sign state) -> pset -> sign state -> sign state
  val api_sm_overwrite_shape_hc :
    (sign state -> sign state) -> (sign state -> sign state -> bool) -> pset -> sign state -> sign state ->
    sign state
  val api_sm_reuse_shape_hc :
    (sign state -> sign state) -> (sign state -> sign state -> bool) -> pset -> sign state -> sign state ->
    sign state
  val api_io : zone -> zone -> zone -> zone -> inout
  val api_io_view : inout -> zone * (zone * (zone * zone))
  val api_catenate : inout -> inout -> inout
  val api_io_assume : zone -> inout -> inout
  val api_io_finalize_call : zone -> (Zarith_shim.z * Zarith_shim.z) list -> inout -> inout -> inout
  val api_io_entry_state : inout list -> inout
  val api_sc_sign_code : sign -> int
  val api_sc_sign_cmp : sign -> sign -> int
  val api_sc_constant : Zarith_shim.z option -> sign
  val api_sc_forward_unop : irange option -> unop -> sign -> sign
  val api_sc_find_hc : env -> sloc -> Zarith_shim.z -> sign state -> sign
  val api_sc_bind_entries_hc : (sign state -> sign state) -> sc_loc_entry list -> sign state -> sign state
  val api_sc_assign_hc :
    (sign state -> sign state) -> sc_loc_entry list -> env -> sloc -> Zarith_shim.z -> sign option ->
    sign state -> sign state
  val api_sc_start_call_hc :
    (sign state -> sign state) -> (Zarith_shim.z list * (Zarith_shim.z * Zarith_shim.z) list) option ->
    sc_loc_entry list -> sign state -> sign state * bool
  val api_sc_finalize_call_hc :
    (sign state -> sign state) -> (sign state -> sign state -> bool) ->
    (pset * (Zarith_shim.z * Zarith_shim.z) list) option -> sign state -> sign state -> sign state * bool
end

(* What Frama-C links: the 42 values of Extract.v. *)
module Core_check : INOUT_SIGN_CORE = Inout_sign_core_rocq
"""

# The 14 roots of Extract.v that are not InoutSignApi.api_* operations: SignValue functions and
# constants that verified_sign.ml calls, and the IntIntervals functions that inout_domain.ml calls.
CORE_VALUE_ROOTS = (
    "SignValue.s_top",
    "SignValue.s_zerov",
    "SignValue.sign_eqb",
    "SignValue.s_is_included",
    "SignValue.s_join",
    "SignValue.s_narrow",
    "SignValue.inject_int",
    "SignValue.forward_binop",
    "SignValue.rewrap_integer",
    "SignValue.forward_cast",
    "SignValue.assume_non_zero",
    "SignValue.backward_binop",
    "IntIntervals.insert_itv",
    "IntIntervals.itv_of_list",
)

# What the differential harness links (Inout_sign_diff_rocq, ExtractDiff.v): every api_*
# definition of InoutSignApi.v.
INOUT_SIGN_DIFF = """
api_sign api_sign_flags api_sign_top api_sign_join
api_sign_narrow api_sign_is_included api_sign_eqb api_inject_int
api_neg_unop api_bitwise_not api_logical_not api_plus
api_mul api_cdiv api_cmod api_bitwise_and
api_bitwise_or api_bitwise_xor api_logical_and api_logical_or
api_forward_binop api_math_binop api_rewrap_integer api_wrap
api_forward_cast api_assume_non_zero api_backward_comp_right api_backward_binop
api_cmp_value api_sign_of_ints api_reduce_with_ints api_sign_mem
api_var_info api_loc_map api_loc_garbled api_loc_top
api_sm_top api_ps_empty api_ps_add api_sm_add api_sm_add_hc api_sm_find api_sm_binding
api_sm_bindings api_sm_of_list api_sm_of_list_hc
api_sm_remove_upstream api_sm_remove api_sm_remove_hc api_sm_remove_variables api_sm_remove_variables_hc
api_sm_join api_sm_join_hc api_sm_widen_hc api_sm_is_included api_sm_is_included_hc
api_sm_narrow api_sm_narrow_hc api_sm_filter_shape_hc api_sm_overwrite_shape_hc
api_sm_reuse api_sm_reuse_shape_hc api_sm_start_recursive_call api_sm_start_recursive_call_hc
api_sm_finalize_recursive_call api_sm_finalize_recursive_call_shape_hc api_zone_bottom api_zone_top api_zone_var
api_zone_join api_zone_mem_base api_zone_is_included api_io
api_io_view api_io_empty api_io_top api_io_join
api_io_narrow api_io_is_included api_catenate api_io_assign
api_io_assume api_io_remove_variables api_io_finalize_call_upstream api_io_finalize_call
api_io_entry_state_upstream api_io_entry_state api_ecint api_ecreal
api_evar api_emul api_eplus api_eaddrof_var
api_eindex_var api_float_eq_upstream api_exp_eqb_upstream api_exp_eqb
api_hashcons_upstream api_hashcons api_replace_upstream api_replace
api_syntactic_read_count api_syntactic_addr_count
api_sc_sign_code api_sc_sign_cmp api_sc_constant api_sc_forward_unop
api_sc_find_hc api_sc_bind_loc_hc api_sc_bind_entries_hc api_sc_assign_hc
api_sc_start_call_hc api_sc_finalize_call_hc
""".split()

SMOKE = r"""
(* Inout_sign_diff_rocq defines its own modules Z, Pos, ...: alias Zarith before
   opening it. *)
module BigZ = Z

open Inout_sign_diff_rocq

let z = BigZ.of_int
let check name b =
  if not b then (print_endline ("SMOKE FAILURE: " ^ name); exit 1)

let () =
  (* 1. Sign lattice and transfer functions *)
  let pos = api_sign true false false and neg = api_sign false false true in
  let zero = api_sign false true false in
  check "inject_int" (api_sign_eqb (api_inject_int (z (-3))) neg);
  check "plus pos pos is pos" (api_sign_eqb (api_plus pos pos) pos);
  check "mul neg neg is pos" (api_sign_eqb (api_mul neg neg) pos);
  check "and neg neg is neg" (api_sign_eqb (api_bitwise_and neg neg) neg);
  check "div by zero is bottom" (api_forward_binop (z 3) pos zero = None);
  check "narrow disjoint is bottom" (api_sign_narrow pos neg = None);
  check "rewrap unsigned" (api_sign_eqb (api_rewrap_integer (z 32) false neg) (api_sign true true false));
  check "wrap -1 to unsigned 8" (BigZ.equal (api_wrap (z 8) false (z (-1))) (z 255));
  (* exhaustive soundness of the forward operators on small integers *)
  let signs = List.concat_map (fun p -> List.concat_map (fun zr -> List.map (fun n -> api_sign p zr n) [false; true]) [false; true]) [false; true] in
  let ints = List.map z [-3; -2; -1; 0; 1; 2; 3] in
  List.iter (fun code ->
    List.iter (fun a -> List.iter (fun b -> List.iter (fun x -> List.iter (fun y ->
      if api_sign_mem a x && api_sign_mem b y then
        match api_math_binop (z code) x y with
        | None -> ()
        | Some r ->
          (match api_forward_binop (z code) a b with
           | Some s -> check ("forward_binop sound " ^ string_of_int code) (api_sign_mem s r)
           | None -> check "forward_binop bottom" false)) ints) ints) signs) signs)
    [0; 1; 2; 3; 4; 7; 11; 13; 14; 15; 16; 17];
  (* 2. Simple_memory *)
  let e = [ (z 1, api_var_info (z 32) (z 7) true false); (z 2, api_var_info (z 32) (z 7) true false) ] in
  let l1 = api_loc_map [ (z 1, Some [ z 0 ]) ] (Some (z 32)) in
  let s1 = api_sm_add e l1 (z 7) neg api_sm_top in
  check "strong update" (api_sm_binding (z 1) s1 = Some neg);
  check "find" (api_sign_eqb (api_sm_find e l1 (z 7) s1) neg);
  let weak = api_loc_map [ (z 1, Some [ z 0 ]); (z 2, Some [ z 0 ]) ] (Some (z 32)) in
  let s2 = api_sm_add e weak (z 7) pos s1 in
  check "weak update joins" (api_sm_binding (z 1) s2 = Some (api_sign true false true));
  check "type mismatch removes" (api_sm_binding (z 1) (api_sm_add e l1 (z 8) pos s1) = None);
  check "remove_top: upstream raises" (api_sm_remove_upstream (api_loc_top None) s1 = None);
  check "remove_top: fixed returns top" (api_sm_binding (z 1) (api_sm_remove (api_loc_top None) s1) = None);
  check "collision: upstream aborts"
    (api_sm_finalize_recursive_call [ z 5 ] [] (api_sm_of_list [ (z 5, pos) ])
       (api_sm_of_list [ (z 5, neg) ]) = None);
  check "bindings in increasing base order, first binding wins"
    (api_sm_bindings (api_sm_of_list [ (z 9, pos); (z 2, neg); (z 9, neg); (z 5, zero) ])
     = [ (z 2, neg); (z 5, zero); (z 9, pos) ]);
  let many = List.fold_left (fun s i -> api_sm_add [ (z i, api_var_info (z 32) (z 7) true false) ]
                                         (api_loc_map [ (z i, Some [ z 0 ]) ] (Some (z 32))) (z 7)
                                         (if i mod 2 = 0 then pos else neg) s) api_sm_top
               (List.init 300 (fun i -> 299 - i)) in
  check "300 bindings, sorted" (List.map fst (api_sm_bindings many) = List.init 300 z);
  check "join keeps agreeing bindings"
    (List.length (api_sm_bindings (api_sm_join many many)) = 300);
  let other = api_sm_add e l1 (z 7) neg (api_sm_of_list [ (z 4, neg) ]) in
  check "join on common bases only"
    (api_sm_bindings (api_sm_join many other)
     = [ (z 1, neg); (z 4, api_sign true false true) ]);
  check "is_included reflexive" (api_sm_is_included many many);
  check "reuse keeps unwritten" (api_sm_binding (z 1) (api_sm_reuse [ z 2 ] s1 api_sm_top) = Some neg);
  (* 2b. HptmapVerified _hc fast_eq and shape combinators *)
  let id_intern x = x in
  let peq a b = a == b in
  check "join_hc physical short-circuit"
    (api_sm_join_hc id_intern peq peq many many == many);
  check "widen_hc physical short-circuit"
    (api_sm_widen_hc id_intern peq peq many many == many);
  check "is_included_hc physical short-circuit"
    (api_sm_is_included_hc peq peq many many);
  check "narrow_hc physical short-circuit"
    (match api_sm_narrow_hc id_intern peq peq many many with Some r -> r == many | None -> false);
  let shape = api_ps_add (z 1) (api_ps_add (z 4) api_ps_empty) in
  check "filter_shape_hc"
    (api_sm_bindings (api_sm_filter_shape_hc id_intern shape many) = [ (z 1, neg); (z 4, pos) ]);
  check "overwrite_shape_hc"
    (api_sm_binding (z 1) (api_sm_overwrite_shape_hc id_intern peq shape many (api_sm_of_list_hc id_intern [ (z 1, zero) ]))
     = Some zero);
  check "overwrite_shape_hc drops unwritten in shape"
    (api_sm_binding (z 4) (api_sm_overwrite_shape_hc id_intern peq shape many (api_sm_of_list_hc id_intern [ (z 1, zero) ]))
     = None);
  check "overwrite_shape_hc preserves outside shape"
    (api_sm_binding (z 2) (api_sm_overwrite_shape_hc id_intern peq shape many (api_sm_of_list_hc id_intern [ (z 1, zero) ]))
     = Some pos);
  (* 3. Inout *)
  let za = api_zone_var (z 1) in
  let up = api_io_finalize_call_upstream api_io_empty api_io_empty in
  let fx = api_io_finalize_call za [] api_io_empty api_io_empty in
  let inputs c = match api_io_view c with (_, (i, _)) -> i in
  let sure c = match api_io_view c with (_, (_, (u, _))) -> u in
  check "call_args: upstream drops the argument read" (not (api_zone_mem_base (z 1) (inputs up)));
  check "call_args: fixed records the argument read" (api_zone_mem_base (z 1) (inputs fx));
  let post = api_io api_zone_bottom api_zone_bottom (api_zone_var (z 7)) api_zone_bottom in
  check "recursive_copies: upstream keeps the copy"
    (api_zone_mem_base (z 7) (sure (api_io_finalize_call_upstream api_io_empty post)));
  check "recursive_copies: fixed renames the copy"
    (not (api_zone_mem_base (z 7) (sure (api_io_finalize_call api_zone_bottom [ (z 7, z 3) ] api_io_empty post))));
  let init = api_io_assign api_zone_bottom (api_zone_var (z 3)) true api_io_empty in
  check "entry_initializers: upstream" (api_zone_mem_base (z 3) (sure (api_io_entry_state_upstream [ init ])));
  check "entry_initializers: fixed" (not (api_zone_mem_base (z 3) (sure (api_io_entry_state [ init ]))));
  (* 4. Hcexprs *)
  let a = api_evar (z 1) in
  let negz = api_emul a (api_ecreal (BigZ.shift_left BigZ.one 63) (z 64) None) in
  let posz = api_emul a (api_ecreal BigZ.zero (z 64) None) in
  check "signed_zero: upstream equality" (api_exp_eqb_upstream negz posz);
  check "signed_zero: fixed equality" (not (api_exp_eqb negz posz));
  check "signed_zero: upstream representative" (snd (api_hashcons_upstream [ negz ] posz) = negz);
  check "signed_zero: fixed representative" (snd (api_hashcons [ negz ] posz) = posz);
  ignore Core_check.api_sm_top;
  print_endline ("API_EXPORTED_OPS=" ^ string_of_int __API_VALS__);
  print_endline ("FRAMA_C_FACING_OPS=" ^ string_of_int __CORE_VALS__);
  print_endline "OCaml INOUT_SIGN_CORE and INOUT_SIGN_DIFF interfaces + smoke checks passed."
"""

sig_names = INOUT_SIGN_DIFF
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in INOUT_SIGN_DIFF")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: INOUT_SIGN_DIFF drifted from the extracted interface of inout_sign_diff_rocq: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of InoutSignApi.v differ from INOUT_SIGN_DIFF: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )

# INOUT_SIGN_CORE names exactly the roots of Extract.v (no root is renamed by extraction), and the
# core interface declares each of them.
core_names = re.findall(r"^  val\s+([a-z_][A-Za-z0-9_']*)\s*:", INOUT_SIGN_CORE_SIG, re.M)
core_roots = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))["core_roots"]
expected = [r.split(".")[-1] for r in core_roots]
if sorted(core_names) != sorted(expected) or len(set(core_names)) != len(core_names):
    sys.exit(
        "ERROR: INOUT_SIGN_CORE and the roots of Extract.v differ: "
        f"{sorted(set(core_names) ^ set(expected))}"
    )
if any(not (r in CORE_VALUE_ROOTS or r.startswith("InoutSignApi.api_")) for r in core_roots):
    sys.exit(f"ERROR: Extract.v names a root outside InoutSignApi.api_* and {list(CORE_VALUE_ROOTS)}: {core_roots}")
if not set(n for n in expected if n.startswith("api_")) <= set(sig_names):
    sys.exit("ERROR: a root of Extract.v is not an operation of INOUT_SIGN_DIFF")
core_mli = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
core_mli_names = set(re.findall(r"^val\s+([a-z_][A-Za-z0-9_']*)\s*:", core_mli, re.M))
absent = sorted(set(core_names) - core_mli_names)
if absent:
    sys.exit(f"ERROR: the extracted inout_sign_core_rocq.mli does not declare {absent}")

# API_EXPORTED_OPS is the number of api_* values of the extracted interface of the diff module
# (= InoutSignApi.v = INOUT_SIGN_DIFF, checked above).
code = INOUT_SIGN_CORE_SIG + SMOKE.replace("__API_VALS__", str(len(mli_names))).replace(
    "__CORE_VALS__", str(len(core_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  INOUT_SIGN_DIFF declares {len(sig_names)} api_* values (= InoutSignApi.v = inout_sign_diff_rocq.mli); "
      f"INOUT_SIGN_CORE declares the {len(core_names)} roots of Extract.v.")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml inout_sign_core_rocq.mli inout_sign_core_rocq.ml \
    inout_sign_diff_rocq.mli inout_sign_diff_rocq.ml sig_check.ml -o sig_check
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
# The api_* values of inout_sign_diff_rocq.mli are the InoutSignApi roots of ExtractDiff.v. The
# exported operations are all the roots of ExtractDiff.v (those and the 12 SignValue and 2
# IntIntervals functions of Extract.v), which name every root of Extract.v (gate 4):
# tools/ledger counts the distinct roots of every Extraction command.
api_vals = int(m.group(1))
if api_vals != parity["diff_api_operations"]:
    sys.exit(f"ERROR: {api_vals} api_* values in inout_sign_diff_rocq.mli, "
             f"{parity['diff_api_operations']} InoutSignApi roots in ExtractDiff.v")
exported_ops = parity["diff_operations"]
fm = re.search(r"^FRAMA_C_FACING_OPS=(\d+)$", sig_out, re.M)
if not fm or int(fm.group(1)) != parity["core_operations"]:
    sys.exit("ERROR: sig_check did not check the roots of Extract.v against INOUT_SIGN_CORE")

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
    "extracted/inout_sign_core_rocq.ml",
    "extracted/inout_sign_core_rocq.mli",
    "extracted/inout_sign_diff_rocq.ml",
    "extracted/inout_sign_diff_rocq.mli",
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
    r"^\s*WITNESS\s+stem=([a-z0-9_]+)\s+class=([a-z]+)\s+lines=([A-Za-z0-9_.:,/-]+)\s+diff=([A-Za-z0-9_]+)\s*$",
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
        if isinstance(d_item, dict) and d_item.get("id") and d_item.get("reproduced_live") is True:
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
for name, st in statements("InoutSignCompCertBridge.v"):
    if re.search(r"\bexec_stmt\b", st):
        exec_stmt_theorems.append("InoutSignCompCertBridge." + name)
    if re.search(r"\beval_expr\b|\beval_lvalue\b", st):
        eval_expr_theorems.append("InoutSignCompCertBridge." + name)
bridge_counts = assump["class_counts_by_file"].get(
    "InoutSignCompCertBridge.v", {"closed": 0, "reals": 0, "reals_compcert": 0})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

log_lines = build_log.splitlines()
stage_warnings = sum(
    1 for i in range(len(log_lines) - 1)
    if log_lines[i].startswith('File "./inoutsign/') and log_lines[i + 1].startswith("Warning:")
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
    "inout_sign_build_warning_count": stage_warnings,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_compcert_parameters_core": assump["zero_compcert_parameters_core"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "shim_identical_to_fval": True,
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
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.{Integers,Floats}, compcert.common.{Values,Memory,Events}, "
                              "compcert.cfrontend.{Clight,ClightBigstep,Cop,Ctypes})",
        "bridge_theorem_count": theorems_by_file["InoutSignCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["InoutSignCompCertBridge.v"],
        "closed_count": bridge_counts["closed"],
        "stdlib_reals_only_count": bridge_counts["reals"],
        "stdlib_reals_and_compcert_count": bridge_counts["reals_compcert"],
        "compcert_parameter_theorems": [
            t for t in assump["classes"]["reals_compcert"]
            if t.startswith("InoutSignCompCertBridge.")],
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
        "extracted/inout_sign_core_rocq.ml",
        "extracted/inout_sign_core_rocq.mli",
        "extracted/inout_sign_diff_rocq.ml",
        "extracted/inout_sign_diff_rocq.mli",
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
