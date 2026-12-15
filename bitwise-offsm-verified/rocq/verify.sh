#!/usr/bin/env bash
# Offline verification of bitwise-offsm-verified (Rocq 9.2, Track B): Frama-C
# 34.0~beta Eva -eva-domains bitwise (Offsm_value + Offsm_domain), composed
# read-only on HptmapVerified, IvalVerified, FvalVerified, OffsetmapVerified,
# CvalueVerified, and ModelVerified.
# Six gates; any failure exits non-zero. The source tree is only written in
# rocq_report.json (gate 6); extracted/ is compared, never rewritten.
# Extract.v extracts what Frama-C links (bitwise_offsm_rocq: the values a
# Frama-C file names); ExtractDiff.v extracts what the differential harness
# links (bitwise_offsm_diff_rocq: those and the operations no Frama-C file
# names), under the same directives.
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

mkdir -p extracted

ROCQ_FILES=(
  BitwiseTypes.v
  OffsmValue.v
  OffsmDomain.v
  BitwiseCexp.v
  BitwiseOffsmApi.v
  BitwiseCompCertBridge.v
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
EXTRACT_JSON="$(mktemp)"
PARITY_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
cleanup() {
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" \
    "$EXTRACT_JSON" "$PARITY_JSON" "$SIG_OUT"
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
mkdir -p "$WORK_DIR/hptmap" "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" "$WORK_DIR/model" "$WORK_DIR/bitwise"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/bitwise/"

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
    sys.exit("ERROR: a Print Assumptions command of Extract.v is not in one-per-line form")
dups = sorted({d for d in directives if directives.count(d) > 1})
if dups:
    sys.exit(f"ERROR: duplicate Print Assumptions directives: {dups}")

theorems = []
for fname in rocq_files:
    # The two extraction files state no theorem (checked below and in gate 4); ExtractDiff.v
    # is outside the axiom audit, which Extract.v carries.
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

ALLOWED_REALS_THMS = {
    "OffsmValue.ov_float32_bits_to_offsm_sound",
    "OffsmValue.ov_float64_bits_to_offsm_sound",
    "OffsmValue.ov_strengthen_v_sound_int",
    "BitwiseCexp.bw_cexp_reduced_unop_plan_float_uses_core",
    "BitwiseCexp.bw_cexp_reduced_unop_plan_int_narrows",
    "BitwiseCexp.bw_cexp_binop_finish_shiftlt_keeps_native",
    "BitwiseCexp.bw_cexp_rewrap_integer_mismatch_none",
    "BitwiseCexp.bw_cexp_rewrap_integer_sound_int",
    "BitwiseCexp.bw_cexp_reduced_cast_top_keeps_native",
    "BitwiseOffsmApi.api_ov_strengthen_v_sound_int",
    "NegativeWitnesses.fixed_shift_strengthen_satisfies_spec",
    "BitwiseCompCertBridge.bridge_sem_cast_i8_i32_unsigned",
    "BitwiseCompCertBridge.bridge_float32_qnan_bits_sound",
}
ALLOWED_REALS_COMPCERT_THMS = {
    "BitwiseCompCertBridge.bridge_clight_bitwise_and_assign_sound",
}

unknown_allow = sorted((ALLOWED_REALS_THMS | ALLOWED_REALS_COMPCERT_THMS) - set(directives))
if unknown_allow:
    sys.exit(f"ERROR: allowlisted theorems without directive: {unknown_allow}")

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
                sys.exit(f"ERROR: unparsable line inside a Print Assumptions block (line {i + 1}): {cur!r}")
            axioms.append(m.group(1))
            i += 1
        if not axioms:
            sys.exit(f"ERROR: empty Axioms block before line {i + 1}")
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
        if thm not in ALLOWED_REALS_COMPCERT_THMS:
            violations.append((thm, cls, sorted(axs)))
    else:
        cls = "reals"
        if thm not in ALLOWED_REALS_THMS and thm not in ALLOWED_REALS_COMPCERT_THMS:
            violations.append((thm, cls, sorted(axs)))
    classes[cls].append(thm)

if unexpected:
    print("ERROR: Unexpected axioms detected outside Stdlib.Reals and CompCert Events:")
    for item in unexpected:
        print(f"  {item}")
    sys.exit(1)
if violations:
    print("ERROR: Theorems unexpectedly depend on axioms:")
    for thm, cls, axs in violations:
        print(f"  {thm} ({cls}): {axs}")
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
    "allowed_reals_theorems": sorted(ALLOWED_REALS_THMS),
    "allowed_reals_compcert_theorems": sorted(ALLOWED_REALS_COMPCERT_THMS),
    "classes": classes,
    "class_counts_by_file": by_file,
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of all 6 Rocq files): "
    f"{len(classes['closed'])} Closed under the global context, "
    f"{len(classes['reals'])} Stdlib.Reals-only, "
    f"{len(classes['reals_compcert'])} Stdlib.Reals + CompCert Events parameters, "
    "0 unexpected axioms."
)
PY

echo "[4/6] Checking the fresh extractions: zero Obj.magic / assert false / == / mutable refs, identical to extracted/, Extract.v/ExtractDiff.v parity..."
# Extract.v extracts what Frama-C links (bitwise_offsm_rocq); ExtractDiff.v extracts what the
# differential harness links (bitwise_offsm_diff_rocq): the same values and the operations no
# Frama-C file names.
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name bitwise_offsm_rocq.ml | head -n 1)"
EXTRACTED_DIFF_ML="$(find "$BUILD_DIR/default" -name bitwise_offsm_diff_rocq.ml | head -n 1)"
for fresh in "$EXTRACTED_ML" "$EXTRACTED_DIFF_ML"; do
  if [ -z "$fresh" ] || [ ! -f "${fresh%.ml}.mli" ]; then
    echo "ERROR: extraction did not produce bitwise_offsm_rocq.ml/.mli and bitwise_offsm_diff_rocq.ml/.mli"
    exit 1
  fi
done
python3 - "$EXTRACT_JSON" "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" \
  "$EXTRACTED_DIFF_ML" "${EXTRACTED_DIFF_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

EXPECTED = (
    "bitwise_offsm_rocq.ml",
    "bitwise_offsm_rocq.mli",
    "bitwise_offsm_diff_rocq.ml",
    "bitwise_offsm_diff_rocq.mli",
)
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
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs; fresh extractions "
      "byte-identical to extracted/bitwise_offsm_rocq.{ml,mli} and extracted/bitwise_offsm_diff_rocq.{ml,mli} (LF).")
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

def source(name):
    return strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))

def directives(name):
    sentences = [" ".join(s.split()) for s in re.split(r"\.\s*\n", source(name))]
    return [s for s in sentences if s.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

for name in ("Extract.v", "ExtractDiff.v"):
    if re.search(r"^\s*(Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s", source(name), re.M):
        sys.exit(f"ERROR: {name} must not state theorems or lemmas")
if re.search(r"^\s*Print\s+Assumptions\b", source("ExtractDiff.v"), re.M):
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
    core = split_blocks(pathlib.Path(f"extracted/bitwise_offsm_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(split_blocks(pathlib.Path(f"extracted/bitwise_offsm_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of bitwise_offsm_rocq.{ext} are not in "
                 f"bitwise_offsm_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

QUALID = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")

def roots(name):
    # The roots are everything after the file name of the one Extraction command, up to its
    # final period: qualified names such as HptTree.pt_find or BitwiseOffsmApi.api_ov_top.
    text = source(name)
    found = re.findall(r'^Extraction\s+"[^"]+"', text, re.M)
    if len(found) != 1:
        sys.exit(f"ERROR: {name} must hold exactly one Extraction command")
    body = text[text.index(found[0]) + len(found[0]):].strip()
    if not body.endswith("."):
        sys.exit(f"ERROR: the Extraction command of {name} must end the file")
    names = body[:-1].split()
    bad = [r for r in names if not QUALID.fullmatch(r)]
    if bad:
        sys.exit(f"ERROR: {name} names roots that are not qualified identifiers: {bad}")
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
    "diff_roots": diff_roots,
    "core_operations": len(core_roots),
    "diff_operations": len(diff_roots),
    "diff_api_operations": sum(1 for r in diff_roots if r.startswith("BitwiseOffsmApi.api_")),
}), encoding="utf-8")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of bitwise_offsm_rocq found verbatim in "
      f"bitwise_offsm_diff_rocq; {len(core_roots)} roots in Extract.v, all among the {len(diff_roots)} "
      "of ExtractDiff.v.")
PARITY

echo "[5/6] Compiling Zarith shim + both extractions + BITWISE_OFFSM_CORE / BITWISE_OFFSM_DIFF signatures & witness smoke tests..."
cp -f zarith_shim.ml "$TMP_COMPILE/zarith_shim.ml"
cp -f "$EXTRACTED_ML" "$TMP_COMPILE/bitwise_offsm_rocq.ml"
cp -f "${EXTRACTED_ML%.ml}.mli" "$TMP_COMPILE/bitwise_offsm_rocq.mli"
cp -f "$EXTRACTED_DIFF_ML" "$TMP_COMPILE/bitwise_offsm_diff_rocq.ml"
cp -f "${EXTRACTED_DIFF_ML%.ml}.mli" "$TMP_COMPILE/bitwise_offsm_diff_rocq.mli"

python3 - "$TMP_COMPILE/sig_check.ml" "$TMP_COMPILE/bitwise_offsm_diff_rocq.mli" BitwiseOffsmApi.v \
  "$TMP_COMPILE/bitwise_offsm_rocq.mli" "$PARITY_JSON" <<'PY'
import json, pathlib, re, sys

# What the differential harness links (Bitwise_offsm_diff_rocq, ExtractDiff.v): every api_*
# definition of BitwiseOffsmApi.v, with its type.
SIGNATURE = r"""module type BITWISE_OFFSM_DIFF = sig
  (* Offsm_value: 33 operations *)
    val api_ov_default : Zarith_shim.z -> B.offsetmap
    val api_ov_inject : Zarith_shim.z -> B.v_or_uninit -> B.offsetmap
    val api_ov_basic_copy : Zarith_shim.z -> Zarith_shim.z -> B.offsetmap -> B.offsetmap B.or_bottom
    val api_ov_basic_paste : Zarith_shim.z -> Zarith_shim.z -> B.offsetmap -> B.offsetmap -> B.offsetmap B.or_bottom
    val api_ov_basic_find : bool -> Zarith_shim.z -> Zarith_shim.z -> B.offsetmap -> B.v_or_uninit
    val api_ov_basic_add : bool -> Zarith_shim.z -> Zarith_shim.z -> B.v_or_uninit -> B.offsetmap -> B.offsetmap B.or_bottom
    val api_ov_read_bit : bool -> B.offsetmap -> Zarith_shim.z -> B.bit_info
    val api_ov_explode : bool -> B.offsetmap -> B.offsetmap
    val api_ov_bitwise_or : bool -> B.offsetmap -> B.offsetmap -> B.offsetmap option
    val api_ov_bitwise_and : bool -> B.offsetmap -> B.offsetmap -> B.offsetmap option
    val api_ov_bitwise_xor : bool -> B.offsetmap -> B.offsetmap -> B.offsetmap option
    val api_ov_bnot : B.offsetmap -> B.offsetmap
    val api_ov_shift : bool -> Zarith_shim.z -> bool -> B.offsetmap -> B.shift_dir -> Zarith_shim.z -> B.offsetmap
    val api_ov_cast : bool -> Zarith_shim.z -> Zarith_shim.z -> bool -> B.offsetmap -> B.offsm_or_top
    val api_ov_top : B.offsm_or_top
    val api_ov_is_included : B.offsm_or_top -> B.offsm_or_top -> bool
    val api_ov_join : B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top
    val api_ov_widen : B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top
    val api_ov_narrow : bool -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top B.or_bottom
    val api_ov_forward_unop : B.bw_unop -> B.offsm_or_top -> B.offsm_or_top
    val api_ov_forward_binop : bool -> B.bw_binop -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top
    val api_ov_forward_cast : bool -> B.scalar_type -> B.scalar_type -> B.offsm_or_top -> B.offsm_or_top
    val api_ov_backward_unop : B.bw_unop -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top option
    val api_ov_backward_binop : B.bw_binop -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top option * B.offsm_or_top option
    val api_ov_backward_cast : B.scalar_type -> B.scalar_type -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top option
    val api_ov_to_offsm : B.scalar_type -> B.cval -> B.offsm_or_top -> B.offsm_or_top
    val api_ov_strengthen_v : bool -> B.scalar_type -> B.cval -> B.offsm_or_top -> B.cval
    val api_ov_reduced_unop : bool -> B.scalar_type -> B.bw_unop -> B.prod_val -> B.prod_val
    val api_ov_reduced_binop : bool -> B.scalar_type -> B.bw_binop -> B.prod_val -> B.prod_val -> B.cval -> B.prod_val
    val api_ov_reduced_cast : bool -> B.scalar_type -> B.scalar_type -> B.prod_val -> B.cval -> B.prod_val
    val api_ov_float32_bits_to_offsm : Zarith_shim.z -> B.offsm_or_top
    val api_ov_float64_bits_to_offsm : Zarith_shim.z -> B.offsm_or_top
    val api_ov_bool_cast_fixed : bool -> Zarith_shim.z -> Zarith_shim.z -> bool -> B.offsetmap -> B.offsm_or_top
  (* Offsm_domain: 22 operations *)
    val api_bw_bottom : B.bw_state
    val api_bw_top : B.bw_state
    val api_bw_empty : B.bw_state
    val api_bw_join : B.model_env -> B.bw_state -> B.bw_state -> B.bw_state
    val api_bw_widen : B.model_env -> B.bw_state -> B.bw_state -> B.bw_state
    val api_bw_is_included : B.model_env -> B.bw_state -> B.bw_state -> bool
    val api_bw_narrow : B.model_env -> bool -> B.bw_state -> B.bw_state -> B.bw_state
    val api_bw_kill_bases : B.model_env -> B.addr_bits -> B.bw_state -> B.bw_state
    val api_bw_paste_offsetmap : B.model_env -> bool -> bool -> B.bw_state -> B.offsetmap -> B.addr_bits -> Zarith_shim.z -> B.bw_state
    val api_bw_kill : B.model_env -> bool -> B.location -> B.bw_state -> B.bw_state
    val api_bw_store : B.model_env -> bool -> bool -> B.location -> B.offsm_or_top -> B.bw_state -> B.bw_state
    val api_bw_assign : B.model_env -> bool -> bool -> B.location -> B.offsm_or_top -> B.bw_state -> B.bw_state
    val api_bw_find_loc : B.model_env -> bool -> B.bw_state -> B.location -> B.offsm_or_top
    val api_bw_extract_lval : B.model_env -> bool -> B.bw_state -> B.location -> B.offsm_or_top
    val api_bw_extract_expr : B.model_env -> bool -> B.bw_state -> B.bw_expr -> B.offsm_or_top
    val api_bw_assume : B.model_env -> bool -> B.location -> B.offsm_or_top -> B.bw_state -> B.bw_state
    val api_bw_filter_base : (B.base_id0 -> bool) -> B.bw_state -> B.bw_state
    val api_bw_remove_variables : B.base_id0 list -> B.bw_state -> B.bw_state
    val api_bw_enter_scope : B.base_id0 list -> B.bw_state -> B.bw_state
    val api_bw_leave_scope : B.base_id0 list -> B.bw_state -> B.bw_state
    val api_bw_start_call : ((B.base_id0 * B.location) * B.offsm_or_top) list -> B.model_env -> bool -> B.bw_state -> B.bw_state
    val api_bw_finalize_call : B.base_id0 list -> B.bw_state -> B.bw_state
  (* Upstream bug models: 8 operations *)
    val api_ov_merge_split_rem_upstream : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z
    val api_ov_read_bit_upstream : bool -> B.offsetmap -> Zarith_shim.z -> B.bit_info
    val api_ov_signed_default_upstream : bool -> Zarith_shim.z -> Zarith_shim.z -> B.offsetmap -> B.offsetmap
    val api_ov_bnot_float_upstream : bool -> B.offsetmap -> B.offsetmap option
    val api_ov_merge_mismatch_upstream : bool -> B.bw_binop -> B.offsetmap -> B.offsetmap -> B.offsetmap option
    val api_ov_reduced_shift_upstream : bool -> B.scalar_type -> B.bw_binop -> B.prod_val -> B.prod_val -> B.cval -> B.prod_val
    val api_bw_store_top_size_upstream : B.model_env -> bool -> bool -> B.location -> B.offsm_or_top -> B.bw_state -> B.bw_state option
    val api_bw_store_size0_garbled_upstream : B.model_env -> bool -> bool -> B.location -> B.offsm_or_top -> B.bw_state -> B.bw_state
  (* Frama-C-facing compositions: 2 operations *)
    val api_ov_join_fast : (B.offsm_or_top -> B.offsm_or_top -> bool) -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top
    val api_ov_narrow_fast : (B.offsm_or_top -> B.offsm_or_top -> bool) -> bool -> B.offsm_or_top -> B.offsm_or_top -> B.offsm_or_top B.or_bottom
  (* Single source of truth for exported count *)
    val api_exported_ops : Zarith_shim.z
end
"""

# What Frama-C links: the 55 values of Bitwise_offsm_rocq that a Frama-C file names (the
# verified-bitwise adapter, dropin-integration/eva_plugins/verified_bitwise/verified_bitwise.ml,
# and Eva's offsm_domain.ml and offsm_value.ml), with the types of the extracted interface.
CORE_SIGNATURE = r"""module type BITWISE_OFFSM_CORE = sig
  open Bitwise_offsm_rocq
  val pt_find : Zarith_shim.z -> 'a1 ptree -> 'a1 option
  val pt_empty : 'a1 ptree
  val pt_add : Zarith_shim.z -> 'a1 -> 'a1 ptree -> 'a1 ptree
  val pt_to_list : 'a1 ptree -> (Zarith_shim.z * 'a1) list
  val ps_empty : pset
  val ps_add : Zarith_shim.z -> pset -> pset
  val mk_v_int : Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z -> Zarith_shim.z -> v_scalar
  val vou_top : v_or_uninit
  val vou_is_isotropic : v_or_uninit -> bool
  val mk_norm_slice : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> v_or_uninit -> slice
  val slice_restrict : slice -> Zarith_shim.z -> Zarith_shim.z -> slice
  val om_size : offsetmap -> Zarith_shim.z
  val om_create_isotropic : Zarith_shim.z -> v_or_uninit -> offsetmap
  val top : itv
  val flt32_to_bits : flt -> Zarith_shim.z
  val flt32_of_bits : Zarith_shim.z -> flt
  val flt64_to_bits : flt -> Zarith_shim.z
  val flt64_of_bits : Zarith_shim.z -> flt
  val ov_map2 : (slice -> slice -> slice) -> offsetmap -> offsetmap -> offsetmap option
  val ov_sign_bit : bool -> Zarith_shim.z -> offsetmap -> v_or_uninit
  val ov_signed_default : bool -> Zarith_shim.z -> Zarith_shim.z -> offsetmap -> offsetmap
  val bw_join_hc :
    (offsetmap ptree -> offsetmap ptree) -> (offsetmap ptree -> offsetmap ptree -> bool) ->
    (offsetmap -> offsetmap -> bool) -> model_env -> bw_state -> bw_state -> bw_state
  val bw_widen_hc :
    (offsetmap ptree -> offsetmap ptree) -> (offsetmap ptree -> offsetmap ptree -> bool) ->
    (offsetmap -> offsetmap -> bool) -> model_env -> bw_state -> bw_state -> bw_state
  val bw_is_included_hc :
    (offsetmap ptree -> offsetmap ptree -> bool) -> (offsetmap -> offsetmap -> bool) -> model_env ->
    bw_state -> bw_state -> bool
  val bw_kill_hc : (offsetmap ptree -> offsetmap ptree) -> model_env -> bool -> location -> bw_state -> bw_state
  val bw_filter_shape_hc : (offsetmap ptree -> offsetmap ptree) -> pset -> bw_state -> bw_state
  val bw_enter_scope_hc : (offsetmap ptree -> offsetmap ptree) -> base_id0 list -> bw_state -> bw_state
  val bw_leave_scope_hc : (offsetmap ptree -> offsetmap ptree) -> base_id0 list -> bw_state -> bw_state
  val bw_cexp_inject_int : Zarith_shim.z -> Zarith_shim.z -> offsm_or_top
  val bw_cexp_forward_cast :
    bool -> scalar_type option -> scalar_type option -> bool -> offsm_or_top -> offsm_or_top
  val bw_cexp_reduced_unop_plan :
    bool -> scalar_type -> bw_unop -> cval -> bool -> Zarith_shim.z option -> Zarith_shim.z option ->
    offsm_or_top -> bw_unop_plan
  val bw_cexp_reduced_binop_prep :
    scalar_type -> bw_binop -> cval -> cval -> Zarith_shim.z option -> Zarith_shim.z option ->
    Zarith_shim.z option -> Zarith_shim.z option -> offsm_or_top -> offsm_or_top -> offsm_or_top * offsm_or_top
  val bw_cexp_reduced_binop_finish :
    bool -> scalar_type -> bw_binop -> cval -> cval -> cval -> offsm_or_top -> offsm_or_top -> bw_binop_finish
  val bw_cexp_rewrap_integer : bool -> Zarith_shim.z -> bool -> cval -> offsm_or_top -> cval option
  val bw_cexp_reduced_cast_finish :
    bool -> scalar_type option -> scalar_type option -> bool -> cval -> cval -> offsm_or_top -> offsm_or_top ->
    bw_cast_finish
  val bw_cexp_store_loc_hc :
    (offsetmap ptree -> offsetmap ptree) -> model_env -> bool -> bool -> location -> offsm_or_top -> bw_state ->
    bw_state
  val bw_cexp_is_empty_or_top : bw_state -> bool
  val bw_cexp_extract_lval_fold :
    model_env -> bool -> bool -> bool -> bool -> bw_state -> location list -> offsm_or_top option
  val bw_cexp_overwrite_hc :
    (offsetmap ptree -> offsetmap ptree) -> (offsetmap ptree -> offsetmap ptree -> bool) -> pset -> bw_state ->
    bw_state -> bw_state
  val bw_cmp_offsm : offsetmap -> offsetmap -> int
  val bw_cmp_offsm_or_top : offsm_or_top -> offsm_or_top -> int
  val bw_hash_offsm : offsetmap -> Zarith_shim.z
  val bw_hash_offsm_or_top : offsm_or_top -> Zarith_shim.z
  val api_ov_inject : Zarith_shim.z -> v_or_uninit -> offsetmap
  val api_ov_read_bit : bool -> offsetmap -> Zarith_shim.z -> bit_info
  val api_ov_top : offsm_or_top
  val api_ov_is_included : offsm_or_top -> offsm_or_top -> bool
  val api_ov_forward_unop : bw_unop -> offsm_or_top -> offsm_or_top
  val api_ov_forward_binop : bool -> bw_binop -> offsm_or_top -> offsm_or_top -> offsm_or_top
  val api_bw_bottom : bw_state
  val api_bw_top : bw_state
  val api_bw_empty : bw_state
  val api_bw_store : model_env -> bool -> bool -> location -> offsm_or_top -> bw_state -> bw_state
  val api_ov_join_fast : (offsm_or_top -> offsm_or_top -> bool) -> offsm_or_top -> offsm_or_top -> offsm_or_top
  val api_ov_narrow_fast :
    (offsm_or_top -> offsm_or_top -> bool) -> bool -> offsm_or_top -> offsm_or_top -> offsm_or_top or_bottom
end
"""

SMOKE = r"""
(* What the differential harness links: the api_* values of ExtractDiff.v. *)
module Check : BITWISE_OFFSM_DIFF = B

(* What Frama-C links: the 55 values of Extract.v. *)
module Core_check : BITWISE_OFFSM_CORE = Bitwise_offsm_rocq

let zi = Z.of_int
let null_info = { B.bi_kind = B.BKNull; bi_validity = B.VInvalid; bi_read_only = false }
let global_info hi = { B.bi_kind = B.BKGlobal; bi_validity = B.VKnown (zi 0, zi hi); bi_read_only = false }
let env b = if Z.equal b Z.zero then null_info else global_info 31
let single z = B.IRange (Some (zi z), Some (zi z), zi 0, zi 1)
let vou_const z =
  { B.vou_flags = { B.v_init = true; v_esc = false };
    vou_val = B.VInt (Some (zi z), Some (zi z), zi 0, zi 1) }
let vou_uninit =
  { B.vou_flags = { B.v_init = false; v_esc = false };
    vou_val = B.VBot }

let () =
  (* 1. merge_list negative remainder normalized into [0, m) *)
  let r_bug = Check.api_ov_merge_split_rem_upstream (zi 4) (zi 7) (zi 1) (zi 8) in
  assert (Z.equal r_bug (zi (-3)));
  (* 2. read_bit on uninitialized slice yields BitZeroOne, not BitZero *)
  let o_uninit = Check.api_ov_inject (zi 8) vou_uninit in
  assert (Check.api_ov_read_bit_upstream true o_uninit (zi 0) = B.BitZero);
  assert (Check.api_ov_read_bit true o_uninit (zi 0) = B.BitZeroOne);
  (* 3. signed cast over uninitialized 8->32 produces sound Top upper bits, not VBot *)
  (match Check.api_ov_signed_default_upstream true (zi 24) (zi 8) o_uninit with
   | s :: _ -> assert (s.B.sl_val.B.vou_val = B.VBot)
   | [] -> assert false);
  (match Check.api_ov_cast true (zi 8) (zi 32) true o_uninit with
   | B.O o -> assert ((Check.api_ov_basic_find true (zi 8) (zi 24) o).B.vou_val <> B.VBot)
   | B.Top -> ());
  (* 4. BNot on float32 bits returns Some offsetmap instead of crashing (None) *)
  let f1 = match Check.api_ov_float32_bits_to_offsm (zi 0x3f800000) with B.O o -> o | B.Top -> assert false in
  assert (Check.api_ov_bnot_float_upstream true f1 = None);
  let _ = Check.api_ov_bnot f1 in
  (* 5. bitwise merge on mismatched sizes returns None cleanly instead of invalid map *)
  let o8 = Check.api_ov_inject (zi 8) (vou_const 1) in
  let o16 = Check.api_ov_inject (zi 16) (vou_const 1) in
  assert (Check.api_ov_bitwise_or true o8 o16 = None);
  (* 6. domain store with STop falls back safely to sound weak/top write instead of None crash *)
  let st_init = Check.api_bw_store env true true
    { B.loc_addr = B.ABMap [(zi 1, single 0)]; loc_size = B.SValue (zi 32) }
    (B.O (Check.api_ov_inject (zi 32) (vou_const 7))) Check.api_bw_empty in
  let loc_stop = { B.loc_addr = B.ABMap [(zi 1, single 0)]; loc_size = B.STop } in
  assert (Check.api_bw_store_top_size_upstream env true true loc_stop B.Top st_init = None);
  assert (Check.api_bw_store env true true loc_stop B.Top st_init <> B.BWBottom);
  (* 7. shift strengthens cval while upstream leaves it unreduced *)
  let p_val = { B.pv_cval = B.CVMap [(B.base_null, B.ISet [zi 3])]; pv_offsm = B.O (Check.api_ov_inject (zi 32) (vou_const 3)) } in
  let p_sh = { B.pv_cval = B.CVMap [(B.base_null, B.ISet [zi 4])]; pv_offsm = B.O (Check.api_ov_inject (zi 32) (vou_const 4)) } in
  let top_cval = B.CVTop (B.BSTop, Z.zero) in
  let st32 = B.STInt (zi 32, false) in
  assert ((Check.api_ov_reduced_shift_upstream true st32 B.BwShiftlt p_val p_sh top_cval).pv_cval = top_cval);
  assert ((Check.api_ov_reduced_binop true st32 B.BwShiftlt p_val p_sh top_cval).pv_cval <> top_cval);
  (* 8. store with size 0 on garbled dst leaves state unchanged instead of Top *)
  let loc_s0_garb = { B.loc_addr = B.ABTop (B.BSFin [zi 1], Z.zero); loc_size = B.SValue Z.zero } in
  assert (Check.api_bw_store_size0_garbled_upstream env true true loc_s0_garb B.Top st_init = B.BWBottom);
  assert (Check.api_bw_store env true true loc_s0_garb B.Top st_init = st_init);
  (* 8b. parametric hash-consed Patricia-tree ops (bw_join_hc / bw_is_included_hc / bw_overwrite_hc) *)
  let st_j = B.bw_join_hc (fun t -> t) ( == ) ( == ) env st_init st_init in
  assert (B.bw_is_included_hc ( == ) ( == ) env st_init st_j);
  assert (B.bw_is_included_hc ( == ) ( == ) env st_j st_init);
  let ks = B.ps_add (zi 1) B.ps_empty in
  let st_f = B.bw_filter_shape_hc (fun t -> t) ks st_init in
  let st_ov = B.bw_overwrite_hc (fun t -> t) ( == ) ks st_init st_f in
  assert (B.bw_is_included_hc ( == ) ( == ) env st_ov st_init);
  (* 9. 8-bit cast preserves bit 1 of 2 while 1-bit truncation drops it (C _Bool guard) *)
  let o_two = Check.api_ov_inject (zi 32) (vou_const 2) in
  (match Check.api_ov_bool_cast_fixed true (zi 32) (zi 8) false o_two with
   | B.O o_res ->
       assert (Check.api_ov_read_bit true o_res Z.zero = B.BitZero);
       assert (Check.api_ov_read_bit true o_res (zi 1) = B.BitOne)
   | B.Top -> assert false);
  (match Check.api_ov_bool_cast_fixed true (zi 32) (zi 1) false o_two with
   | B.O o_1 -> assert (Check.api_ov_read_bit true o_1 Z.zero = B.BitZero)
   | B.Top -> assert false);

  (* 10. equal-value shortcuts: a test that holds answers the first value, otherwise join and narrow *)
  let oa = B.O o8 and ob = B.O o16 in
  assert (Check.api_ov_join_fast (fun _ _ -> true) oa ob = oa);
  assert (Check.api_ov_join_fast (fun _ _ -> false) oa ob = Check.api_ov_join oa ob);
  assert (Check.api_ov_narrow_fast (fun _ _ -> true) true oa ob = B.Value oa);
  assert (Check.api_ov_narrow_fast (fun _ _ -> false) true oa ob = Check.api_ov_narrow true oa ob);

  ignore Core_check.api_bw_empty;
  let n = Z.to_int Check.api_exported_ops in
  assert (n = __API_VALS__ - 1);
  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  Printf.printf "FRAMA_C_FACING_OPS=%d\n" __CORE_VALS__;
  print_endline "OCaml BITWISE_OFFSM_CORE and BITWISE_OFFSM_DIFF signatures + witness smoke checks passed."
"""

VAL = r"^\s*val\s+([a-z_][A-Za-z0-9_']*)\s*:"
sig_names = re.findall(r"^\s*val\s+(api_\w+)\s*:", SIGNATURE, re.M)
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
api_v = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
def_names = re.findall(r"^Definition\s+(api_[A-Za-z0-9_']+)", api_v, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in BITWISE_OFFSM_DIFF")
if len(set(mli_names)) != len(mli_names):
    sys.exit("ERROR: duplicate api_* value in the extracted interface of bitwise_offsm_diff_rocq")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: BITWISE_OFFSM_DIFF drifted from the extracted interface of bitwise_offsm_diff_rocq: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
if set(def_names) != set(sig_names) or len(def_names) != len(sig_names):
    sys.exit(
        "ERROR: the api_* definitions of BitwiseOffsmApi.v differ from BITWISE_OFFSM_DIFF: "
        f"{sorted(set(def_names) ^ set(sig_names))}"
    )

# Every root of ExtractDiff.v is a value of the diff module (extraction keeps the last component
# of a qualified name).
parity = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))
diff_vals = set(re.findall(VAL, mli, re.M))
absent = sorted(r for r in parity["diff_roots"] if r.rsplit(".", 1)[-1] not in diff_vals)
if absent:
    sys.exit(f"ERROR: the extracted bitwise_offsm_diff_rocq.mli does not declare the roots {absent}")

# BITWISE_OFFSM_CORE names exactly the roots of Extract.v, and the core interface declares each of them.
core_names = re.findall(VAL, CORE_SIGNATURE, re.M)
expected = [r.rsplit(".", 1)[-1] for r in parity["core_roots"]]
if sorted(core_names) != sorted(expected) or len(set(core_names)) != len(core_names):
    sys.exit(
        "ERROR: BITWISE_OFFSM_CORE and the roots of Extract.v differ: "
        f"{sorted(set(core_names) ^ set(expected))}"
    )
core_mli = pathlib.Path(sys.argv[4]).read_text(encoding="utf-8")
absent = sorted(set(core_names) - set(re.findall(VAL, core_mli, re.M)))
if absent:
    sys.exit(f"ERROR: the extracted bitwise_offsm_rocq.mli does not declare {absent}")

code = (
    "module B = Bitwise_offsm_diff_rocq" + chr(10) + chr(10) + SIGNATURE + CORE_SIGNATURE
    + SMOKE.replace("__API_VALS__", str(len(sig_names))).replace("__CORE_VALS__", str(len(core_names)))
)
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  BITWISE_OFFSM_DIFF declares {len(sig_names)} api_* values (= BitwiseOffsmApi.v = "
      f"bitwise_offsm_diff_rocq.mli); the {len(parity['diff_roots'])} roots of ExtractDiff.v are values of "
      f"bitwise_offsm_diff_rocq; BITWISE_OFFSM_CORE declares the {len(core_names)} roots of Extract.v.")
PY

(
  cd "$TMP_COMPILE"
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml bitwise_offsm_rocq.mli bitwise_offsm_rocq.ml \
    bitwise_offsm_diff_rocq.mli bitwise_offsm_diff_rocq.ml sig_check.ml -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

echo "[6/6] Writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$SIG_OUT" "$EXTRACT_JSON" "$PARITY_JSON" \
  "${ROCQ_FILES[@]}" <<'PY'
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
extract_sha = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))
parity = json.loads(pathlib.Path(sys.argv[6]).read_text(encoding="utf-8"))
rocq_files = sys.argv[7:]

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m or "smoke checks passed" not in sig_out:
    sys.exit("ERROR: sig_check did not report api_exported_ops and a passed smoke test")
# api_exported_ops counts the api_* roots of ExtractDiff.v other than itself. The exported
# operations are all the roots of ExtractDiff.v, which name every root of Extract.v (gate 4):
# tools/ledger counts the distinct roots of every Extraction command.
api_exported = int(m.group(1))
if api_exported != parity["diff_api_operations"] - 1:
    sys.exit(f"ERROR: api_exported_ops is {api_exported}, ExtractDiff.v has "
             f"{parity['diff_api_operations']} BitwiseOffsmApi roots (api_exported_ops included)")
exported_ops = parity["diff_operations"]
fm = re.search(r"^FRAMA_C_FACING_OPS=(\d+)$", sig_out, re.M)
if not fm or int(fm.group(1)) != parity["core_operations"]:
    sys.exit("ERROR: sig_check did not check the roots of Extract.v against BITWISE_OFFSM_CORE")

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
    "extracted/bitwise_offsm_rocq.ml",
    "extracted/bitwise_offsm_rocq.mli",
    "extracted/bitwise_offsm_diff_rocq.ml",
    "extracted/bitwise_offsm_diff_rocq.mli",
]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())

nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witness_ids = re.findall(r"WITNESS\s+(bug_[A-Za-z0-9_]+)\s+diff=([^\s*]+)", nw_raw)
ids = [w[0] for w in witness_ids]
if not ids or len(set(ids)) != len(ids):
    sys.exit(f"ERROR: missing or duplicate WITNESS ids in NegativeWitnesses.v: {ids}")
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", stripped["NegativeWitnesses.v"], re.M)

def owner_by_tokens(stem_tokens):
    best = None
    best_score = -1
    for bid in ids:
        bid_tokens = set(bid.split("_"))
        if not stem_tokens.issubset(bid_tokens):
            continue
        score = len(stem_tokens & bid_tokens) * 100 - len(bid_tokens)
        if score > best_score:
            best_score = score
            best = bid
    return best

details = {bid: {"diff_report_id": diff, "refutations": [], "fixed_theorems": []}
           for bid, diff in witness_ids}
for t in nw_thms:
    if t.startswith("refute_buggy_"):
        stem = t[len("refute_buggy_"):]
        bid = owner_by_tokens(set(stem.split("_")))
        if bid is None:
            sys.exit(f"ERROR: refutation {t} matches no WITNESS id")
        details[bid]["refutations"].append(t)
    elif t.startswith("fixed_") and t.endswith("_satisfies_spec"):
        stem = t[len("fixed_"):-len("_satisfies_spec")]
        bid = owner_by_tokens(set(stem.split("_")))
        if bid is None:
            sys.exit(f"ERROR: fixed theorem {t} matches no WITNESS id")
        details[bid]["fixed_theorems"].append(t)
for bid, d in details.items():
    if not d["refutations"] or not d["fixed_theorems"]:
        sys.exit(f"ERROR: {bid} needs at least one refute_buggy_* and one fixed_*_satisfies_spec Theorem")

bridge = stripped["BitwiseCompCertBridge.v"]
statements = re.findall(r"^\s*Theorem\s+[A-Za-z0-9_']+\s*:(.*?)^\s*Proof\.", bridge, re.M | re.S)
mem_ops = sorted({op for st in statements for op in re.findall(r"\bMem\.([a-z_]+)\b", st)
                  if not op.startswith("mem_")})
endian_generic = any(re.search(r"\bforall\s+.*\b(big_endian|le\b)", st) for st in statements)
endiannesses = ["big_endian", "little_endian"] if endian_generic else ["compcert_archi"]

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
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "extraction_identical_to_committed": True,
    "extracted_sha256": extract_sha,
    "exported_operations_count": exported_ops,
    "api_exported_ops": api_exported,
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "stdlib_reals_only_count": assump["stdlib_reals_only_count"],
    "stdlib_reals_and_compcert_count": assump["stdlib_reals_and_compcert_count"],
    "allowed_stdlib_reals_axioms": assump["allowed_stdlib_reals_axioms"],
    "upstream_compcert_parameters": assump["upstream_compcert_parameters"],
    "allowed_reals_theorems": assump["allowed_reals_theorems"],
    "allowed_reals_compcert_theorems": assump["allowed_reals_compcert_theorems"],
    "class_counts_by_file": assump["class_counts_by_file"],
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
        "mode": "upstream_coq_compcert_3_18_bitwise_mem_clight",
        "upstream_reference": "coq-compcert 3.18 (Integers, Floats, Values, Memdata, Memory, Ctypes, Cop, ClightBigstep)",
        "operations_covered": ["Mem." + o for o in mem_ops],
        "endiannesses_covered": endiannesses,
        "bridge_theorem_count": theorems_by_file["BitwiseCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["BitwiseCompCertBridge.v"],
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
        "extracted/bitwise_offsm_rocq.ml",
        "extracted/bitwise_offsm_rocq.mli",
        "extracted/bitwise_offsm_diff_rocq.ml",
        "extracted/bitwise_offsm_diff_rocq.mli",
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
