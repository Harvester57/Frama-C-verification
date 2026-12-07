#!/usr/bin/env bash
# Offline verification of numerors-verified (Rocq 9.2, Track B): the Frama-C
# 34.0~beta / master Eva Numerors domain (-eva-domains numerors):
# Field_interval over Rational (field_interval.ml, rational.ml), the IEEE754
# rounding-error semantics (IEEE754.ml, IEEE754_sig.ml), the Numerors value
# and domain (numerors/value.ml, numerors/domain.ml, Simple_memory), and the
# bridge to upstream CompCert 3.18 Floats / Flocq 4.2.2, composed on
# IvalVerified, FvalVerified, OffsetmapVerified, CvalueVerified and
# ModelVerified.  Six gates; any failure exits non-zero.  The source tree is
# only written in extracted/ (gate 4) and rocq_report.json (gate 6).
#
# Set EXPECT_COMMITTED_EXTRACTION=1 to fail when the fresh extraction differs
# byte for byte from the committed extracted/ files.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

IVAL_ROCQ_DIR="${IVAL_ROCQ_DIR:-../../ival-verified/rocq}"
FVAL_ROCQ_DIR="${FVAL_ROCQ_DIR:-../../fval-verified/rocq}"
OFFSETMAP_ROCQ_DIR="${OFFSETMAP_ROCQ_DIR:-../../offsetmap-verified/rocq}"
CVALUE_ROCQ_DIR="${CVALUE_ROCQ_DIR:-../../cvalue-verified/rocq}"
MODEL_ROCQ_DIR="${MODEL_ROCQ_DIR:-../../model-verified/rocq}"

for dep_dir in "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR"; do
  if [ ! -d "$dep_dir" ]; then
    echo "ERROR: Required sibling theory directory not found: $dep_dir" >&2
    exit 1
  fi
done

# The shims must be byte-identical to the fval-verified ones.
for shim in zarith_shim.ml float_shim.ml float_shim_stubs.c; do
  if ! cmp -s "$shim" "$FVAL_ROCQ_DIR/$shim"; then
    echo "ERROR: $shim differs from $FVAL_ROCQ_DIR/$shim" >&2
    exit 1
  fi
done

mkdir -p extracted

ROCQ_FILES=(
  NumScalar.v
  FieldInterval.v
  ErrorModel.v
  NumerorsValue.v
  NumerorsTransfer.v
  NumerorsDomain.v
  NumerorsCompCertBridge.v
  UpstreamModels.v
  NegativeWitnesses.v
  NumerorsApi.v
  Extract.v
)

WORK_DIR="$(mktemp -d)"
BUILD_DIR="$(mktemp -d)"
BUILD_LOG="$(mktemp)"
TMP_COMPILE="$(mktemp -d)"
HOLES_JSON="$(mktemp)"
ASSUMP_JSON="$(mktemp)"
EXTRACT_JSON="$(mktemp)"
SIG_OUT="$(mktemp)"
cleanup() {
  rm -rf "$WORK_DIR" "$BUILD_DIR" "$BUILD_LOG" "$TMP_COMPILE" "$HOLES_JSON" "$ASSUMP_JSON" "$EXTRACT_JSON" "$SIG_OUT"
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
    if len(raw.splitlines()) > 1500:
        hits.append(f"{fname}: more than 1,500 lines")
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
print(f"  Verified: 0 forbidden proof holes / declarations across {len(files)} .v files (ASCII, LF, no tabs, < 1,500 lines).")
PY

echo "[2/6] Running clean offline Rocq 9.2 + Flocq + CompCert 3.18 multi-theory build via dune..."
cp -f dune-project "$WORK_DIR/dune-project"
mkdir -p "$WORK_DIR/ival" "$WORK_DIR/fval" "$WORK_DIR/offsetmap" "$WORK_DIR/cvalue" "$WORK_DIR/model" "$WORK_DIR/numerors"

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
cp -f dune "${ROCQ_FILES[@]}" "$WORK_DIR/numerors/"

START_NS="$(date +%s%N)"
(
  cd "$WORK_DIR"
  dune build --build-dir "$BUILD_DIR"
) >"$BUILD_LOG" 2>&1 || {
  tail -n 60 "$BUILD_LOG"
  exit 1
}
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round(($END_NS - $START_NS) / 1e9, 3))")"
CACHE_FILES="$(find . .. "$IVAL_ROCQ_DIR" "$FVAL_ROCQ_DIR" "$OFFSETMAP_ROCQ_DIR" "$CVALUE_ROCQ_DIR" "$MODEL_ROCQ_DIR" \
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
    if fname == "Extract.v":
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

# Flocq-backed theorems: they reason on Stdlib real numbers (Flocq rounding,
# error bounds, Sterbenz, the sqrt monotonicity of FvalVerified) and may
# depend on the 4 standard Stdlib.Reals axioms above.  Every entry is
# justified in TCB_AUDIT.md; every other Theorem must be closed.
ALLOWED_REALS_THMS = set(
    pathlib.Path("reals_allowlist.txt").read_text(encoding="utf-8").split()
)
unknown_allow = sorted(ALLOWED_REALS_THMS - set(directives))
if unknown_allow:
    sys.exit(f"ERROR: allowlisted theorems without directive: {unknown_allow}")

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
closed_but_allowlisted = []
for thm, (kind, axioms) in zip(directives, blocks):
    if kind == "closed":
        closed_count += 1
        if thm in ALLOWED_REALS_THMS:
            closed_but_allowlisted.append(thm)
        continue
    if thm not in ALLOWED_REALS_THMS:
        non_closed.append((thm, axioms))
    bad = [a for a in axioms if a not in ALLOWED_REALS_AXIOMS]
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
if closed_but_allowlisted:
    sys.exit(f"ERROR: allowlisted theorems are closed (remove them from reals_allowlist.txt): {closed_but_allowlisted}")

summary = {
    "assumptions_checked": len(directives),
    "closed_under_global_context_count": closed_count,
    "stdlib_reals_only_count": reals_only_count,
    "stdlib_reals_only_theorems": sorted(ALLOWED_REALS_THMS),
    "allowed_stdlib_reals_axioms": sorted(ALLOWED_REALS_AXIOMS),
    "unexpected_axioms": [],
}
out_path.write_text(json.dumps(summary) + chr(10), encoding="utf-8", newline=chr(10))
print(
    f"  Verified {len(directives)}/{len(directives)} theorems (= every Theorem of every numerors file): "
    f"{closed_count} Closed under the global context, "
    f"{reals_only_count} Stdlib.Reals-only (4 standard axioms), 0 unexpected axioms."
)
PY

echo "[4/6] Copying extracted OCaml files and checking zero Obj.magic / assert false / == / mutable refs..."
EXTRACTED_ML="$(find "$BUILD_DIR/default" -name numerors_core_rocq.ml | head -n 1)"
if [ -z "$EXTRACTED_ML" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce numerors_core_rocq.ml/.mli"
  exit 1
fi
python3 - "$EXTRACTED_ML" "${EXTRACTED_ML%.ml}.mli" "$EXTRACT_JSON" <<'PY'
import json, os, pathlib, re, sys

identical = True
for src_s, dst_s in [
    (sys.argv[1], "extracted/numerors_core_rocq.ml"),
    (sys.argv[2], "extracted/numerors_core_rocq.mli"),
]:
    text = pathlib.Path(src_s).read_text(encoding="utf-8").replace(chr(13) + chr(10), chr(10))
    if "Obj.magic" in text:
        sys.exit(f"ERROR: Found Obj.magic in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: Found unreachable assert false in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: Found physical equality (==) in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: Found mutable state in {dst_s}")
    dst = pathlib.Path(dst_s)
    if dst.exists() and dst.read_text(encoding="utf-8") != text:
        identical = False
        if os.environ.get("EXPECT_COMMITTED_EXTRACTION") == "1":
            sys.exit(f"ERROR: fresh extraction differs from the committed {dst_s}")
    elif not dst.exists():
        identical = False
    dst.write_text(text, encoding="utf-8", newline=chr(10))
pathlib.Path(sys.argv[3]).write_text(json.dumps({"byte_identical": identical}) + chr(10),
                                    encoding="utf-8", newline=chr(10))
print("  Verified: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs in extracted/numerors_core_rocq.{ml,mli} (LF); "
      f"byte-identical to the committed extraction: {identical}.")
PY

echo "[5/6] Compiling C99 shim + Zarith/Float shims + extracted OCaml + NUMERORS_CORE signature & witness smoke tests..."
cp -f zarith_shim.ml float_shim.ml float_shim_stubs.c "$TMP_COMPILE/"
cp -f extracted/numerors_core_rocq.ml "$TMP_COMPILE/numerors_core_rocq.ml"
cp -f extracted/numerors_core_rocq.mli "$TMP_COMPILE/numerors_core_rocq.mli"
cp -f sig_check.ml "$TMP_COMPILE/sig_check_body.ml"

python3 - "$TMP_COMPILE/sig_check.ml" extracted/numerors_core_rocq.mli "$TMP_COMPILE/sig_check_body.ml" <<'PY'
import pathlib, re, sys

body = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8")
m = re.search(r"\(\* BEGIN SIGNATURE \*\)(.*?)\(\* END SIGNATURE \*\)", body, re.S)
if not m:
    sys.exit("ERROR: sig_check.ml has no BEGIN/END SIGNATURE block")
signature = m.group(1)
sig_names = re.findall(r"^\s*val\s+(api_\w+)\s*:", signature, re.M)
mli = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
mli_names = re.findall(r"^val\s+(api_\w+)\s*:", mli, re.M)
if len(set(sig_names)) != len(sig_names):
    sys.exit("ERROR: duplicate api_* value in NUMERORS_CORE")
if set(sig_names) != set(mli_names):
    sys.exit(
        "ERROR: NUMERORS_CORE drifted from the extracted interface: "
        f"missing {sorted(set(mli_names) - set(sig_names))}, "
        f"extra {sorted(set(sig_names) - set(mli_names))}"
    )
code = body.replace("__API_VALS__", str(len(sig_names)))
pathlib.Path(sys.argv[1]).write_text(code, encoding="utf-8", newline=chr(10))
print(f"  NUMERORS_CORE declares {len(sig_names)} api_* values (= extracted interface).")
PY

(
  cd "$TMP_COMPILE"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "$OCAML_INC" -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -linkpkg \
    zarith_shim.ml float_shim.ml numerors_core_rocq.mli numerors_core_rocq.ml sig_check.ml \
    float_shim_stubs.o -cclib -lm -o sig_check
  ./sig_check
) | tee "$SIG_OUT"

echo "[6/6] Writing rocq_report.json..."
python3 - "$BUILD_SECONDS" "$HOLES_JSON" "$ASSUMP_JSON" "$SIG_OUT" "$EXTRACT_JSON" "${ROCQ_FILES[@]}" <<'PY'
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
extract = json.loads(pathlib.Path(sys.argv[5]).read_text(encoding="utf-8"))
rocq_files = sys.argv[6:]

m = re.search(r"^API_EXPORTED_OPS=(\d+)$", sig_out, re.M)
if not m:
    sys.exit("ERROR: sig_check did not report api_exported_ops")
exported_ops = int(m.group(1))
smoke = re.findall(r"^SMOKE (\S+) ok$", sig_out, re.M)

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

ocaml_files = ["zarith_shim.ml", "float_shim.ml", "float_shim_stubs.c", "sig_check.ml",
               "extracted/numerors_core_rocq.ml", "extracted/numerors_core_rocq.mli"]
ocaml_loc = {f: len(pathlib.Path(f).read_text(encoding="utf-8").splitlines()) for f in ocaml_files}

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

total_theorems = sum(theorems_by_file.values())
total_lemmas = sum(lemmas_by_file.values())

nw_raw = pathlib.Path("NegativeWitnesses.v").read_text(encoding="utf-8")
witness_ids = re.findall(r"^\s*WITNESS\s+(bug_[A-Za-z0-9_]+)\s+issue=#(\d+)\s*$", nw_raw, re.M)
ids = [w[0] for w in witness_ids]
if not ids or len(set(ids)) != len(ids):
    sys.exit(f"ERROR: missing or duplicate WITNESS ids in NegativeWitnesses.v: {ids}")
nw_thms = re.findall(r"^\s*Theorem\s+([A-Za-z0-9_']+)", stripped["NegativeWitnesses.v"], re.M)

def owner(name, prefix, suffix):
    best = None
    for bid in ids:
        stem = prefix + bid[len("bug_"):]
        if name == stem + suffix or (name.startswith(stem + "_") and name.endswith(suffix)):
            if best is None or len(bid) > len(best):
                best = bid
    return best

details = {bid: {"github_issue": int(issue), "refutations": [], "fixed_theorems": []}
           for bid, issue in witness_ids}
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

bridge = stripped["NumerorsCompCertBridge.v"]
statements = re.findall(r"^\s*Theorem\s+[A-Za-z0-9_']+\s*:(.*?)^\s*Proof\.", bridge, re.M | re.S)
ops = sorted({op for st in statements for op in re.findall(r"\b(Float(?:32)?\.[a-z_]+|Int64\.[a-z_]+|V[a-z]+)\b", st)})

dune_text = pathlib.Path("dune").read_text(encoding="utf-8")
tm = re.search(r"\(theories\s+([^)]*)\)", dune_text)
theories = tm.group(1).split() if tm else []
siblings = [t for t in theories if t.endswith("Verified")]
externals = [t for t in theories if not t.endswith("Verified")]

report = {
    "track": "B",
    "tool": "rocq",
    "domain": "Numerors_core",
    "upstream_targets": [
        "Frama-C 34.0~beta (framac-analysis:latest)",
        "Frama-C master 438c6df4 (framac-master-audit:438c6df4)",
    ],
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_time_seconds": build_seconds,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": not assump["unexpected_axioms"],
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "shims_identical_to_fval": True,
    "extraction_byte_identical_to_committed": extract["byte_identical"],
    "exported_operations_count": exported_ops,
    "smoke_checks": smoke,
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "stdlib_reals_only_count": assump["stdlib_reals_only_count"],
    "stdlib_reals_only_theorems": assump["stdlib_reals_only_theorems"],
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
        "mode": "upstream_coq_compcert_3_18_floats_and_flocq_4_2_2_binary",
        "upstream_reference": "coq-compcert 3.18 (compcert.lib.Floats Float/Float32, compcert.lib.IEEE754_extra Bconv/BofZ, compcert.lib.Integers Int64) and coq-flocq 4.2.2 (IEEE754.Binary Bplus/Bminus/Bmult/Bdiv/Bsqrt _correct, Core round_N)",
        "operations_covered": ops,
        "bridge_theorem_count": theorems_by_file["NumerorsCompCertBridge.v"],
        "bridge_lemma_count": lemmas_by_file["NumerorsCompCertBridge.v"],
        "zero_custom_axioms": not assump["unexpected_axioms"],
    },
    "composition": {
        "sibling_theories": siblings,
        "external_libraries": externals,
    },
    "ocaml_compile_ok": True,
    "signature_check_ok": True,
    "extracted_files": [
        "extracted/numerors_core_rocq.ml",
        "extracted/numerors_core_rocq.mli",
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
print(json.dumps({k: report[k] for k in ("admitted_count", "theorem_count", "lemma_count",
                                         "assumptions_checked", "closed_under_global_context_count",
                                         "stdlib_reals_only_count", "exported_operations_count",
                                         "extraction_byte_identical_to_committed")}, indent=2))
PY
