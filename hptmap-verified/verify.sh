#!/usr/bin/env bash
# End-to-end strictly offline (--network=none, zero -v bind mounts) verification
# script for Stage A: Hptmap_core (hptmap-verified/).
#
# Uses docker create --network=none + docker cp + docker start -a + docker cp +
# docker rm -f, copying inputs into /tmp/work inside non-root opam images.
#
# Phase 1 (hptmap-rocq:local):
#   Gate 1: Rocq source hygiene (0 Admitted, 0 custom axioms, <=1500 LoC, LF/ASCII,
#           no caches/build outputs, zarith_shim.ml parity with fval-verified)
#   Gate 2: Clean offline Rocq 9.2 build via dune (timeout-guarded)
#   Gate 3: Strict Print Assumptions audit on every Theorem (100% Closed)
#   Gate 4: Extraction hygiene audit (0 Obj.magic / assert false / == / mutable refs,
#           byte-identical to rocq/extracted/hptmap_{core,diff}_rocq.{ml,mli});
#           Extract.v (what Frama-C links) and ExtractDiff.v (what the harness
#           links) state the same directives, and every definition of
#           hptmap_core_rocq.{ml,mli} appears verbatim in hptmap_diff_rocq.{ml,mli}
#   Gate 5: Native OCaml compilation of zarith_shim + both extractions + hc_hptmap
#   -> writes diff/rocq_report.json
#
# Phase 2 (framac-dropin-src:local):
#   Gate 6: Differential harness vs real Frama-C 35.0~~dev Hptmap/Hptset and
#           OCaml Map.Make(Z)/Set.Make(Z) (0 unexpected mismatches, 4/4 live
#           upstream defects HPT-01..HPT-04, HC canonicality, 8/8 mutants)
#           + scaling microbenchmark (N=64, 256, 1024, 4096, 1% delta join +
#           revert workload confirming O(changed) scaling)
#   -> writes diff/diff_report.json and diff/bench_report.json
set -euo pipefail

export MSYS_NO_PATHCONV=1
export MSYS2_ARG_CONV_EXCL="*"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_IMAGE="${HPTMAP_ROCQ_IMAGE:-hptmap-rocq:local}"
FRAMAC_IMAGE="${HPTMAP_FRAMAC_IMAGE:-framac-dropin-src:local}"
DIFF_SEED="${DIFF_SEED:-42}"
RUN_ID="$(date +%s)-$$"

to_docker_path() {
  local p="$1"
  if command -v cygpath >/dev/null 2>&1; then
    cygpath -w "$p"
  else
    printf '%s' "$p"
  fi
}

STAGE_DIR="$(mktemp -d)"
STAGE_DOCKER="$(to_docker_path "${STAGE_DIR}")"
DIFF_DOCKER="$(to_docker_path "${SCRIPT_DIR}/diff")"
CID_ROCQ="hptmap-verify-rocq-${RUN_ID}"
CID_DIFF="hptmap-verify-diff-${RUN_ID}"

cleanup() {
  docker rm -f "${CID_ROCQ}" >/dev/null 2>&1 || true
  docker rm -f "${CID_DIFF}" >/dev/null 2>&1 || true
  rm -rf "${STAGE_DIR}"
}
trap cleanup EXIT

for tool in docker; do
  if ! command -v "${tool}" >/dev/null 2>&1; then
    echo "ERROR: required host tool '${tool}' not found" >&2
    exit 1
  fi
done

mkdir -p "${STAGE_DIR}/rocq" "${STAGE_DIR}/diff"
cp -r "${SCRIPT_DIR}/rocq/." "${STAGE_DIR}/rocq/"
cp "${SCRIPT_DIR}/diff/hc_hptmap.mli" \
   "${SCRIPT_DIR}/diff/hc_hptmap.ml" \
   "${SCRIPT_DIR}/diff/diff_harness.ml" \
   "${SCRIPT_DIR}/diff/diff_prefix_checks.ml" \
   "${SCRIPT_DIR}/diff/bench_scaling.ml" \
   "${STAGE_DIR}/diff/"
if [ -f "${REPO_ROOT}/fval-verified/rocq/zarith_shim.ml" ]; then
  mkdir -p "${STAGE_DIR}/fval_ref"
  cp "${REPO_ROOT}/fval-verified/rocq/zarith_shim.ml" "${STAGE_DIR}/fval_ref/zarith_shim.ml"
fi

# ---------------------------------------------------------------------------
# Phase 1: Offline Rocq 9.2 verification, Print Assumptions, extraction audit
# ---------------------------------------------------------------------------
cat > "${STAGE_DIR}/run_phase1.sh" <<'EOF_PHASE1'
#!/usr/bin/env bash
set -euo pipefail

rm -rf /tmp/work
cp -r /tmp/src /tmp/work
cd /tmp/work/rocq

ROCQ_FILES=(
  HptKeyBits.v
  HptTree.v
  HptTreeOps.v
  HptCombine.v
  HptPredicates.v
  HptLattice.v
  HptSet.v
  NegativeWitnesses.v
  HptmapApi.v
  Extract.v
  ExtractDiff.v
)

echo "[1/6] Source hygiene: forbidden holes/axioms, ASCII/LF, <=1500 LoC, caches, zarith_shim parity..."
python3 - /tmp/work/holes.json /tmp/work/fval_ref "${ROCQ_FILES[@]}" <<'PY'
import hashlib, json, pathlib, re, sys

def strip_coq_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)

out_path = pathlib.Path(sys.argv[1])
fval_dir = pathlib.Path(sys.argv[2])
files = sys.argv[3:]

on_disk = sorted(p.name for p in pathlib.Path(".").glob("*.v"))
if sorted(files) != on_disk:
    sys.exit(f"ERROR: .v files on disk {on_disk} differ from audited list {sorted(files)}")

pat = re.compile(r"\b(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit)\b")
sec_pat = re.compile(r"\b(Variable|Variables|Hypothesis|Hypotheses|Context)\b")
sec_open = re.compile(r"^\s*Section\s+([A-Za-z0-9_']+)\s*\.")
sec_close = re.compile(r"^\s*End\s+([A-Za-z0-9_']+)\s*\.")

hits = []
admitted = 0
section_decls = 0
loc_by_file = {}
for fname in files:
    raw = pathlib.Path(fname).read_bytes()
    if b"\r" in raw:
        hits.append(f"{fname}: CR line ending")
    if b"\t" in raw:
        hits.append(f"{fname}: TAB character")
    if any(c > 127 for c in raw):
        hits.append(f"{fname}: non-ASCII byte")
    lines = raw.decode("utf-8", errors="replace").splitlines()
    loc_by_file[fname] = len(lines)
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
            hits.append(f"{fname}:{lineno}: forbidden {m.group(1)}: {line.strip()}")
        for m in sec_pat.finditer(line):
            if stack:
                section_decls += 1
            else:
                hits.append(f"{fname}:{lineno}: top-level {m.group(1)}: {line.strip()}")
    if stack:
        hits.append(f"{fname}: unclosed Section {stack}")

for p in pathlib.Path(".").rglob("*"):
    if p.name.endswith((".lia.cache", ".nia.cache", ".nra.cache")):
        hits.append(f"{p}: solver cache file")
    if p.name.endswith((".vo", ".vos", ".vok", ".glob", ".aux", ".cmi", ".cmx", ".cmo", ".o")) or p.name == "_build":
        hits.append(f"{p}: stray build output")

shim = pathlib.Path("zarith_shim.ml")
if not shim.is_file():
    hits.append("zarith_shim.ml is missing")
else:
    sraw = shim.read_bytes()
    if b"\r" in sraw or any(c > 127 for c in sraw):
        hits.append("zarith_shim.ml: CR or non-ASCII")
    stxt = sraw.decode("utf-8", errors="replace")
    if "Obj.magic" in stxt or "==" in stxt or re.search(r"\bref\b|:=|\bmutable\b", stxt):
        hits.append("zarith_shim.ml: impure construct detected")
    fval_shim = fval_dir / "zarith_shim.ml"
    shim_ref_checked = fval_shim.is_file()
    if shim_ref_checked and sraw != fval_shim.read_bytes():
        hits.append("zarith_shim.ml differs from fval-verified/rocq/zarith_shim.ml")
    shim_sha = hashlib.sha256(sraw).hexdigest()

if hits:
    print("ERROR: source hygiene failed:")
    for h in hits:
        print("  " + h)
    sys.exit(1)

out_path.write_text(json.dumps({
    "admitted_count": admitted,
    "section_scoped_declarations": section_decls,
    "files": len(files),
    "loc_by_file": loc_by_file,
    "shim_sha256": {"zarith_shim.ml": shim_sha},
    "shim_identical_to_fval": shim_ref_checked,
}) + "\n", encoding="utf-8", newline="\n")
print(f"  OK: 0 Admitted, 0 custom axioms across {len(files)} .v files ({sum(loc_by_file.values())} LoC), zarith_shim parity={shim_ref_checked}.")
PY

echo "[2/6] Clean offline Rocq 9.2 build via dune..."
BUILD_DIR="/tmp/work/build"
BUILD_LOG="/tmp/work/build.log"
STAGE_ROCQ="/tmp/work/rocq_stage"
mkdir -p "${STAGE_ROCQ}"
cp -f dune dune-project "${ROCQ_FILES[@]}" "${STAGE_ROCQ}/"

START_NS="$(date +%s%N)"
if ! (cd "${STAGE_ROCQ}" && timeout --kill-after=15 300 dune build -j 4 --build-dir "${BUILD_DIR}") >"${BUILD_LOG}" 2>&1; then
  tail -n 60 "${BUILD_LOG}" >&2
  exit 1
fi
END_NS="$(date +%s%N)"
BUILD_SECONDS="$(python3 -c "print(round((${END_NS} - ${START_NS}) / 1e9, 3))")"
echo "  OK: dune build succeeded in ${BUILD_SECONDS}s."

echo "[3/6] Print Assumptions audit (every Theorem must be Closed under the global context)..."
python3 - "${BUILD_LOG}" /tmp/work/assump.json "${ROCQ_FILES[@]}" <<'PY'
import json, pathlib, re, sys

def strip_coq_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)

log_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace").splitlines()
out_path = pathlib.Path(sys.argv[2])
rocq_files = sys.argv[3:]

extract_text = strip_coq_comments(pathlib.Path("Extract.v").read_text(encoding="utf-8"))
directives = re.findall(r"^Print Assumptions\s+([A-Za-z0-9_.']+)\.\s*$", extract_text, re.M)
if not directives:
    sys.exit("ERROR: no Print Assumptions directives in Extract.v")
if len(directives) != len(re.findall(r"\bPrint\s+Assumptions\b", extract_text)):
    sys.exit("ERROR: malformed Print Assumptions line in Extract.v")
if len(set(directives)) != len(directives):
    sys.exit("ERROR: duplicate Print Assumptions directives in Extract.v")

theorems = []
theorems_by_file = {}
lemmas_by_file = {}
for fname in rocq_files:
    text = strip_coq_comments(pathlib.Path(fname).read_text(encoding="utf-8"))
    thms = re.findall(r"^\s*(?:Theorem|Corollary)\s+([A-Za-z0-9_']+)", text, re.M)
    lems = re.findall(r"^\s*Lemma\s+([A-Za-z0-9_']+)", text, re.M)
    theorems_by_file[fname] = len(thms)
    lemmas_by_file[fname] = len(lems)
    if fname in ("Extract.v", "ExtractDiff.v"):
        if thms or lems:
            sys.exit(f"ERROR: {fname} must not state theorems or lemmas")
        continue
    mod = fname[:-2]
    theorems.extend(f"{mod}.{t}" for t in thms)

missing = sorted(set(theorems) - set(directives))
extra = sorted(set(directives) - set(theorems))
if missing or extra:
    sys.exit(f"ERROR: Print Assumptions mismatch: missing={missing}, extra={extra}")

blocks = []
i, n = 0, len(log_lines)
name_pat = re.compile(r"^([A-Za-z_][A-Za-z0-9_.']*)(\s*:.*)?$")
enders = ("File ", "Warning:", "Error:", "[", "(cd ", "Entering ", "Leaving ")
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
            if cur in ("Closed under the global context", "Axioms:") or cur.startswith(enders):
                break
            if cur == "" or cur[0].isspace():
                i += 1
                continue
            m = name_pat.match(cur)
            if not m:
                sys.exit(f"ERROR: unparsable Print Assumptions line: {cur!r}")
            axioms.append(m.group(1))
            i += 1
        blocks.append(axioms)
    else:
        i += 1

if len(blocks) != len(directives):
    sys.exit(f"ERROR: expected {len(directives)} Print Assumptions blocks, got {len(blocks)}")

non_closed = [(d, axs) for d, axs in zip(directives, blocks) if axs]
if non_closed:
    sys.exit(f"ERROR: unexpected axioms in Print Assumptions: {non_closed[:5]}")

out_path.write_text(json.dumps({
    "assumptions_checked": len(directives),
    "closed_under_global_context_count": len(directives),
    "unexpected_axioms": [],
    "theorem_count": sum(theorems_by_file.values()),
    "lemma_count": sum(lemmas_by_file.values()),
    "total_proved_statements": sum(theorems_by_file.values()) + sum(lemmas_by_file.values()),
    "theorems_by_file": theorems_by_file,
    "lemmas_by_file": lemmas_by_file,
    "closed_theorems": directives,
}) + "\n", encoding="utf-8", newline="\n")
print(f"  OK: {len(directives)}/{len(directives)} theorems Closed under the global context (0 unexpected axioms).")
PY

echo "[4/6] Fresh extraction hygiene audit & committed parity check..."
EXTRACTED_ML="$(find "${BUILD_DIR}/default" -name hptmap_core_rocq.ml | head -n 1)"
DIFF_ML="$(find "${BUILD_DIR}/default" -name hptmap_diff_rocq.ml | head -n 1)"
if [ -z "${EXTRACTED_ML}" ] || [ ! -f "${EXTRACTED_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce hptmap_core_rocq.{ml,mli}" >&2
  exit 1
fi
if [ -z "${DIFF_ML}" ] || [ ! -f "${DIFF_ML%.ml}.mli" ]; then
  echo "ERROR: extraction did not produce hptmap_diff_rocq.{ml,mli}" >&2
  exit 1
fi
python3 - /tmp/work/extract.json "${EXTRACTED_ML}" "${EXTRACTED_ML%.ml}.mli" "${DIFF_ML}" "${DIFF_ML%.ml}.mli" <<'PY'
import hashlib, json, pathlib, re, sys

sha = {}
loc = {}
for src_s, dst_s in [
    (sys.argv[2], "extracted/hptmap_core_rocq.ml"),
    (sys.argv[3], "extracted/hptmap_core_rocq.mli"),
    (sys.argv[4], "extracted/hptmap_diff_rocq.ml"),
    (sys.argv[5], "extracted/hptmap_diff_rocq.mli"),
]:
    fresh = pathlib.Path(src_s).read_bytes()
    dst = pathlib.Path(dst_s)
    if not dst.is_file():
        sys.exit(f"ERROR: missing committed {dst_s}")
    committed = dst.read_bytes()
    if b"\r" in fresh or b"\r" in committed:
        sys.exit(f"ERROR: CR byte in {dst_s}")
    if any(c > 127 for c in fresh):
        sys.exit(f"ERROR: non-ASCII byte in {dst_s}")
    if fresh != committed:
        sys.exit(f"ERROR: fresh extraction differs from committed {dst_s} ({len(fresh)} vs {len(committed)} bytes)")
    text = fresh.decode("utf-8")
    for bad in ("Obj.magic", "Rdefinitions", "Classical"):
        if bad in text:
            sys.exit(f"ERROR: {bad} found in {dst_s}")
    if dst_s.endswith(".ml"):
        if "assert false" in text:
            sys.exit(f"ERROR: assert false found in {dst_s}")
        if "==" in text:
            sys.exit(f"ERROR: physical equality (==) found in {dst_s}")
        if re.search(r"\bref\b|:=|\bmutable\b", text):
            sys.exit(f"ERROR: mutable state found in {dst_s}")
    sha[dst_s] = hashlib.sha256(fresh).hexdigest()
    loc[dst_s] = len(text.splitlines())

extras = sorted(p.name for p in pathlib.Path("extracted").iterdir()
                if p.name not in ("hptmap_core_rocq.ml", "hptmap_core_rocq.mli",
                                  "hptmap_diff_rocq.ml", "hptmap_diff_rocq.mli"))
if extras:
    sys.exit(f"ERROR: unexpected files in extracted/: {extras}")

def strip_coq_comments(text: str) -> str:
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if i + 1 < n and text[i] == "(" and text[i + 1] == "*":
            depth += 1
            i += 2
        elif i + 1 < n and text[i] == "*" and text[i + 1] == ")" and depth > 0:
            depth -= 1
            i += 2
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)

# The harness links hptmap_diff_rocq, Frama-C links hptmap_core_rocq: both come from
# the same directives, and every definition Frama-C links is one the harness runs.
def directives(name: str) -> list[str]:
    text = strip_coq_comments(pathlib.Path(name).read_text(encoding="utf-8"))
    sentences = [" ".join(s.split()) for s in re.split(r"\.\s*\n", text)]
    return [s for s in sentences if s.startswith(("Extract ", "Extraction Language", "Extraction Blacklist"))]

core_directives = directives("Extract.v")
if not core_directives or core_directives != directives("ExtractDiff.v"):
    sys.exit("ERROR: Extract.v and ExtractDiff.v state different extraction directives")

def blocks(text: str) -> list[str]:
    return [b.strip("\n") for b in text.split("\n\n") if b.strip()]

shared = {}
for ext in ("ml", "mli"):
    core = blocks(pathlib.Path(f"extracted/hptmap_core_rocq.{ext}").read_text(encoding="utf-8"))
    diff = set(blocks(pathlib.Path(f"extracted/hptmap_diff_rocq.{ext}").read_text(encoding="utf-8")))
    missing = [b.splitlines()[0] for b in core if b not in diff]
    if missing:
        sys.exit(f"ERROR: {len(missing)} blocks of hptmap_core_rocq.{ext} are not in hptmap_diff_rocq.{ext}: {missing[:3]}")
    shared[ext] = len(core)

pathlib.Path(sys.argv[1]).write_text(
    json.dumps({"sha256": sha, "loc": loc, "directives": len(core_directives),
                "core_blocks_in_diff_module": shared}) + "\n",
    encoding="utf-8", newline="\n",
)
print("  OK: 0 Obj.magic, 0 assert false, 0 ==, 0 mutable refs, byte-identical to committed extracted/.")
print(f"  OK: {len(core_directives)} identical directives in Extract.v and ExtractDiff.v; "
      f"{shared['ml']} .ml and {shared['mli']} .mli blocks of hptmap_core_rocq found verbatim in hptmap_diff_rocq.")
PY

echo "[5/6] Native OCaml compilation of zarith_shim + extracted Hptmap_core + hc_hptmap..."
COMP_DIR="/tmp/work/compile_check"
mkdir -p "${COMP_DIR}"
cp -f zarith_shim.ml extracted/hptmap_core_rocq.mli extracted/hptmap_core_rocq.ml \
      extracted/hptmap_diff_rocq.mli extracted/hptmap_diff_rocq.ml \
      /tmp/work/diff/hc_hptmap.mli /tmp/work/diff/hc_hptmap.ml "${COMP_DIR}/"
cat > "${COMP_DIR}/smoke.ml" <<'ML'
module Int_val : Hc_hptmap.VAL with type t = int = struct
  type t = int
  let equal = Int.equal
  let hash = Hashtbl.hash
  let compare = Int.compare
end
module H = Hc_hptmap.Make (Int_val)
let () =
  let t1 = H.of_list [ (Z.of_int (-5), 10); (Z.of_int 0, 20); (Z.of_int 7, 30) ] in
  let t2 = H.of_list [ (Z.of_int 7, 30); (Z.of_int 0, 20); (Z.of_int (-5), 10) ] in
  assert (t1 == t2);
  let t3 = H.replace (fun _ -> None) (Z.of_int 0) t1 in
  assert (H.cardinal t3 = 2);
  let s1 = Hc_hptmap.Set.of_list [ Z.of_int (-1); Z.of_int 42 ] in
  let s2 = Hc_hptmap.Set.of_list [ Z.of_int 42; Z.of_int (-1) ] in
  assert (s1 == s2);
  print_endline "OCAML_SMOKE_OK"
ML
(
  cd "${COMP_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml
  ocamlfind ocamlopt -package zarith -w -a -c hptmap_core_rocq.mli hptmap_core_rocq.ml
  ocamlfind ocamlopt -package zarith -w -a -c hptmap_diff_rocq.mli hptmap_diff_rocq.ml
  ocamlfind ocamlopt -package zarith -w +a-4-9-26-27-32..42-44-45-69-70 -c hc_hptmap.mli hc_hptmap.ml
  ocamlfind ocamlopt -package zarith -linkpkg zarith_shim.cmx hptmap_diff_rocq.cmx hc_hptmap.cmx smoke.ml -o smoke
  ./smoke
)

python3 - "${BUILD_SECONDS}" /tmp/work/holes.json /tmp/work/assump.json /tmp/work/extract.json /tmp/work/rocq_report.json <<'PY'
import json, pathlib, subprocess, sys

build_s = float(sys.argv[1])
holes = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
assump = json.loads(pathlib.Path(sys.argv[3]).read_text(encoding="utf-8"))
extract = json.loads(pathlib.Path(sys.argv[4]).read_text(encoding="utf-8"))
out_path = pathlib.Path(sys.argv[5])

rocq_ver = subprocess.check_output(["rocq", "-v"], text=True).splitlines()[0].strip()
ocaml_ver = subprocess.check_output(["ocamlopt", "-version"], text=True).strip()

report = {
    "stage": "Hptmap_core",
    "track": "B",
    "tool": "rocq",
    "status": "passed",
    "gates_passed": 5,
    "rocq_version": rocq_ver,
    "ocaml_version": ocaml_ver,
    "build_seconds": build_s,
    "admitted_count": holes["admitted_count"],
    "zero_custom_axioms": True,
    "zero_obj_magic": True,
    "zero_assert_false": True,
    "zero_physical_equality": True,
    "zero_mutable_refs": True,
    "zero_rdefinitions_extracted": True,
    "zero_classical_extracted": True,
    "extraction_identical_to_committed": True,
    "shim_identical_to_fval": holes["shim_identical_to_fval"],
    "shim_sha256": holes["shim_sha256"],
    "extracted_sha256": extract["sha256"],
    "extracted_loc": extract["loc"],
    "extraction_directives_identical": True,
    "extraction_directive_count": extract["directives"],
    "core_blocks_in_diff_module": extract["core_blocks_in_diff_module"],
    "rocq_file_count": holes["files"],
    "rocq_loc_by_file": holes["loc_by_file"],
    "rocq_total_loc": sum(holes["loc_by_file"].values()),
    "theorem_count": assump["theorem_count"],
    "lemma_count": assump["lemma_count"],
    "total_proved_statements": assump["total_proved_statements"],
    "assumptions_checked": assump["assumptions_checked"],
    "closed_under_global_context_count": assump["closed_under_global_context_count"],
    "unexpected_axioms": assump["unexpected_axioms"],
    "theorems_by_file": assump["theorems_by_file"],
    "lemmas_by_file": assump["lemmas_by_file"],
    "ocaml_compile_ok": True,
    "smoke_test_ok": True,
}
out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
print("  Wrote /tmp/work/rocq_report.json")
PY
EOF_PHASE1

echo "=== Phase 1: Offline Rocq 9.2 verification in ${ROCQ_IMAGE} (--network=none) ==="
docker create --network=none --name "${CID_ROCQ}" "${ROCQ_IMAGE}" \
  bash -lc "bash /tmp/src/run_phase1.sh" >/dev/null
docker cp "${STAGE_DOCKER}/." "${CID_ROCQ}:/tmp/src"
docker start -a "${CID_ROCQ}"
docker cp "${CID_ROCQ}:/tmp/work/rocq_report.json" "${DIFF_DOCKER}/rocq_report.json"
docker rm -f "${CID_ROCQ}" >/dev/null

# ---------------------------------------------------------------------------
# Phase 2: Offline Frama-C 35.0~~dev differential harness & microbenchmark
# ---------------------------------------------------------------------------
cat > "${STAGE_DIR}/run_phase2.sh" <<'EOF_PHASE2'
#!/usr/bin/env bash
set -euo pipefail

rm -rf /tmp/work
cp -r /tmp/src /tmp/work
WORK="/tmp/work/build_diff"
mkdir -p "${WORK}"

cp /tmp/work/rocq/zarith_shim.ml \
   /tmp/work/rocq/extracted/hptmap_diff_rocq.mli \
   /tmp/work/rocq/extracted/hptmap_diff_rocq.ml \
   /tmp/work/diff/hc_hptmap.mli \
   /tmp/work/diff/hc_hptmap.ml \
   /tmp/work/diff/diff_harness.ml \
   /tmp/work/diff/diff_prefix_checks.ml \
   /tmp/work/diff/bench_scaling.ml \
   "${WORK}/"

OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

echo "[6/6] Compiling & running Frama-C 35.0~~dev differential harness and scaling microbenchmark..."
cd "${WORK}"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml
ocamlfind ocamlopt -package zarith -w -a -c hptmap_diff_rocq.mli hptmap_diff_rocq.ml
ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -c hc_hptmap.mli hc_hptmap.ml
ocamlfind ocamlopt -package frama-c.kernel,zarith -w "${OCAML_WARN}" -linkpkg \
  zarith_shim.cmx hptmap_diff_rocq.cmx hc_hptmap.cmx diff_harness.ml -o diff_harness
ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
  zarith_shim.cmx hptmap_diff_rocq.cmx diff_prefix_checks.ml -o diff_prefix_checks
ocamlfind ocamlopt -package unix,frama-c.kernel,zarith -w "${OCAML_WARN}" -linkpkg \
  zarith_shim.cmx hptmap_diff_rocq.cmx hc_hptmap.cmx bench_scaling.ml -o bench_scaling

DIFF_SEED="${DIFF_SEED:-42}" DIFF_REPORT_OUT="/tmp/work/diff_report.json" ./diff_harness
DIFF_SEED="${DIFF_SEED:-42}" ./diff_prefix_checks
BENCH_REPORT_OUT="/tmp/work/bench_report.json" ./bench_scaling
EOF_PHASE2

echo "=== Phase 2: Offline Frama-C diff & scaling benchmark in ${FRAMAC_IMAGE} (--network=none) ==="
docker create --network=none --name "${CID_DIFF}" -e "DIFF_SEED=${DIFF_SEED}" "${FRAMAC_IMAGE}" \
  bash -lc "bash /tmp/src/run_phase2.sh" >/dev/null
docker cp "${STAGE_DOCKER}/." "${CID_DIFF}:/tmp/src"
docker start -a "${CID_DIFF}"
docker cp "${CID_DIFF}:/tmp/work/diff_report.json" "${DIFF_DOCKER}/diff_report.json"
docker cp "${CID_DIFF}:/tmp/work/bench_report.json" "${DIFF_DOCKER}/bench_report.json"
docker rm -f "${CID_DIFF}" >/dev/null

echo "VERIFY PASSED: 6/6 offline gates passed (Rocq proofs, extraction, Frama-C diff, O(changed) benchmark)."
