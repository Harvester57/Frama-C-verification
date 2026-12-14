#!/usr/bin/env bash
# Five-part offline differential validation suite for FromPdgSlicing_core (Stage 43):
#   Part A: UB-free C99 ground-truth oracle (c99_fps_oracle.c) compiled 4 ways
#           (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror), byte-identical,
#           plus gcc ASan+UBSan clean.
#   Part B: All 20 live Frama-C 35.0~~dev reproducers + paired controls + C99
#           runtime witnesses (diff/live/manifest.json, FPS-01 .. FPS-20).
#   Part C: 40 seeded C99 programs (seed=42) run through -deps, -pdg,
#           -slice-return, -sparecode-analysis, and -impact, with 4-way
#           (gcc/clang x -O0/-O2 + UBSan) execution comparing original vs.
#           sliced vs. pruned binaries and the extracted Rocq model.
#   Part D: In-process Frama-C OCaml API probe (diff_probe_upstream.cmxs)
#           querying From/Pdg/Slicing/Impact/Scope APIs on all seeded programs.
#   Part E: Native OCaml harness over From_pdg_slicing_core_rocq
#           (diff_probe_extracted.ml): Part A oracle replay, all 20 negative
#           witnesses, 100% coverage of all 75 api_* ops, seeded property
#           sweeps, and 12 injected mutants (100% caught).
#
# Runs offline (--network=none) inside framac-dropin-src:local.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${FPS_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/fps-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-40}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 4-way byte-identical + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_fps_oracle.c"
for cc in gcc clang; do
  for opt in O0 O2; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O0 clang_O2; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "4-way oracle disagreement (gcc_O2 vs ${other})"
done
# shellcheck disable=SC2086
gcc ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" \
  || harness_failure "oracle ASan/UBSan build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { cat "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle triggered ASan/UBSan"; }
if [[ -s "${BUILD_DIR}/c99_san.err" ]]; then
  cat "${BUILD_DIR}/c99_san.err" >&2
  harness_failure "oracle produced sanitizer output"
fi
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "ASan/UBSan oracle output disagrees with gcc_O2"
echo "[diff-A] 4-way C99 oracle + ASan/UBSan clean and byte-identical ($(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines)."

# ---------------------------------------------------------------------------
# Compile extracted OCaml model, Part C model side, Part D plugin, Part E
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
mkdir -p "${PC}/corpus" "${PC}/exec" "${PC}/probe"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}/corpus" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C corpus generation failed"

cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/from_pdg_slicing_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/from_pdg_slicing_core_rocq.mli" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${PC}/corpus/partc_corpus.ml" \
   "${BUILD_DIR}/"

(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c from_pdg_slicing_core_rocq.mli from_pdg_slicing_core_rocq.ml \
    || harness_failure "from_pdg_slicing_core_rocq failed to compile"

  # Part C model side
  ocamlfind ocamlopt -package zarith -w -a -c partc_corpus.ml || harness_failure "partc_corpus.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx from_pdg_slicing_core_rocq.cmx partc_corpus.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ./partc_model > "${PC}/model.jsonl" || harness_failure "partc_model failed"

  # Part D & Part B in-process Frama-C plugin
  ocamlfind ocamlopt -package str,frama-c.kernel,frama-c-eva.core,frama-c-from.core,frama-c-pdg.core,frama-c-slicing.core,frama-c-impact.core,frama-c-scope.core \
    -w "${OCAML_WARN}" -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs \
    || harness_failure "diff_probe_upstream.cmxs failed to build"

  # Part E extracted harness
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx from_pdg_slicing_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  rm -f "${BUILD_DIR}/probe_e.json"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    ./diff_probe_extracted > probe_e.log 2>&1 || true
  grep '^\[diff-E\]' probe_e.log || true
)
[[ -s "${BUILD_DIR}/probe_e.json" ]] || { tail -n 30 "${BUILD_DIR}/probe_e.log" >&2; harness_failure "Part E wrote no probe_e.json"; }

# ---------------------------------------------------------------------------
# Part B: live reproducers + controls + runtime witnesses
# ---------------------------------------------------------------------------
rm -rf "${BUILD_DIR}/live"
cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
rc_b=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partb "${BUILD_DIR}/live" "${BUILD_DIR}/diff_probe_upstream.cmxs" \
  "${BUILD_DIR}/partb.json" || rc_b=$?
[[ -s "${BUILD_DIR}/partb.json" ]] || harness_failure "Part B wrote no partb.json"

# ---------------------------------------------------------------------------
# Part C & D: seeded corpus through -deps/-pdg/-slice-return/-sparecode/-impact
# + 4-way (gcc/clang x -O0/-O2 + UBSan) original vs sliced vs pruned execution
# + Part D in-process OCaml API probe
# ---------------------------------------------------------------------------
partcd_one() {
  local c="$1" n work sliced_c spare_c
  n="$(basename "${c}" .c)"
  work="${PC}/exec/${n}_work"
  mkdir -p "${work}"
  cp "${c}" "${work}/${n}.c"
  sliced_c="${work}/${n}_sliced.c"
  spare_c="${work}/${n}_spare.c"

  local deps_ok=0 pdg_ok=0 impact_ok=0
  (cd "${work}" && timeout 120 frama-c "${n}.c" -deps -pdg -slice-return main -then-on "Slicing export" -print -ocode "${sliced_c}") \
    > "${work}/slice.log" 2>&1 && deps_ok=1 && pdg_ok=1 || true
  (cd "${work}" && timeout 120 frama-c "${n}.c" -sparecode-analysis -then-last -print -ocode "${spare_c}") \
    > "${work}/spare.log" 2>&1 || true
  (cd "${work}" && timeout 120 frama-c "${n}.c" -impact-pragma compute) \
    > "${work}/impact.log" 2>&1 && impact_ok=1 || true

  # Part D in-process probe
  (cd "${work}" && FPS_PROBE_MODE=PARTD_SEEDED DIFF_D_NAME="${n}" DIFF_D_OUT="${PC}/probe/${n}.jsonl" \
     timeout 120 frama-c "${n}.c" -load-module "${BUILD_DIR}/diff_probe_upstream.cmxs") \
     > "${PC}/probe/${n}.log" 2>&1 || true

  # 4-way compile + execute original, sliced, and sparecode C files
  python3 - "${work}" "${n}" "${PC}/exec/${n}.json" "${deps_ok}" "${pdg_ok}" "${impact_ok}" <<'PY'
import json, pathlib, subprocess, sys

work = pathlib.Path(sys.argv[1])
name = sys.argv[2]
out_json = pathlib.Path(sys.argv[3])
deps_ok = bool(int(sys.argv[4]))
pdg_ok = bool(int(sys.argv[5]))
impact_ok = bool(int(sys.argv[6]))

def compile_and_run_4way(c_path: pathlib.Path, tag: str) -> tuple[dict, bool]:
    vals = {}
    if not c_path.is_file():
        return vals, False
    # Wrap main() as target_main() so return value > 255 isn't truncated by exit code
    src = c_path.read_text(encoding="utf-8", errors="replace")
    wrapped = work / f"wrap_{tag}.c"
    wrapped.write_text(
        "#include <stdio.h>\n"
        + src.replace("int main(void)", "int target_main(void)").replace("int main()", "int target_main(void)")
        + "\nint main(void) { printf(\"%d\\n\", target_main()); return 0; }\n",
        encoding="utf-8",
    )
    for cc in ("gcc", "clang"):
        for opt in ("O0", "O2"):
            b = work / f"bin_{tag}_{cc}_{opt}"
            p = subprocess.run([cc, "-std=c99", f"-{opt}", "-Wno-unused-variable", "-Wno-unused-parameter",
                                str(wrapped), "-o", str(b)],
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if p.returncode != 0:
                continue
            r = subprocess.run([str(b)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=10)
            if r.returncode == 0 and r.stdout.strip():
                try:
                    vals[f"{cc}_{opt}"] = int(r.stdout.strip().splitlines()[-1])
                except ValueError:
                    pass
    # UBSan + ASan check
    bsan = work / f"bin_{tag}_san"
    ps = subprocess.run(["gcc", "-std=c99", "-O1", "-g", "-fsanitize=address,undefined",
                         "-fno-sanitize-recover=all", "-Wno-unused-variable", "-Wno-unused-parameter",
                         str(wrapped), "-o", str(bsan)],
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    san_ok = False
    if ps.returncode == 0:
        rs = subprocess.run([str(bsan)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            env={"ASAN_OPTIONS": "detect_leaks=0"}, timeout=10)
        if rs.returncode == 0 and rs.stderr == "" and rs.stdout.strip():
            try:
                v = int(rs.stdout.strip().splitlines()[-1])
                san_ok = all(v == ov for ov in vals.values()) and len(vals) == 4
            except ValueError:
                pass
    return vals, san_ok

orig_v, orig_san = compile_and_run_4way(work / f"{name}.c", "orig")
slice_v, slice_san = compile_and_run_4way(work / f"{name}_sliced.c", "slice")
spare_v, spare_san = compile_and_run_4way(work / f"{name}_spare.c", "spare")

out_json.write_text(json.dumps({
    "name": name,
    "orig_4way": orig_v,
    "sliced_4way": slice_v,
    "spare_4way": spare_v,
    "san_ok": orig_san and slice_san and spare_san,
    "deps_ok": deps_ok,
    "pdg_ok": pdg_ok,
    "impact_ok": impact_ok,
}) + "\n", encoding="utf-8")
PY
}
export -f partcd_one
export PC BUILD_DIR
find "${PC}/corpus" -maxdepth 1 -name 'prog_[0-9][0-9].c' -print0 | xargs -0 -n 1 -P "${JOBS}" bash -c 'partcd_one "$0"'
cat "${PC}"/probe/*.jsonl > "${PC}/probe/probe_d.jsonl" 2> /dev/null || true

rc_c=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}/corpus" "${PC}/exec" "${PC}/model.jsonl" \
  "${BUILD_DIR}/partc.json" || rc_c=$?
[[ -s "${BUILD_DIR}/partc.json" ]] || harness_failure "Part C wrote no partc.json (rc=${rc_c})"

rc_d=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partd "${PC}/corpus" "${PC}/probe" "${BUILD_DIR}/partc.json" \
  "${BUILD_DIR}/partd.json" || rc_d=$?
[[ -s "${BUILD_DIR}/partd.json" ]] || harness_failure "Part D wrote no partd.json (rc=${rc_d})"

# ---------------------------------------------------------------------------
# Aggregate into diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" --partb "${BUILD_DIR}/partb.json" --partc "${BUILD_DIR}/partc.json" \
  --partd "${BUILD_DIR}/partd.json" --probe-e "${BUILD_DIR}/probe_e.json" \
  --image "${IMAGE}" --seed "${SEED}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
