#!/usr/bin/env bash
# Five-part differential validation and C99 oracle suite for KernelSpec_core:
#   Part A: UB-free C99 ground-truth oracle (c99_kernel_spec_oracle.c)
#           compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -ffp-contract=off
#           -frounding-math -Wall -Wextra -Werror), byte-identical output,
#           plus a gcc ASan+UBSan build with no report: %.12g literals of
#           binary64 / binary32 values against their exact %a form, C99
#           truncated vs floor remainders, ghost-erased vs ghost-instrumented
#           runs (legal ghost code agrees, builtin / asm writes differ).
#   Part B: every live defect reproducer and its control (diff/live/):
#           Frama-C output expectations, query-order probe dumps replayed on
#           the upstream model, gcc / clang runs and a gcc ASan+UBSan run as
#           concrete ground truth.
#   Part C: seeded C99+ACSL programs (seeded_programs.py): multi-emitter
#           consolidation (Eva + WP), ghost fragment programs, reduc
#           pipelines, prototype / asm contracts; live Frama-C against the
#           extracted upstream and verified models and gcc / clang runs.
#   Part D: OCaml probe loaded into live Frama-C (diff_probe_upstream.ml):
#           Property_status consolidation on random graphs in every query
#           order, Floating_point.pretty / Logic_const.treal literals,
#           Populate_spec / Asm_contracts clauses, ghost acceptance sweep,
#           structural signatures of the audited upstream sources.
#   Part E: native harness over the extracted Kernel_spec_core_rocq
#           (diff_probe_extracted.ml): oracle replay, all 34 exported
#           operations, property sweeps, intentional mutants; it also
#           evaluates the models on the live dumps of Parts B, C and D.
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev (Bromine)). Writes diff_report.json. Exit code: 0 passed,
# 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${KS_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/ks-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-4}"
if [[ "${JOBS}" -gt 4 ]]; then JOBS=4; fi
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-48}"
GRAPHS="${DIFF_GRAPHS:-60}"
GHOST_SWEEP="${DIFF_GHOST_SWEEP:-160}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
CFLAGS_STRICT="-std=c99 -ffp-contract=off -frounding-math -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3 sha256sum; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 4-way byte-identical + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_kernel_spec_oracle.c"
for cc in gcc clang; do
  for opt in O0 O2; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" -lm \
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
gcc ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" -lm \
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
# Build the live probe (Frama-C plug-in) and the native harness separately:
# the extracted code is never linked into the Frama-C process.
# ---------------------------------------------------------------------------
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/kernel_spec_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/kernel_spec_core_rocq.mli" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${SCRIPT_DIR}/probe_cases.c" \
   "${BUILD_DIR}/"
EXTRACTED_SHA="$(cd "${ROCQ_DIR}" && python3 -I -c 'import hashlib,json,sys;print(json.dumps({f: hashlib.sha256(open(f,"rb").read()).hexdigest() for f in sys.argv[1:]}))' \
  extracted/kernel_spec_core_rocq.ml extracted/kernel_spec_core_rocq.mli zarith_shim.ml)"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -shared -package frama-c.kernel -open Frama_c_kernel -w "${OCAML_WARN}" \
    diff_probe_upstream.ml -o diff_probe_upstream.cmxs > probe_build.log 2>&1 \
    || { tail -n 30 probe_build.log >&2; harness_failure "diff_probe_upstream.cmxs failed to build"; }
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c kernel_spec_core_rocq.mli kernel_spec_core_rocq.ml \
    || harness_failure "kernel_spec_core_rocq failed to compile"
  ocamlfind ocamlopt -package zarith,yojson -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx kernel_spec_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
)

# ---------------------------------------------------------------------------
# Parts B, C, D: live Frama-C (and gcc / clang) runs
# ---------------------------------------------------------------------------
CORPUS="${BUILD_DIR}/corpus"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${CORPUS}" --seed "${SEED}" --programs "${PROGRAMS}" \
  --graphs "${GRAPHS}" --ghost-sweep "${GHOST_SWEEP}" || harness_failure "seeded generation failed"
python3 -I "${SCRIPT_DIR}/diff_driver.py" live --build "${BUILD_DIR}" --live-dir "${SCRIPT_DIR}/live" \
  --corpus "${CORPUS}" --probe "${BUILD_DIR}/diff_probe_upstream.cmxs" --cases "${BUILD_DIR}/probe_cases.c" \
  --jobs "${JOBS}" || harness_failure "live runs failed"
[[ -s "${BUILD_DIR}/model_in.json" ]] || harness_failure "no model_in.json"

# ---------------------------------------------------------------------------
# Part E (and the model side of B, C, D): native harness
# ---------------------------------------------------------------------------
(
  cd "${BUILD_DIR}"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    DIFF_MODEL_IN="${BUILD_DIR}/model_in.json" DIFF_MODEL_OUT="${BUILD_DIR}/model_out.json" \
    timeout 1200 ./diff_probe_extracted > probe_e.log 2>&1 \
    || { tail -n 30 probe_e.log >&2; harness_failure "Part E harness failed"; }
  grep '^\[diff-E\]' probe_e.log | head -n 20 || true
)
[[ -s "${BUILD_DIR}/probe_e.json" ]] || harness_failure "Part E wrote no probe_e.json"
[[ -s "${BUILD_DIR}/model_out.json" ]] || harness_failure "Part E wrote no model_out.json"

# ---------------------------------------------------------------------------
# Comparison and diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" report --build "${BUILD_DIR}" --corpus "${CORPUS}" \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" --probe-e "${BUILD_DIR}/probe_e.json" \
  --model-out "${BUILD_DIR}/model_out.json" --seed "${SEED}" --jobs "${JOBS}" --image "${IMAGE}" \
  --extracted-sha "${EXTRACTED_SHA}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
if [[ "${rc}" -eq 0 ]]; then echo "[diff] status passed: 5/5 parts passed"; fi
exit "${rc}"
