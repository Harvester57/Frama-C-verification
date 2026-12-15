#!/usr/bin/env bash
# Differential probe: verified Model_core (Rocq extraction) vs live Frama-C
# 34.0~beta (Memory_zone, Locations, Addresses.Bits, Lmap_bitwise,
# Cvalue.Model), plus the C99 multi-object concrete oracle replayed on both.
# Runs inside framac-analysis:latest, offline. Writes DIFF_OUT (default
# diff/diff_report.json) and exits 1 when the report is not "passed".
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

ROCQ_ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
ROCQ_EXTRACTED_DIR="${MODEL_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
# The harness links model_diff_rocq (rocq/ExtractDiff.v): the operations Frama-C
# links (model_core_rocq, rocq/Extract.v) and those no Frama-C file calls, under
# the same directives.
ROCQ_ML="${ROCQ_EXTRACTED_DIR}/model_diff_rocq.ml"
ROCQ_MLI="${ROCQ_EXTRACTED_DIR}/model_diff_rocq.mli"
DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_model_oracle.c"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-150}"

for required in \
  "${ROCQ_ZARITH_SHIM_ML}" \
  "${ROCQ_ML}" \
  "${ROCQ_MLI}" \
  "${DIFF_PROBE_ML}" \
  "${C99_ORACLE_C}"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/model_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

echo "[diff] Building & running the C99 multi-object oracle (gcc + clang, -O2 and -O0)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt"
  done
done
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_gcc_O0.txt"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_clang_O2.txt"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_clang_O0.txt"
echo "[diff] C99 oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree bit-for-bit on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

# Every exported api_* value of the extraction (minus the count constant):
# the probe checks that it exercises exactly this list.
grep -oE '^val api_[A-Za-z0-9_]+' "${ROCQ_MLI}" | sed 's/^val //' \
  | grep -v '^api_exported_ops$' > "${BUILD_DIR}/api_ops.txt"
export DIFF_API_OPS_FILE="${BUILD_DIR}/api_ops.txt"
echo "[diff] Extraction exports $(wc -l < "${BUILD_DIR}/api_ops.txt") api_* operations."

cp "${ROCQ_ZARITH_SHIM_ML}" "${BUILD_DIR}/zarith_shim.ml"
cp "${ROCQ_ML}" "${BUILD_DIR}/model_core_rocq.ml"
cp "${ROCQ_MLI}" "${BUILD_DIR}/model_core_rocq.mli"
cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"

echo "[diff] Compiling the Model_core extraction and diff_probe.ml against OCaml $(ocamlopt -version)..."
PKGS="frama-c.kernel,zarith,unix"
ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/zarith_shim.ml"
ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/model_core_rocq.mli"
ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/model_core_rocq.ml"
ocamlfind ocamlopt -package "${PKGS}" -I "${BUILD_DIR}" -c "${BUILD_DIR}/diff_probe.ml"
ocamlfind ocamlopt -package "${PKGS}" -shared \
  "${BUILD_DIR}/zarith_shim.cmx" "${BUILD_DIR}/model_core_rocq.cmx" "${BUILD_DIR}/diff_probe.cmx" \
  -o "${BUILD_DIR}/diff_probe.cmxs"

printf 'int model_diff_dummy(void) { return 0; }\n' > "${BUILD_DIR}/dummy.c"

echo "[diff] Running differential probe inside Frama-C ($(frama-c -version))..."
mkdir -p "$(dirname "${OUT_FILE}")"
rc=0
frama-c -load-module "${BUILD_DIR}/diff_probe.cmxs" "${BUILD_DIR}/dummy.c" || rc=$?
echo "[diff] Report written to ${OUT_FILE} (probe exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
