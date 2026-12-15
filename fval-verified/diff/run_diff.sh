#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

ROCQ_ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
ROCQ_FLOAT_SHIM_ML="${ROOT_DIR}/rocq/float_shim.ml"
ROCQ_FLOAT_SHIM_C="${ROOT_DIR}/rocq/float_shim_stubs.c"
ROCQ_EXTRACTED_DIR="${ROOT_DIR}/rocq/extracted"
# The harness links fval_diff_rocq (rocq/ExtractDiff.v): the operations Frama-C links
# (fval_core_rocq, rocq/Extract.v) and those no Frama-C file calls, under the same directives.
ROCQ_ML="${ROCQ_EXTRACTED_DIR}/fval_diff_rocq.ml"
ROCQ_API_ML="${ROCQ_EXTRACTED_DIR}/fval_core_rocq_api.ml"
DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_float_oracle.c"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-150}"

for required in \
  "${ROCQ_ZARITH_SHIM_ML}" \
  "${ROCQ_FLOAT_SHIM_ML}" \
  "${ROCQ_FLOAT_SHIM_C}" \
  "${ROCQ_ML}" \
  "${DIFF_PROBE_ML}" \
  "${C99_ORACLE_C}"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/fval_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

echo "[diff] Building & running C99 IEEE-754 ground-truth oracle (gcc + clang, -O2 and -O0)..."
gcc -std=c99 -O2 -Wall -Wextra -Werror -frounding-math "${C99_ORACLE_C}" -lm -o "${BUILD_DIR}/c99_gcc_O2"
gcc -std=c99 -O0 -Wall -Wextra -Werror -frounding-math "${C99_ORACLE_C}" -lm -o "${BUILD_DIR}/c99_gcc_O0"
clang -std=c99 -O2 -Wall -Wextra -Werror "${C99_ORACLE_C}" -lm -o "${BUILD_DIR}/c99_clang_O2"
clang -std=c99 -O0 -Wall -Wextra -Werror "${C99_ORACLE_C}" -lm -o "${BUILD_DIR}/c99_clang_O0"

"${BUILD_DIR}/c99_gcc_O2" > "${BUILD_DIR}/c99_gcc_O2.txt"
"${BUILD_DIR}/c99_gcc_O0" > "${BUILD_DIR}/c99_gcc_O0.txt"
"${BUILD_DIR}/c99_clang_O2" > "${BUILD_DIR}/c99_clang_O2.txt"
"${BUILD_DIR}/c99_clang_O0" > "${BUILD_DIR}/c99_clang_O0.txt"

cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_gcc_O0.txt"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_clang_O2.txt"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_clang_O0.txt"
echo "[diff] C99 float oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree bit-for-bit on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") records."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

cp "${ROCQ_ZARITH_SHIM_ML}" "${BUILD_DIR}/zarith_shim.ml"
cp "${ROCQ_FLOAT_SHIM_ML}" "${BUILD_DIR}/float_shim.ml"
cp "${ROCQ_FLOAT_SHIM_C}" "${BUILD_DIR}/float_shim_stubs.c"
cp "${ROCQ_ML}" "${BUILD_DIR}/fval_diff_rocq.ml"
if [[ -f "${ROCQ_EXTRACTED_DIR}/fval_diff_rocq.mli" ]]; then
  cp "${ROCQ_EXTRACTED_DIR}/fval_diff_rocq.mli" "${BUILD_DIR}/fval_diff_rocq.mli"
fi
if [[ -f "${ROCQ_API_ML}" ]]; then
  cp "${ROCQ_API_ML}" "${BUILD_DIR}/fval_core_rocq_api.ml"
  if [[ -f "${ROCQ_EXTRACTED_DIR}/fval_core_rocq_api.mli" ]]; then
    cp "${ROCQ_EXTRACTED_DIR}/fval_core_rocq_api.mli" "${BUILD_DIR}/fval_core_rocq_api.mli"
  fi
  printf 'include Fval_core_rocq_api\n' > "${BUILD_DIR}/fval_entry.ml"
else
  printf 'include Fval_diff_rocq\n' > "${BUILD_DIR}/fval_entry.ml"
fi
cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"

echo "[diff] Compiling float_shim_stubs.c, Rocq extracted Fval_core, and diff_probe.ml against OCaml $(ocamlopt -version)..."

# 1. C99 fenv/math rounding shim (PIC for .cmxs shared plugin linking)
OCAML_INC="$(ocamlc -where)"
gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
  -I "${OCAML_INC}" -c "${BUILD_DIR}/float_shim_stubs.c" -o "${BUILD_DIR}/float_shim_stubs.o"

CMX_LIST=()

# 2. Zarith + Float shims
ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/zarith_shim.ml"
CMX_LIST+=("${BUILD_DIR}/zarith_shim.cmx")

ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/float_shim.ml"
CMX_LIST+=("${BUILD_DIR}/float_shim.cmx")

# 3. Rocq + Flocq extracted Fval_core
if [[ -f "${BUILD_DIR}/fval_diff_rocq.mli" ]]; then
  ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/fval_diff_rocq.mli"
fi
ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/fval_diff_rocq.ml"
CMX_LIST+=("${BUILD_DIR}/fval_diff_rocq.cmx")

if [[ -f "${BUILD_DIR}/fval_core_rocq_api.ml" ]]; then
  if [[ -f "${BUILD_DIR}/fval_core_rocq_api.mli" ]]; then
    ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/fval_core_rocq_api.mli"
  fi
  ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/fval_core_rocq_api.ml"
  CMX_LIST+=("${BUILD_DIR}/fval_core_rocq_api.cmx")
fi

ocamlfind ocamlopt -package zarith -I "${BUILD_DIR}" -c "${BUILD_DIR}/fval_entry.ml"
CMX_LIST+=("${BUILD_DIR}/fval_entry.cmx")

# 4. Differential probe against live Frama-C 34.0~beta kernel
ocamlfind ocamlopt -package frama-c.kernel,zarith,unix -I "${BUILD_DIR}" -c "${BUILD_DIR}/diff_probe.ml"
CMX_LIST+=("${BUILD_DIR}/diff_probe.cmx")

# 5. Link shared plugin with C stubs
ocamlfind ocamlopt -package frama-c.kernel,zarith,unix -shared \
  "${CMX_LIST[@]}" "${BUILD_DIR}/float_shim_stubs.o" -cclib -lm -o "${BUILD_DIR}/diff_probe.cmxs"

echo "[diff] Running differential probe inside Frama-C ($(frama-c -version))..."
mkdir -p "$(dirname "${OUT_FILE}")"
frama-c -no-autoload-plugins -load-module "${BUILD_DIR}/diff_probe.cmxs"
echo "[diff] Report written to ${OUT_FILE}"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
