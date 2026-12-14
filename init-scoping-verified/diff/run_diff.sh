#!/usr/bin/env bash
# 5-part differential probe for InitScoping_core:
#   Part A: Live Frama-C 34.0~beta Eva default mode (main entry) over the
#           38-program C99 oracle (4-way gcc/clang -O2/-O0 + ASan/UBSan)
#           plus 5 escaping-local dangling-pointer detection tests.
#   Part B: Live Frama-C 34.0~beta Eva -lib-entry mode (-eva-context-depth,
#           -eva-context-width, -eva-context-valid-pointers, const/volatile
#           globals, formal pointer arguments, aliasing/validity).
#   Part C: Live Frama-C 34.0~beta Eva Big-Endian (-machdep ppc_32) vs
#           Little-Endian (-machdep x86_64) layout checks + seeded C99 snippets.
#   Part D: Live defect reproducers (known_bugs) matching NegativeWitnesses.v.
#   Part E: Direct execution of extracted InitScoping_core OCaml against the
#           C99 oracle scenarios and every live defect reproducer.
#
# Runs offline inside framac-analysis:latest (--network=none).
# Writes DIFF_OUT (default diff/diff_report.json) and exits non-zero on failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

ROCQ_EXTRACTED_DIR="${INIT_SCOPING_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ROCQ_ML="${ROCQ_EXTRACTED_DIR}/init_scoping_core_rocq.ml"
ROCQ_MLI="${ROCQ_EXTRACTED_DIR}/init_scoping_core_rocq.mli"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
FLOAT_SHIM_ML="${ROOT_DIR}/rocq/float_shim.ml"
FLOAT_SHIM_C="${ROOT_DIR}/rocq/float_shim_stubs.c"
C99_ORACLE_C="${SCRIPT_DIR}/c99_init_scoping_oracle.c"
DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-60}"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 12 ]]; then JOBS=12; fi
ALLOW_NO_EXTRACTION="${DIFF_ALLOW_NO_EXTRACTION:-0}"

for required in "${C99_ORACLE_C}" "${DIFF_PROBE_ML}"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/init_scoping_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

cp "${C99_ORACLE_C}" "${BUILD_DIR}/c99_init_scoping_oracle.c"
cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
cd "${BUILD_DIR}"

HOOK_ML="${BUILD_DIR}/part_e_hook.ml"
PART_E_ML="${SCRIPT_DIR}/part_e_rocq.ml"
LINK_OBJS=()
EXTRA_CCLIB=()

if [[ -f "${ROCQ_ML}" && -f "${ROCQ_MLI}" && -f "${ZARITH_SHIM_ML}" && -f "${FLOAT_SHIM_ML}" && -f "${FLOAT_SHIM_C}" && -f "${PART_E_ML}" ]]; then
  echo "[diff] Part E: compiling extracted Init_scoping_core_rocq and shims against OCaml $(ocamlopt -version)..."
  cp "${ZARITH_SHIM_ML}" "${FLOAT_SHIM_ML}" "${FLOAT_SHIM_C}" "${BUILD_DIR}/"
  cp "${ROCQ_ML}" "${ROCQ_MLI}" "${BUILD_DIR}/"
  cp "${PART_E_ML}" "${HOOK_ML}"
  gcc -O2 -fPIC -frounding-math -Wall -Wextra -Werror -I "$(ocamlfind ocamlc -where)" \
    -c float_shim_stubs.c -o float_shim_stubs.o
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml
  ocamlfind ocamlopt -package zarith -c float_shim.ml
  ocamlfind ocamlopt -package zarith -c init_scoping_core_rocq.mli
  ocamlfind ocamlopt -package zarith -w -a -c init_scoping_core_rocq.ml
  LINK_OBJS=("zarith_shim.cmx" "float_shim.cmx" "init_scoping_core_rocq.cmx" "float_shim_stubs.o")
  EXTRA_CCLIB=("-cclib" "-lm")
  # Every api_* operation of the extraction (the count constant excluded): Part E must exercise exactly this list.
  grep -oE '^val api_[A-Za-z0-9_]+' init_scoping_core_rocq.mli | sed 's/^val //' > api_ops.txt
  export DIFF_API_OPS_FILE="${BUILD_DIR}/api_ops.txt"
  echo "[diff] Extraction exports $(wc -l < api_ops.txt) api_* operations."
elif [[ "${ALLOW_NO_EXTRACTION}" == "1" ]]; then
  echo "[diff] WARNING: extraction not present (DIFF_ALLOW_NO_EXTRACTION=1); running Parts A-D only."
  cat > "${HOOK_ML}" << 'EOF'
let run () =
  ({|{"enabled":false,"status":"extraction_not_present","init_scoping_core_sound":false}|}, true, [])
EOF
else
  echo "ERROR: extracted Init_scoping_core_rocq files or diff/part_e_rocq.ml missing (ROCQ dir: ${ROCQ_EXTRACTED_DIR})" >&2
  exit 2
fi
ocamlfind ocamlopt -package zarith,unix -w +a-4-9-26-27-32..42-44-45-69-70 -c part_e_hook.ml
ocamlfind ocamlopt -package zarith,unix -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml
ocamlfind ocamlopt -package zarith,unix -linkpkg \
  "${LINK_OBJS[@]}" part_e_hook.cmx diff_probe.cmx "${EXTRA_CCLIB[@]}" -o diff_probe

echo "[diff] Generating suites, seeded snippets (seed=${DIFF_SEED}, n=${DIFF_RANDOM_CASES}), and Eva jobs..."
export DIFF_ORACLE_C="c99_init_scoping_oracle.c"
./diff_probe gen

echo "[diff] Part A: building and running 4-way C99 oracle (gcc/clang x -O2/-O0 + ASan/UBSan)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror c99_init_scoping_oracle.c -o "c99_${cc}_${opt}"
    "./c99_${cc}_${opt}" > "c99_${cc}_${opt}.txt"
  done
done
cmp c99_gcc_O2.txt c99_gcc_O0.txt
cmp c99_gcc_O2.txt c99_clang_O2.txt
cmp c99_gcc_O2.txt c99_clang_O0.txt
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=all \
  c99_init_scoping_oracle.c -o c99_ubasan
UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=detect_leaks=0 ./c99_ubasan > c99_ubasan.txt
cmp c99_gcc_O2.txt c99_ubasan.txt
echo "[diff] C99 oracle: 4-way + ASan/UBSan agree byte-for-bit on $(wc -l < c99_gcc_O2.txt) lines."
export DIFF_ORACLE_TRUTH="c99_gcc_O2.txt"

echo "[diff] Part C: building and running 4-way seeded snippets (gcc/clang x -O2/-O0 + ASan/UBSan)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror snippets.c -o "snip_${cc}_${opt}"
    "./snip_${cc}_${opt}" > "snip_${cc}_${opt}.txt"
  done
done
cmp snip_gcc_O2.txt snip_gcc_O0.txt
cmp snip_gcc_O2.txt snip_clang_O2.txt
cmp snip_gcc_O2.txt snip_clang_O0.txt
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=all \
  snippets.c -o snip_ubasan
UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=detect_leaks=0 ./snip_ubasan > snip_ubasan.txt
cmp snip_gcc_O2.txt snip_ubasan.txt
echo "[diff] Snippets: 4-way + ASan/UBSan agree byte-for-bit on $(wc -l < snip_gcc_O2.txt) lines."
export DIFF_SNIPPET_TRUTH="snip_gcc_O2.txt"
export DIFF_SANITIZERS="ubsan+asan"

echo "[diff] Part D: verifying C99 concrete ground truth for direct-recursion reproducer (#66)..."
for cc in gcc clang; do
  "${cc}" -std=c99 -O2 -Wall -Wextra -Werror repro_bug_recursion_clob_base_rename_direct.c -o "repro66_${cc}"
  rc66=0; "./repro66_${cc}" || rc66=$?
  if [[ "${rc66}" -ne 2 ]]; then
    echo "ERROR: repro #66 expected concrete return 2 from ${cc}, got ${rc66}" >&2
    exit 2
  fi
done
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=all \
  repro_bug_recursion_clob_base_rename_direct.c -o repro66_san
rc66=0; UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=detect_leaks=0 ./repro66_san || rc66=$?
if [[ "${rc66}" -ne 2 ]]; then
  echo "ERROR: repro #66 sanitizer expected concrete return 2, got ${rc66}" >&2
  exit 2
fi
echo "[diff] Reproducer #66 concrete C99 ground truth verified: returns 2 (gcc/clang/ASan+UBSan clean)."

export DIFF_FRAMAC_VERSION="$(frama-c -version)"
N_JOBS="$(wc -l < eva_jobs.txt)"
echo "[diff] Running ${N_JOBS} live Frama-C Eva jobs (${DIFF_FRAMAC_VERSION}, ${JOBS} parallel jobs)..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < eva_jobs.txt

echo "[diff] Checking Parts A-E and writing ${OUT_FILE}..."
rm -f "${OUT_FILE}"
rc=0
./diff_probe check || rc=$?
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] ERROR: probe stopped before writing report (exit code ${rc})" >&2
  exit 2
fi
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
