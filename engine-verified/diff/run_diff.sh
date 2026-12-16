#!/usr/bin/env bash
# Differential probe: verified Engine_core (Rocq extraction) vs live Frama-C
# 34.0~beta Eva (Alarmset called directly, whole analyses run in-process),
# with real C executions as ground truth:
#   A. Alarmset API fuzzing against the extracted api_as_* operations;
#   B. the 92 programs of the C99 engine oracle (gcc + clang, -O2 and -O0);
#   C. seeded generated snippets (gcc + clang, -O2 and -O0, sanitizers).
# Runs inside framac-analysis:latest, offline. Writes DIFF_OUT (default
# diff/diff_report.json) and exits 1 when the report is not "passed".
#
# Environment: DIFF_SEED (42), DIFF_RANDOM_CASES (150; Part C generates four
# snippets per case), DIFF_OUT, ENGINE_EXTRACTED_DIR (rocq/extracted),
# DIFF_ENGINE_WFUEL (40), DIFF_ENGINE_NFUEL (2), DIFF_ENGINE_TIMEOUT (60 s per
# program), DIFF_KEEP_BUILD (set to keep the build directory and print it).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

ROCQ_ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
ROCQ_FLOAT_SHIM_ML="${ROOT_DIR}/rocq/float_shim.ml"
ROCQ_FLOAT_STUBS_C="${ROOT_DIR}/rocq/float_shim_stubs.c"
ROCQ_EXTRACTED_DIR="${ENGINE_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ROCQ_ML="${ROCQ_EXTRACTED_DIR}/engine_diff_rocq.ml"
ROCQ_MLI="${ROCQ_EXTRACTED_DIR}/engine_diff_rocq.mli"
DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_engine_oracle.c"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-150}"

for required in \
  "${ROCQ_ZARITH_SHIM_ML}" \
  "${ROCQ_FLOAT_SHIM_ML}" \
  "${ROCQ_FLOAT_STUBS_C}" \
  "${ROCQ_ML}" \
  "${ROCQ_MLI}" \
  "${DIFF_PROBE_ML}" \
  "${C99_ORACLE_C}"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/engine_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

echo "[diff] Building & running the C99 engine oracle (gcc + clang, -O2 and -O0)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" -lm
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt"
  done
done
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_gcc_O0.txt"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_clang_O2.txt"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_clang_O0.txt"
echo "[diff] C99 oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree bit-for-bit on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

cp "${ROCQ_ZARITH_SHIM_ML}" "${BUILD_DIR}/zarith_shim.ml"
cp "${ROCQ_FLOAT_SHIM_ML}" "${BUILD_DIR}/float_shim.ml"
cp "${ROCQ_FLOAT_STUBS_C}" "${BUILD_DIR}/float_shim_stubs.c"
cp "${ROCQ_ML}" "${BUILD_DIR}/engine_diff_rocq.ml"
cp "${ROCQ_MLI}" "${BUILD_DIR}/engine_diff_rocq.mli"
cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
cp "${C99_ORACLE_C}" "${BUILD_DIR}/c99_engine_oracle.c"

# Every frama-c run below uses the build directory as current directory and
# relative file names, so that no temporary path reaches the report.
cd "${BUILD_DIR}"
export DIFF_ORACLE_C="c99_engine_oracle.c"
export DIFF_GEN_DIR="."

echo "[diff] Compiling the Engine_core extraction and diff_probe.ml against OCaml $(ocamlopt -version)..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
gcc -O2 -fPIC -frounding-math -Wall -Wextra -Werror -I "$(ocamlfind ocamlc -where)" -c float_shim_stubs.c -o float_shim_stubs.o
ocamlfind ocamlopt -package zarith -c zarith_shim.ml
ocamlfind ocamlopt -package zarith -c float_shim.ml
ocamlfind ocamlopt -package zarith -c engine_diff_rocq.mli
ocamlfind ocamlopt -package zarith -w -a -c engine_diff_rocq.ml
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-40-41-42-44-45-70 -alert -deprecated -c diff_probe.ml
ocamlfind ocamlopt -package "${PKGS}" -shared \
  zarith_shim.cmx float_shim.cmx engine_diff_rocq.cmx diff_probe.cmx float_shim_stubs.o \
  -o diff_probe.cmxs

printf 'int engine_diff_dummy(void) { return 0; }\n' > dummy.c

echo "[diff] Generating the Eva harness of the oracle and the Part C snippets (seed ${DIFF_SEED})..."
DIFF_STAGE=gen frama-c -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c | grep '^\[diff\]' || true
test -s eva_harness.c
test -s snippets.c
test -s repro_stale_status.c

# Standalone command-line reproducer of the catalogued defect
# bug_stale_status_after_tuning_revert, its control (same file, no -eva-slevel
# round trip) and the concrete run; the probe reads the three outputs and the
# report fails when the defect no longer reproduces.
echo "[diff] Running the standalone reproducer of bug_stale_status_after_tuning_revert..."
frama-c -no-unicode -eva -main m1 repro_stale_status.c -then -eva-slevel 40 -then -eva-slevel 0 -then -main m2 -then -report \
  > repro_stale_status.txt 2>&1 || true
frama-c -no-unicode -eva -main m1 repro_stale_status.c -then -main m2 -then -report \
  > repro_stale_status_control.txt 2>&1 || true
gcc -std=c99 -O0 -DREPRO_CONCRETE repro_stale_status.c -o repro_stale_status_concrete
./repro_stale_status_concrete > repro_stale_status_concrete.txt

echo "[diff] Building & running the snippets (gcc + clang, -O2 and -O0, -ffp-contract=off)..."
SNIP_FLAGS="-std=gnu99 -DSNIP_CONCRETE -ffp-contract=off -w"
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" ${SNIP_FLAGS} "-${opt}" snippets.c -o "snip_${cc}_${opt}"
    "./snip_${cc}_${opt}" > "snip_${cc}_${opt}.txt"
  done
done
cmp snip_gcc_O2.txt snip_gcc_O0.txt
cmp snip_gcc_O2.txt snip_clang_O2.txt
cmp snip_gcc_O2.txt snip_clang_O0.txt
echo "[diff] Snippets: gcc (-O2/-O0) and clang (-O2/-O0) agree on $(wc -l < snip_gcc_O2.txt) runs."

# The concrete driver stops before every undefined behaviour it knows of; the
# sanitizers check that it knows all of them (any report aborts the run).
SANITIZERS="none"
clang ${SNIP_FLAGS} -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all snippets.c -o snip_ubasan
UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=detect_leaks=0 ./snip_ubasan > snip_ubasan.txt
cmp snip_gcc_O2.txt snip_ubasan.txt
SANITIZERS="ubsan+asan"
if clang ${SNIP_FLAGS} -O1 -g -fsanitize=memory -fno-sanitize-recover=all snippets.c -o snip_msan 2> msan_build.log; then
  ./snip_msan > snip_msan.txt
  cmp snip_gcc_O2.txt snip_msan.txt
  SANITIZERS="ubsan+asan+msan"
fi
echo "[diff] Snippets: sanitizer cross-check clean (${SANITIZERS})."
export DIFF_SANITIZERS="${SANITIZERS}"
export DIFF_SNIPPET_TRUTH="snip_gcc_O2.txt"

echo "[diff] Running differential probe inside Frama-C ($(frama-c -version))..."
# A report left by an earlier run must not survive a probe that stops early.
rm -f "${OUT_FILE}"
rc=0
# Alarm classes are set explicitly: the concrete snippet driver stops exactly
# on the undefined behaviours these options make Eva report.
DIFF_STAGE=run frama-c -no-unicode -kernel-verbose 0 -eva-verbose 0 \
  -warn-special-float none -warn-invalid-pointer \
  -warn-signed-overflow -no-warn-unsigned-overflow -no-warn-signed-downcast -no-warn-unsigned-downcast \
  -warn-left-shift-negative -no-warn-right-shift-negative \
  -eva-msg-key=-initial-state,-final-states,-summary -eva-no-show-progress \
  -load-module ./diff_probe.cmxs eva_harness.c snippets.c > frama_c_run.log 2> probe_stderr.log || rc=$?
grep '^\[diff\]' probe_stderr.log || true
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] probe stopped before writing a report (exit code ${rc}); last lines of its output:" >&2
  tail -n 30 probe_stderr.log >&2 || true
  tail -n 30 frama_c_run.log >&2 || true
  exit 2
fi
echo "[diff] Report written to ${OUT_FILE} (probe exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
