#!/usr/bin/env bash
# Differential probe: verified RichEngine_core (Rocq extraction) against live
# Frama-C 34.0~beta Eva and against real C executions.
#   A. the programs of the C99 oracle (c99_rich_engine_oracle.c, generated from
#      the ASTs of diff_probe.ml and checked byte-identical here), compiled by
#      gcc and clang at -O2 and -O0 with -std=c99 -Wall -Wextra -Werror;
#   B. seeded generated snippets, same four compilers, plus UBSan + ASan and
#      MSan runs;
#   C. two Eva analyses per program: default domains, and
#      -eva-domains octagon -eva-octagon-through-calls;
#   D. Engine_core (the extraction of ../../engine-verified) on the programs
#      its AST can express, to measure the precision gains.
# Runs inside framac-analysis:latest, offline.  Writes DIFF_OUT (default
# diff/diff_report.json) and exits 1 when the report is not "passed".
#
# Environment: DIFF_SEED (42), DIFF_RANDOM_CASES (120), DIFF_OUT,
# RICH_ENGINE_EXTRACTED_DIR (rocq/extracted), ENGINE_EXTRACTED_DIR
# (../engine-verified/rocq/extracted), DIFF_RICH_ITER (60), DIFF_RICH_DELAY (12),
# DIFF_RICH_DEPTH (8), DIFF_JOBS (4), DIFF_KEEP_BUILD (keep the build directory).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

ROCQ_EXTRACTED_DIR="${RICH_ENGINE_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ENGINE_DIR="${ENGINE_EXTRACTED_DIR:-${ROOT_DIR}/../engine-verified/rocq/extracted}"
C99_ORACLE_C="${SCRIPT_DIR}/c99_rich_engine_oracle.c"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-120}"
JOBS="${DIFF_JOBS:-4}"

for required in \
  "${ROOT_DIR}/rocq/zarith_shim.ml" \
  "${ROOT_DIR}/rocq/float_shim.ml" \
  "${ROOT_DIR}/rocq/float_shim_stubs.c" \
  "${ROCQ_EXTRACTED_DIR}/rich_engine_core_rocq.ml" \
  "${ROCQ_EXTRACTED_DIR}/rich_engine_core_rocq.mli" \
  "${ENGINE_DIR}/engine_diff_rocq.ml" \
  "${ENGINE_DIR}/engine_diff_rocq.mli" \
  "${SCRIPT_DIR}/diff_probe.ml" \
  "${C99_ORACLE_C}"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/rich_engine_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

cp "${ROOT_DIR}/rocq/zarith_shim.ml" "${ROOT_DIR}/rocq/float_shim.ml" \
  "${ROOT_DIR}/rocq/float_shim_stubs.c" "${BUILD_DIR}/"
cp "${ROCQ_EXTRACTED_DIR}/rich_engine_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/rich_engine_core_rocq.mli" "${BUILD_DIR}/"
cp "${ENGINE_DIR}/engine_diff_rocq.ml" "${ENGINE_DIR}/engine_diff_rocq.mli" "${BUILD_DIR}/"
cp "${SCRIPT_DIR}/diff_probe.ml" "${BUILD_DIR}/"
cp "${C99_ORACLE_C}" "${BUILD_DIR}/committed_oracle.c"

# Every command below uses the build directory as current directory and
# relative file names, so that no temporary path reaches the report.
cd "${BUILD_DIR}"

echo "[diff] Compiling both extractions and diff_probe.ml against OCaml $(ocamlopt -version)..."
gcc -O2 -fPIC -frounding-math -Wall -Wextra -Werror -I "$(ocamlfind ocamlc -where)" \
  -c float_shim_stubs.c -o float_shim_stubs.o
ocamlfind ocamlopt -package zarith -c zarith_shim.ml
ocamlfind ocamlopt -package zarith -c float_shim.ml
ocamlfind ocamlopt -package zarith -c rich_engine_core_rocq.mli
ocamlfind ocamlopt -package zarith -w -a -c rich_engine_core_rocq.ml
ocamlfind ocamlopt -package zarith -c engine_diff_rocq.mli
ocamlfind ocamlopt -package zarith -w -a -c engine_diff_rocq.ml
ocamlfind ocamlopt -package zarith -w +a-4-9-40-41-42-44-45-70 -c diff_probe.ml
ocamlfind ocamlopt -package zarith -linkpkg \
  zarith_shim.cmx float_shim.cmx rich_engine_core_rocq.cmx engine_diff_rocq.cmx diff_probe.cmx \
  float_shim_stubs.o -cclib -lm -o diff_probe

echo "[diff] Generating the C99 oracle and the snippets (seed ${DIFF_SEED})..."
./diff_probe gen-oracle c99_rich_engine_oracle.c
./diff_probe gen-snippets snippets.c
if ! cmp c99_rich_engine_oracle.c committed_oracle.c; then
  echo "ERROR: diff/c99_rich_engine_oracle.c is not the oracle generated from diff_probe.ml" >&2
  exit 2
fi
N_ORACLE="$(./diff_probe count oracle)"
N_SNIP="$(./diff_probe count snip)"

echo "[diff] Building & running the C99 oracle (gcc + clang, -O2 and -O0)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror -ffp-contract=off c99_rich_engine_oracle.c \
      -o "c99_${cc}_${opt}" -lm
    "./c99_${cc}_${opt}" > "c99_${cc}_${opt}.txt"
  done
done
cmp c99_gcc_O2.txt c99_gcc_O0.txt
cmp c99_gcc_O2.txt c99_clang_O2.txt
cmp c99_gcc_O2.txt c99_clang_O0.txt
echo "[diff] C99 oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree bit-for-bit on $(wc -l < c99_gcc_O2.txt) runs of ${N_ORACLE} programs."
export DIFF_ORACLE_TRUTH="c99_gcc_O2.txt"

echo "[diff] Building & running the snippets (gcc + clang, -O2 and -O0)..."
SNIP_FLAGS="-std=c99 -ffp-contract=off -w"
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" ${SNIP_FLAGS} "-${opt}" snippets.c -o "snip_${cc}_${opt}"
    "./snip_${cc}_${opt}" > "snip_${cc}_${opt}.txt"
  done
done
cmp snip_gcc_O2.txt snip_gcc_O0.txt
cmp snip_gcc_O2.txt snip_clang_O2.txt
cmp snip_gcc_O2.txt snip_clang_O0.txt
echo "[diff] Snippets: gcc (-O2/-O0) and clang (-O2/-O0) agree on $(wc -l < snip_gcc_O2.txt) runs of ${N_SNIP} programs."
export DIFF_SNIPPET_TRUTH="snip_gcc_O2.txt"

# The executed inputs are the ones on which the programs are defined; the
# sanitizers check it for the oracle and for the snippets (any report aborts).
SANITIZERS="none"
for src in c99_rich_engine_oracle snippets; do
  clang ${SNIP_FLAGS} -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all "${src}.c" -o "${src}_ubasan"
  UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=detect_leaks=0 "./${src}_ubasan" > "${src}_ubasan.txt"
done
cmp c99_gcc_O2.txt c99_rich_engine_oracle_ubasan.txt
cmp snip_gcc_O2.txt snippets_ubasan.txt
SANITIZERS="ubsan+asan"
if clang ${SNIP_FLAGS} -O1 -g -fsanitize=memory -fno-sanitize-recover=all snippets.c -o snippets_msan 2> msan_build.log \
  && clang ${SNIP_FLAGS} -O1 -g -fsanitize=memory -fno-sanitize-recover=all c99_rich_engine_oracle.c \
       -o c99_rich_engine_oracle_msan 2>> msan_build.log; then
  ./snippets_msan > snippets_msan.txt
  ./c99_rich_engine_oracle_msan > c99_rich_engine_oracle_msan.txt
  cmp snip_gcc_O2.txt snippets_msan.txt
  cmp c99_gcc_O2.txt c99_rich_engine_oracle_msan.txt
  SANITIZERS="ubsan+asan+msan"
fi
echo "[diff] Sanitizer cross-check clean (${SANITIZERS})."
export DIFF_SANITIZERS="${SANITIZERS}"

export DIFF_FRAMAC_VERSION="$(frama-c -version)"
EVA_COMMON="-no-unicode -kernel-verbose 0 -eva -warn-special-float none -warn-signed-overflow -no-warn-unsigned-overflow -eva-no-show-progress"
export DIFF_EVA_BASE="frama-c ${EVA_COMMON}"
export DIFF_EVA_OCT="frama-c ${EVA_COMMON} -eva-domains octagon -eva-octagon-through-calls"
echo "[diff] Running Eva twice on each of the $((N_ORACLE + N_SNIP)) programs (Frama-C ${DIFF_FRAMAC_VERSION}, ${JOBS} jobs)..."
: > eva_jobs.txt
for i in $(seq 1 "${N_ORACLE}"); do
  echo "oracle ${i} c99_rich_engine_oracle.c" >> eva_jobs.txt
done
for i in $(seq 1 "${N_SNIP}"); do
  echo "snip ${i} snippets.c" >> eva_jobs.txt
done
# shellcheck disable=SC2016
xargs -P "${JOBS}" -L 1 bash -c '
  ${DIFF_EVA_BASE} -main "eva_$0_$1" "$2" > "eva_$0_$1_base.log" 2>&1 || true
  ${DIFF_EVA_OCT} -main "eva_$0_$1" "$2" > "eva_$0_$1_oct.log" 2>&1 || true
' < eva_jobs.txt

echo "[diff] Comparing RichEngine_core, Engine_core, Eva and the concrete results..."
# A report left by an earlier run must not survive a probe that stops early.
rm -f "${OUT_FILE}"
rc=0
DIFF_LOG_DIR="." ./diff_probe check || rc=$?
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] probe stopped before writing a report (exit code ${rc})" >&2
  exit 2
fi
echo "[diff] Report written to ${OUT_FILE} (probe exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
