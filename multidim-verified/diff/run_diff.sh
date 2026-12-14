#!/usr/bin/env bash
# Differential probe: live Frama-C 34.0~beta multidim domain and the
# extracted, verified Multidim_core against real C executions:
#   A. the C99 multidim oracle built four ways (gcc + clang, -O2 and -O0),
#      byte-identical outputs, and one ASan + UBSan run;
#   B. frama-c -eva -eva-domains multidim on the oracle programs, without
#      and with -eva-multidim-disjunctive-invariants, several
#      -eva-multidim-segment-limit and -eva-slevel values, each with a
#      control run without the domain;
#   D. direct calls of the extracted Multidim_core on generated inputs;
#   E. the extracted Multidim_core, compiled into the probe and run by Eva
#      as the domain multidim-core on the same programs;
#   catalogue: the ten live defects, replayed on the reproducers of live/.
# Runs inside framac-analysis:latest, offline. Writes DIFF_OUT (default
# diff/diff_report.json). Exit code: 0 when the report is "passed", 1 when
# it is "failed" (a catalogued live defect no longer reproduces, a live
# discrepancy is not attributed to a catalogued defect, or Multidim_core
# shows a soundness or crash failure), 2 when the harness itself could not
# run (missing input, four-way oracle disagreement, sanitizer report on the
# oracle, build failure).
#
# Environment: DIFF_SEED (42), DIFF_RANDOM_CASES (600 direct-call cases),
# DIFF_OUT, DIFF_JOBS (parallel frama-c runs, default: number of processors,
# at most 16), DIFF_BATCH_TIMEOUT (900 s per oracle run), DIFF_SINGLE_TIMEOUT
# (120 s per reproducer run), MULTIDIM_EXTRACTED_DIR (rocq/extracted),
# DIFF_MIN_RECORDS (15000), DIFF_KEEP_BUILD (keep and print the build
# directory), DIFF_MUTATE (self-test only: shifts every concrete value by
# that amount, so that the comparison must report failures), DIFF_CORE_FAULT
# (self-test only: "weak" makes the glue of multidim-core use strong updates
# over ranges of cells, any other value shifts every value the domain gives
# to Eva, so that the script must exit 1), DIFF_KEEP_LOGS (directory that
# receives the frama-c logs). Never set DIFF_MUTATE or DIFF_CORE_FAULT for
# the shipped report.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_multidim_oracle.c"
LIVE_DIR="${SCRIPT_DIR}/live"
ROCQ_EXTRACTED_DIR="${MULTIDIM_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-600}"
export DIFF_BATCH_TIMEOUT="${DIFF_BATCH_TIMEOUT:-900}"
export DIFF_SINGLE_TIMEOUT="${DIFF_SINGLE_TIMEOUT:-120}"
MIN_RECORDS="${DIFF_MIN_RECORDS:-15000}"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 16 ]]; then JOBS=16; fi

ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
for required in "${DIFF_PROBE_ML}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/multidim_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/multidim_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/multidim_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

echo "[diff] Part A: building and running the C99 multidim oracle (gcc + clang, -O2 and -O0)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "four-way oracle disagreement (gcc_O2 against ${other})"
done
RECORDS="$(grep -c -E '^[SR] ' "${BUILD_DIR}/c99_gcc_O2.txt" || true)"
TOTAL_LINE="$(tail -n 1 "${BUILD_DIR}/c99_gcc_O2.txt")"
[[ "${TOTAL_LINE}" == "TOTAL ${RECORDS}" ]] || harness_failure "oracle output is truncated (last line '${TOTAL_LINE}', ${RECORDS} records)"
[[ "${RECORDS}" -ge "${MIN_RECORDS}" ]] || harness_failure "oracle wrote ${RECORDS} records, fewer than ${MIN_RECORDS}"
echo "[diff] C99 oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree byte for byte on ${RECORDS} records."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

echo "[diff] Part A: ASan + UBSan run of the oracle..."
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_san" || harness_failure "sanitizer build of the oracle failed"
ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1 "${BUILD_DIR}/c99_san" \
  > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "the sanitizers report an error in the oracle"; }
[[ ! -s "${BUILD_DIR}/c99_san.err" ]] || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "the sanitizer run of the oracle wrote to stderr"; }
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" || harness_failure "sanitizer build of the oracle gives another output"
export DIFF_ORACLE_SANITIZER="clang -O1 -fsanitize=address,undefined -fno-sanitize-recover=all: clean, output identical to the four builds"
echo "[diff] C99 oracle: sanitizer run clean, same output."

cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
cp "${C99_ORACLE_C}" "${BUILD_DIR}/c99_multidim_oracle.c"
cp "${ZARITH_SHIM_ML}" "${ROCQ_EXTRACTED_DIR}/multidim_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/multidim_core_rocq.mli" "${BUILD_DIR}/"
cp "${LIVE_DIR}"/*.c "${BUILD_DIR}/" || harness_failure "no reproducer under ${LIVE_DIR}"

# Every run below uses the build directory as current directory and relative
# file names, so that no temporary path reaches the report.
cd "${BUILD_DIR}"
export DIFF_ORACLE_C="c99_multidim_oracle.c"

echo "[diff] Compiling the extracted Multidim_core and diff_probe.ml against OCaml $(ocamlopt -version) and the installed Frama-C libraries..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
  || harness_failure "zarith_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -w -a -c multidim_core_rocq.mli multidim_core_rocq.ml \
  || harness_failure "the extracted Multidim_core does not compile"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe.ml does not compile"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx multidim_core_rocq.cmx diff_probe.cmx -o diff_probe.cmxs \
  || harness_failure "diff_probe.cmxs does not link"

printf 'int multidim_diff_dummy(void) { return 0; }\n' > dummy.c

echo "[diff] Generating the oracle harness and the run list..."
DIFF_STAGE=gen frama-c -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c | grep '^\[diff\]' || true
for generated in oracle_harness.c runs.txt repro_files.txt; do
  [[ -s "${generated}" ]] || harness_failure "stage gen did not write ${generated}"
done

echo "[diff] Catalogue: building and running the reproducers concretely..."
# A reproducer may carry "// ARGS: ..." lines: one concrete run per line.
run_args() {
  local bin="$1" src="$2" out="$3" err="$4"
  local ran=0 rc=0
  : > "${out}"
  : > "${err}"
  while read -r line; do
    ran=1
    # shellcheck disable=SC2086
    timeout 30 "${bin}" ${line} >> "${out}" 2>> "${err}" || rc=1
  done < <(sed -n 's|^// ARGS: *||p' "${src}")
  if [[ "${ran}" -eq 0 ]]; then
    timeout 30 "${bin}" >> "${out}" 2>> "${err}" || rc=1
  fi
  return "${rc}"
}
while read -r repro; do
  base="${repro%.c}"
  [[ -f "${repro}" ]] || harness_failure "reproducer missing: live/${repro}"
  gcc -std=gnu99 -O0 -w "${repro}" -o "${base}.bin" || harness_failure "reproducer build failed (${repro})"
  run_args "./${base}.bin" "${repro}" "${base}.conc.txt" "${base}.conc.err" || true
  clang -std=gnu99 -O2 -w "${repro}" -o "${base}.clang" || harness_failure "reproducer build failed (${repro}, clang)"
  run_args "./${base}.clang" "${repro}" "${base}.clang.txt" "${base}.clang.err" || true
  cmp -s "${base}.conc.txt" "${base}.clang.txt" || harness_failure "reproducer outputs differ between gcc and clang (${repro})"
  if clang -std=gnu99 -O1 -g -w -fsanitize=undefined,address -fno-sanitize-recover=all "${repro}" -o "${base}.san" 2> /dev/null \
    && ASAN_OPTIONS=detect_leaks=0 run_args "./${base}.san" "${repro}" "${base}.san.out" "${base}.san.err" \
    && cmp -s "${base}.conc.txt" "${base}.san.out"; then
    echo "clean" > "${base}.san.txt"
  else
    echo "reports: $(grep -m1 -E 'runtime error|ERROR' "${base}.san.err" | sed 's/^[^:]*:[0-9]*:[0-9]*: //' || true)" > "${base}.san.txt"
  fi
done < repro_files.txt

echo "[diff] Parts B and E, catalogue: $(wc -l < runs.txt) frama-c runs, ${JOBS} at a time ($(frama-c -version))..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

echo "[diff] Checking the logs against the concrete runs, Part D direct calls..."
# A report left by an earlier run must not survive a probe that stops early.
rm -f "${OUT_FILE}"
rc=0
DIFF_STAGE=check frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c \
  > probe_stdout.log 2> probe_stderr.log || rc=$?
grep '^\[diff\]' probe_stderr.log || true
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] probe stopped before writing a report (exit code ${rc}); last lines of its output:" >&2
  tail -n 30 probe_stderr.log >&2 || true
  tail -n 30 probe_stdout.log >&2 || true
  exit 2
fi
if [[ -n "${DIFF_KEEP_LOGS:-}" ]]; then
  mkdir -p "${DIFF_KEEP_LOGS}"
  cp ./*.log ./*.rc ./*.conc.txt ./*.san.txt oracle_harness.c runs.txt "${DIFF_KEEP_LOGS}/" 2> /dev/null || true
fi
echo "[diff] Report written to ${OUT_FILE} (probe exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
