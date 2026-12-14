#!/usr/bin/env bash
# Differential validation of EvalTransfer_core against real C executions and
# the installed Frama-C 34.0~beta.  Five parts:
#   A  C99 oracle (c99_eval_transfer_oracle.c): gcc -O2/-O0, clang -O2/-O0 and
#      clang ASan/UBSan agree byte for byte;
#   B  live reproducers of the defects (repro/): Frama-C against gcc/clang
#      concrete runs, with controls;
#   C  seeded snippets (diff_check.py gen): every concrete gcc/clang value at
#      the probe point is in Eva's value;
#   D  direct checks of the cited upstream source lines in the installed
#      Frama-C 34.0~beta;
#   E  the extracted OCaml core (diff_probe.ml): every oracle fact and every
#      concrete snippet value is in the model's result, and the model side of
#      the defects.
#
# Runs inside the analysis image (frama-c, ocamlfind, gcc, clang, python3),
# offline.  All work happens in a scratch directory; the only file written
# outside it is the report (default: diff_report.json next to this script).
#
# Exit code: 0 passed, 1 failed (a property of the report), 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${EVAL_TRANSFER_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
WORK="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/eval-transfer-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 2)}"
CFLAGS_C99="-std=c99 -Wall -Wextra"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${WORK}"
frama-c -version > "${WORK}/framac_version.txt"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, four ways plus sanitizers
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_eval_transfer_oracle.c"
for cc in gcc clang; do
  for opt in O2 O0; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_C99} "-${opt}" "${ORACLE_C}" -o "${WORK}/c99_${cc}_${opt}" 2> "${WORK}/c99_${cc}_${opt}.warn" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${WORK}/c99_${cc}_${opt}" > "${WORK}/c99_${cc}_${opt}.txt" || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp "${WORK}/c99_gcc_O2.txt" "${WORK}/c99_${other}.txt" \
    || harness_failure "four-way oracle disagreement (gcc_O2 against ${other})"
done
# shellcheck disable=SC2086
clang ${CFLAGS_C99} ${SAN_FLAGS} "${ORACLE_C}" -o "${WORK}/c99_san" 2> /dev/null \
  || harness_failure "oracle sanitizer build failed"
"${WORK}/c99_san" > "${WORK}/c99_san.txt" 2> "${WORK}/c99_san.err" || harness_failure "oracle triggered a sanitizer"
cmp "${WORK}/c99_gcc_O2.txt" "${WORK}/c99_san.txt" || harness_failure "sanitizer build of the oracle disagrees"
echo "[diff] Part A: gcc (-O2/-O0) and clang (-O2/-O0) agree byte for byte on $(wc -l < "${WORK}/c99_gcc_O2.txt") oracle lines; ASan/UBSan clean."

# ---------------------------------------------------------------------------
# Part B: live reproducers (concrete side)
# ---------------------------------------------------------------------------
cp "${SCRIPT_DIR}"/repro/*.c "${WORK}/"
cd "${WORK}"
for base in bug_eq_bitfield_trunc bug_asm_written_formal control_asm_assign bug_f2u128_overflow; do
  gcc -std=gnu99 -O0 -w "${base}.c" -o "${base}.gcc" || harness_failure "reproducer build failed (gcc ${base})"
  clang -std=gnu99 -O2 -w "${base}.c" -o "${base}.clang" || harness_failure "reproducer build failed (clang ${base})"
  # shellcheck disable=SC2086
  clang -std=gnu99 -w ${SAN_FLAGS} "${base}.c" -o "${base}.san" || harness_failure "reproducer sanitizer build failed (${base})"
  timeout 30 "./${base}.gcc" > "${base}.gcc.txt" || harness_failure "reproducer run failed (gcc ${base})"
  timeout 30 "./${base}.clang" > "${base}.clang.txt" || harness_failure "reproducer run failed (clang ${base})"
  ASAN_OPTIONS=detect_leaks=0 timeout 30 "./${base}.san" > "${base}.san.txt" 2> "${base}.san.err" \
    || harness_failure "reproducer triggered a sanitizer (${base})"
  cmp -s "${base}.gcc.txt" "${base}.clang.txt" || harness_failure "reproducer gcc/clang outputs differ (${base})"
  cmp -s "${base}.gcc.txt" "${base}.san.txt" || harness_failure "reproducer sanitizer output differs (${base})"
done
echo "[diff] Part B: 4 reproducers, gcc -O0, clang -O2 and clang ASan/UBSan agree."

# ---------------------------------------------------------------------------
# Part C: seeded snippets (concrete side)
# ---------------------------------------------------------------------------
python3 "${SCRIPT_DIR}/diff_check.py" gen "${WORK}"
N_SNIP="$(wc -l < snippets.spec)"
snip_one() {
  local base="snip_$1" cc opt
  for cc in gcc clang; do
    for opt in O2 O0; do
      # shellcheck disable=SC2086
      "${cc}" ${CFLAGS_C99} "-${opt}" -w "${base}.c" -o "${base}.${cc}_${opt}" || return 1
      timeout 30 "./${base}.${cc}_${opt}" > "${base}.${cc}_${opt}.txt" || return 1
    done
  done
  cmp -s "${base}.gcc_O2.txt" "${base}.gcc_O0.txt" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.clang_O2.txt" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.clang_O0.txt" || return 1
  # shellcheck disable=SC2086
  clang ${CFLAGS_C99} -w ${SAN_FLAGS} "${base}.c" -o "${base}.san" || return 1
  timeout 30 "./${base}.san" > "${base}.san.txt" 2> "${base}.san.err" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.san.txt" || return 1
  rm -f "${base}".gcc_O? "${base}".clang_O? "${base}.san"
}
export -f snip_one
export CFLAGS_C99 SAN_FLAGS
seq 0 $((N_SNIP - 1)) | xargs -P "${JOBS}" -I{} bash -c 'snip_one {} || { echo "snippet {} failed its concrete checks" >&2; exit 255; }' \
  || harness_failure "a snippet failed to build, disagreed across compilers, or triggered a sanitizer"
echo "[diff] Part C: ${N_SNIP} snippets, four compilers agree, ASan/UBSan clean."

# ---------------------------------------------------------------------------
# Frama-C runs (Parts B and C)
# ---------------------------------------------------------------------------
{
  echo "bug_eq_bitfield_trunc.equality 120 frama-c -no-unicode -eva -eva-domains equality bug_eq_bitfield_trunc.c"
  echo "bug_eq_bitfield_trunc.cvalue 120 frama-c -no-unicode -eva -eva-domains cvalue bug_eq_bitfield_trunc.c"
  echo "bug_asm_written_formal.default 120 frama-c -no-unicode -eva bug_asm_written_formal.c"
  echo "control_asm_assign.default 120 frama-c -no-unicode -eva control_asm_assign.c"
  echo "bug_f2u128_overflow.default 120 frama-c -no-unicode -machdep gcc_x86_64 -eva bug_f2u128_overflow.c"
  for i in $(seq 0 $((N_SNIP - 1))); do
    echo "snip_${i}.eva 120 frama-c -no-unicode -eva snip_${i}.c"
  done
} > runs.txt
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
echo "[diff] Frama-C: $(wc -l < runs.txt) runs, ${JOBS} at a time ($(cat framac_version.txt))..."
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

# ---------------------------------------------------------------------------
# Part E: the extracted OCaml core
# ---------------------------------------------------------------------------
cp "${SCRIPT_DIR}/diff_probe.ml" "${ROCQ_DIR}/zarith_shim.ml" \
  "${ROCQ_DIR}/extracted/eval_transfer_core_rocq.ml" "${ROCQ_DIR}/extracted/eval_transfer_core_rocq.mli" "${WORK}/"
ocamlfind ocamlopt -package zarith -linkpkg -w -a zarith_shim.ml eval_transfer_core_rocq.mli \
  eval_transfer_core_rocq.ml diff_probe.ml -o diff_probe > probe_build.log 2>&1 \
  || { cat probe_build.log >&2; harness_failure "diff_probe.ml does not compile"; }
python3 "${SCRIPT_DIR}/diff_check.py" probe-input "${WORK}"
./diff_probe c99_gcc_O2.txt snippets_probe.txt probe_out.txt || harness_failure "diff_probe failed"
echo "[diff] Part E: $(grep -c '^oracle OK' probe_out.txt) oracle facts and $(grep -c '^snip [0-9]* OK' probe_out.txt) snippets confirmed on the extracted core."

# ---------------------------------------------------------------------------
# Part D and report
# ---------------------------------------------------------------------------
rc=0
python3 "${SCRIPT_DIR}/diff_check.py" check "${WORK}" "${OUT_FILE}" || rc=$?
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
