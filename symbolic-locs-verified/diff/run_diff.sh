#!/usr/bin/env bash
# Differential validation of SymbolicLocs_core against real C executions and
# the installed Frama-C 34.0~beta (see diff_probe.ml for Parts A-E).
#
# Runs inside the analysis image (frama-c, ocamlfind, gcc, clang).  All work
# happens in a scratch directory; the only file written outside it is the
# report (default: diff_report.json next to this script).
#
# Exit code: 0 passed, 1 failed (a property of the report), 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${SYMBOLIC_LOCS_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/symlocs-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 2)}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, four ways plus sanitizers
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_symbolic_locs_oracle.c"
for cc in gcc clang; do
  for opt in O2 O0; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "four-way oracle disagreement (gcc_O2 against ${other})"
done
# shellcheck disable=SC2086
clang ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" \
  || harness_failure "oracle sanitizer build failed"
"${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || harness_failure "oracle triggered a sanitizer"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "sanitizer build of the oracle disagrees"
echo "[diff] C99 oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree byte for byte on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines; ASan/UBSan clean."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

# ---------------------------------------------------------------------------
# Probe build: extracted module + shims + diff_probe.ml as a Frama-C module.
# The harness links symbolic_locs_diff_rocq (rocq/ExtractDiff.v): the values
# Frama-C links (symbolic_locs_core_rocq, rocq/Extract.v) and the operations
# no Frama-C file names, under the same directives.
# ---------------------------------------------------------------------------
cp "${SCRIPT_DIR}/diff_probe.ml" "${ROCQ_DIR}/zarith_shim.ml" "${ROCQ_DIR}/float_shim.ml" \
  "${ROCQ_DIR}/float_shim_stubs.c" "${ROCQ_DIR}/extracted/symbolic_locs_diff_rocq.ml" \
  "${ROCQ_DIR}/extracted/symbolic_locs_diff_rocq.mli" "${BUILD_DIR}/"
cd "${BUILD_DIR}"

echo "[diff] Compiling extracted Symbolic_locs_diff_rocq and diff_probe.ml against OCaml $(ocamlfind ocamlopt -version) and the installed Frama-C libraries..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
OCAML_INC="$(ocamlfind ocamlc -where)"
gcc -O2 -fPIC -std=c99 -Wall -Wextra -I "${OCAML_INC}" -c float_shim_stubs.c -o float_shim_stubs.o \
  || harness_failure "float_shim_stubs.c does not compile"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -c float_shim.ml || harness_failure "float_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -w -a -c symbolic_locs_diff_rocq.mli symbolic_locs_diff_rocq.ml \
  || harness_failure "extracted module does not compile"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe.ml does not compile"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx float_shim.cmx symbolic_locs_diff_rocq.cmx \
  diff_probe.cmx float_shim_stubs.o -cclib -lm -o diff_probe.cmxs \
  || harness_failure "diff_probe.cmxs does not link"

DIFF_FRAMAC_VERSION="$(frama-c -version)"
export DIFF_FRAMAC_VERSION
echo 'int main(void) { return 0; }' > dummy.c
DIFF_STAGE=gen frama-c -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c 2>&1 | grep '^\[diff\]' || true
[[ -s runs.txt && -s repro_files.txt && -s snippet_count.txt ]] || harness_failure "gen stage wrote no work list"

# ---------------------------------------------------------------------------
# Concrete ground truth: reproducers and snippets
# ---------------------------------------------------------------------------
while read -r base; do
  # shellcheck disable=SC2086
  gcc ${CFLAGS_STRICT} -O0 "${base}.c" -o "${base}.gcc" || harness_failure "reproducer build failed (gcc ${base})"
  # shellcheck disable=SC2086
  clang ${CFLAGS_STRICT} -O2 "${base}.c" -o "${base}.clang" || harness_failure "reproducer build failed (clang ${base})"
  # shellcheck disable=SC2086
  clang ${CFLAGS_STRICT} ${SAN_FLAGS} "${base}.c" -o "${base}.san" || harness_failure "reproducer sanitizer build failed (${base})"
  timeout 30 "./${base}.gcc" > "${base}.gcc.txt" || true
  timeout 30 "./${base}.clang" > "${base}.clang.txt" || true
  ASAN_OPTIONS=detect_leaks=0 timeout 30 "./${base}.san" > "${base}.san.txt" 2> "${base}.san.err" || true
  if grep -q "runtime error\|AddressSanitizer" "${base}.san.err"; then
    harness_failure "reproducer triggered a sanitizer (${base})"
  fi
  cmp -s "${base}.gcc.txt" "${base}.san.txt" || harness_failure "reproducer sanitizer output differs (${base})"
done < repro_files.txt
echo "[diff] Reproducers: $(wc -l < repro_files.txt) programs, gcc -O0 and clang -O2 executed, ASan/UBSan clean."

N_SNIP="$(cat snippet_count.txt)"
snip_one() {
  local k="$1" base="snip_$1" cc opt
  for cc in gcc clang; do
    for opt in O2 O0; do
      # shellcheck disable=SC2086
      "${cc}" ${CFLAGS_STRICT} "-${opt}" "${base}.c" -o "${base}.${cc}_${opt}" || return 1
      timeout 30 "./${base}.${cc}_${opt}" > "${base}.${cc}_${opt}.txt" || return 1
    done
  done
  cmp -s "${base}.gcc_O2.txt" "${base}.gcc_O0.txt" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.clang_O2.txt" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.clang_O0.txt" || return 1
  # shellcheck disable=SC2086
  clang ${CFLAGS_STRICT} ${SAN_FLAGS} "${base}.c" -o "${base}.san" || return 1
  timeout 30 "./${base}.san" > "${base}.san.txt" 2> "${base}.san.err" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.san.txt" || return 1
  local e0 e1 e2 e3
  read -r e0 e1 e2 e3 < "${base}.gcc_O2.txt" || return 1
  printf '#define E0 (%s)\n#define E1 (%s)\n#define E2 (%s)\n#define E3 (%s)\n' \
    "${e0}" "${e1}" "${e2}" "${e3}" > "${base}_exp.h"
  rm -f "${base}".gcc_O? "${base}".clang_O? "${base}.san"
}
export -f snip_one
export CFLAGS_STRICT SAN_FLAGS
seq 0 $((N_SNIP - 1)) | xargs -P "${JOBS}" -I{} bash -c 'snip_one {} || { echo "snippet {} failed its concrete checks" >&2; exit 255; }' \
  || harness_failure "a snippet failed to build, disagreed across compilers, or triggered a sanitizer"
echo "[diff] Snippets: ${N_SNIP} programs, four compilers agree, ASan/UBSan clean."

# ---------------------------------------------------------------------------
# Parts B and C: Frama-C runs
# ---------------------------------------------------------------------------
echo "[diff] Parts B and C: $(wc -l < runs.txt) frama-c runs, ${JOBS} at a time (${DIFF_FRAMAC_VERSION})..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

# ---------------------------------------------------------------------------
# Check stage (also runs Parts D and E)
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
DIFF_OUT="${OUT_FILE}" DIFF_STAGE=check frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c \
  > probe_stdout.log 2> probe_stderr.log || rc=$?
grep '^\[diff\]' probe_stderr.log || true
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] probe stopped before writing a report (exit code ${rc}); last lines of output:" >&2
  tail -n 30 probe_stderr.log >&2 || true
  tail -n 30 probe_stdout.log >&2 || true
  exit 2
fi
echo "[diff] Report written to ${OUT_FILE} (probe exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
