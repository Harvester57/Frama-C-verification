#!/usr/bin/env bash
# Differential validation of InoutSign_core against real C executions and
# the installed Frama-C 34.0~beta, in five parts:
#   A. C99 oracle built four ways (gcc/clang, -O2/-O0, byte-identical) plus
#      an ASan/UBSan build;
#   B. live reproducers of the catalogued defects (-eva-domains inout,
#      -eva-domains equality for Hcexprs), each paired with a control
#      (the Inout plugin, or Eva without the domain);
#   C. seeded generated C99 snippets: -eva-domains sign (concrete values as
#      ACSL assertions, concretely taken branches must stay reachable) and
#      -eva-domains inout (concrete read/write traces against the dump);
#   D. direct OCaml calls to the installed Sign_val, Eva__Sign_value and
#      Eva__Hcexprs, compared with the extracted model (diff_probe.ml);
#   E. the extracted Inout_sign_diff_rocq (rocq/ExtractDiff.v: every value of
#      Inout_sign_core_rocq and the operations no Frama-C file names, under the
#      same directives) replayed on the oracle lines and on the concrete
#      traces of the inout snippets (diff_probe.ml).
#
# Runs inside the analysis image (frama-c, ocamlfind, gcc, clang, python3).
# All work happens in a scratch directory; the only file written outside it
# is the report (default: diff_report.json next to this script).
#
# Exit code: 0 passed, 1 failed (a property of the report), 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${INOUT_SIGN_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/inoutsign-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 2)}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
export DIFF_IO_SNIPPETS="${DIFF_IO_SNIPPETS:-40}"
export DIFF_SIGN_SNIPPETS="${DIFF_SIGN_SNIPPETS:-40}"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, four ways plus sanitizers
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_inout_sign_oracle.c"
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
# Generation of reproducers and snippets, concrete runs
# ---------------------------------------------------------------------------
# The probe links inout_sign_diff_rocq (rocq/ExtractDiff.v): the values Frama-C links
# (inout_sign_core_rocq, rocq/Extract.v) and the operations no Frama-C file names, under the
# same directives.
cp "${SCRIPT_DIR}/diff_driver.py" "${SCRIPT_DIR}/diff_probe.ml" "${ROCQ_DIR}/zarith_shim.ml" \
  "${ROCQ_DIR}/extracted/inout_sign_diff_rocq.ml" "${ROCQ_DIR}/extracted/inout_sign_diff_rocq.mli" "${BUILD_DIR}/"
cd "${BUILD_DIR}"
python3 diff_driver.py gen "${BUILD_DIR}" || harness_failure "generation failed"

c_one() {
  local base="$1" cc opt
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
  ASAN_OPTIONS=detect_leaks=0 timeout 30 "./${base}.san" > "${base}.san.txt" 2> "${base}.san.err" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.san.txt" || return 1
  cp "${base}.gcc_O2.txt" "${base}.gcc.txt"
  rm -f "${base}".gcc_O? "${base}".clang_O? "${base}.san"
}
export -f c_one
export CFLAGS_STRICT SAN_FLAGS
xargs -P "${JOBS}" -I{} bash -c 'c_one {} || { echo "C program {} failed its concrete checks" >&2; exit 255; }' \
  < c_files.txt || harness_failure "a C program failed to build, disagreed across compilers, or triggered a sanitizer"
echo "[diff] Concrete runs: $(wc -l < c_files.txt) programs, four compilers agree, ASan/UBSan clean."

# ---------------------------------------------------------------------------
# Parts B and C: Frama-C runs
# ---------------------------------------------------------------------------
DIFF_FRAMAC_VERSION="$(frama-c -version)"
export DIFF_FRAMAC_VERSION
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
# Parts D and E: OCaml probe against the installed Frama-C and the extraction
# ---------------------------------------------------------------------------
echo "[diff] Compiling the extracted Inout_sign_diff_rocq and diff_probe.ml against OCaml $(ocamlfind ocamlopt -version)..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -w -a -c inout_sign_diff_rocq.mli inout_sign_diff_rocq.ml \
  || harness_failure "extracted module does not compile"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe.ml does not compile"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx inout_sign_diff_rocq.cmx diff_probe.cmx \
  -o diff_probe.cmxs || harness_failure "diff_probe.cmxs does not link"
echo 'int main(void) { return 0; }' > dummy.c
DIFF_STAGE=probe frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c \
  > probe_stdout.log 2> probe_stderr.log || harness_failure "probe failed: $(tail -n 20 probe_stderr.log)"
grep '^\[diff\]' probe_stderr.log || true
[[ -s part_d.json && -s part_e.json ]] || harness_failure "probe wrote no Part D/E results"

# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 diff_driver.py report "${BUILD_DIR}" "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "no report written"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
