#!/usr/bin/env bash
# Offline differential oracle runner for GaugesTerm_core (gauges-term-verified/).
#
# Runs offline (--network=none) inside framac-dropin-src:local (which provides
# gcc, clang, ocamlopt, ocamlfind, zarith, unix, and Frama-C 35.0~~dev).
#
# Stages:
#   1. Compile and run c99_term_oracle.c four ways (gcc -O0, gcc -O2, clang -O0,
#      clang -O2) under -std=c99 -Wall -Wextra -Werror, plus clang ASan+UBSan,
#      verifying byte-identical outputs across all 5 builds.
#   2. Cross-check representative terminating & non-terminating C snippets on
#      stock Frama-C (-eva -eva-domains gauges -nonterm) to verify live Eva
#      agreement on exit reachability and non-termination detection.
#   3. Compile zarith_shim.ml + gauges_term_diff_rocq.{mli,ml} + diff_probe.ml
#      and run diff_probe against the 4-way oracle output, checking all 15
#      api_term_* operations, all 6 W1..W6 negative witnesses, all terminating
#      loops + nested WTO step-rank traces, and all 30 non-terminating controls.
#   4. Write DIFF_OUT (default diff/diff_report.json).
#
# Note: preserves the inherited environment so the ledger frama-c recorder stays active.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

C99_ORACLE_C="${SCRIPT_DIR}/c99_term_oracle.c"
DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
EXTRACTED_DIR="${GAUGES_TERM_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ROCQ_ML="${EXTRACTED_DIR}/gauges_term_diff_rocq.ml"
ROCQ_MLI="${EXTRACTED_DIR}/gauges_term_diff_rocq.mli"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"

harness_failure() {
  echo "[diff] ERROR: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind ocamlopt frama-c; do
  command -v "${tool}" > /dev/null || harness_failure "required tool not found: ${tool}"
done

for req in "${C99_ORACLE_C}" "${DIFF_PROBE_ML}" "${ZARITH_SHIM_ML}" "${ROCQ_ML}" "${ROCQ_MLI}"; do
  [[ -f "${req}" ]] || harness_failure "required file missing: ${req}"
done

BUILD_DIR="$(mktemp -d /tmp/gauges_term_diff.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Keeping build directory: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

echo "[diff] Part 1: 4-way C99 termination oracle (gcc/clang x -O0/-O2) + ASan/UBSan..."
CFLAGS="-std=c99 -Wall -Wextra -Werror"
for cc in gcc clang; do
  for opt in O0 O2; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS} "-${opt}" "${C99_ORACLE_C}" -o "${BUILD_DIR}/oracle_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/oracle_${cc}_${opt}" > "${BUILD_DIR}/oracle_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done

for other in gcc_O0 clang_O0 clang_O2; do
  cmp "${BUILD_DIR}/oracle_gcc_O2.txt" "${BUILD_DIR}/oracle_${other}.txt" \
    || harness_failure "4-way C99 oracle disagreement: gcc_O2 vs ${other}"
done

# shellcheck disable=SC2086
clang ${CFLAGS} -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/oracle_san" \
  || harness_failure "oracle ASan/UBSan build failed"
ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=halt_on_error=1 \
  "${BUILD_DIR}/oracle_san" > "${BUILD_DIR}/oracle_san.txt" 2> "${BUILD_DIR}/oracle_san.err" \
  || { cat "${BUILD_DIR}/oracle_san.err" >&2; harness_failure "oracle triggered ASan/UBSan"; }
if [[ -s "${BUILD_DIR}/oracle_san.err" ]]; then
  cat "${BUILD_DIR}/oracle_san.err" >&2
  harness_failure "oracle produced sanitizer output"
fi
cmp "${BUILD_DIR}/oracle_gcc_O2.txt" "${BUILD_DIR}/oracle_san.txt" \
  || harness_failure "ASan/UBSan oracle output disagrees with gcc_O2"

ORACLE_LINES="$(wc -l < "${BUILD_DIR}/oracle_gcc_O2.txt" | tr -d ' ')"
echo "[diff] 4-way C99 oracle + ASan/UBSan agree byte-for-byte on ${ORACLE_LINES} lines."

echo "[diff] Part 2: Live Frama-C Eva/Gauges/Nonterm cross-check..."
FC_VER="$(frama-c -version | head -n 1 | tr -d '\r')"
cat > "${BUILD_DIR}/live_term_ok.c" << 'EOF'
int main(void) {
  int sum = 0;
  for (int i = 0; i < 100; i++) {
    sum += i;
  }
  return sum;
}
EOF
cat > "${BUILD_DIR}/live_nonterm_w4.c" << 'EOF'
int main(void) {
  int s = 0;
  for (int i = 0; i != 1000; i += 3) {
    s += i;
  }
  return s;
}
EOF
cat > "${BUILD_DIR}/live_nonterm_uwrap.c" << 'EOF'
int main(void) {
  unsigned int u = 10u;
  unsigned int s = 0u;
  for (; u >= 0u; u--) {
    s += u;
  }
  return (int)s;
}
EOF

frama-c -no-unicode -eva -eva-domains gauges -nonterm "${BUILD_DIR}/live_term_ok.c" \
  > "${BUILD_DIR}/fc_term_ok.log" 2>&1 \
  || harness_failure "frama-c failed on live_term_ok.c"
grep -q "ANALYSIS SUMMARY" "${BUILD_DIR}/fc_term_ok.log" \
  || harness_failure "frama-c did not complete live_term_ok.c"
if grep -q "non-terminating loop" "${BUILD_DIR}/fc_term_ok.log"; then
  harness_failure "frama-c -nonterm falsely flagged terminating loop"
fi

frama-c -no-unicode -eva -eva-domains gauges -nonterm "${BUILD_DIR}/live_nonterm_w4.c" \
  > "${BUILD_DIR}/fc_nonterm_w4.log" 2>&1 \
  || harness_failure "frama-c failed on live_nonterm_w4.c"
grep -q "non-terminating loop" "${BUILD_DIR}/fc_nonterm_w4.log" \
  || harness_failure "frama-c -nonterm did not flag live_nonterm_w4.c"

frama-c -no-unicode -eva -eva-domains gauges -nonterm "${BUILD_DIR}/live_nonterm_uwrap.c" \
  > "${BUILD_DIR}/fc_nonterm_uwrap.log" 2>&1 \
  || harness_failure "frama-c failed on live_nonterm_uwrap.c"
grep -q "non-terminating loop" "${BUILD_DIR}/fc_nonterm_uwrap.log" \
  || harness_failure "frama-c -nonterm did not flag live_nonterm_uwrap.c"

echo "[diff] Live Frama-C (${FC_VER}): 3/3 Eva/Gauges/Nonterm checks passed."

echo "[diff] Part 3: Compiling and running OCaml differential probe..."
cp "${ZARITH_SHIM_ML}" "${ROCQ_ML}" "${ROCQ_MLI}" "${DIFF_PROBE_ML}" "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
    || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c gauges_term_diff_rocq.mli gauges_term_diff_rocq.ml \
    || harness_failure "gauges_term_diff_rocq failed to compile"
  ocamlfind ocamlopt -package zarith,unix -w +a-4-9-26-27-32..42-44-45-69-70 -linkpkg \
    zarith_shim.cmx gauges_term_diff_rocq.cmx diff_probe.ml -o diff_probe \
    || harness_failure "diff_probe.ml failed to compile/link"
  rm -f "${OUT_FILE}"
  C99_ORACLE_FILE="${BUILD_DIR}/oracle_gcc_O2.txt" \
    DIFF_OUT="${OUT_FILE}" \
    C99_4WAY_CHECKS="5" \
    FRAMA_C_VERSION="${FC_VER}" \
    FRAMA_C_LIVE_CHECKS="3" \
    ./diff_probe
)

[[ -s "${OUT_FILE}" ]] || harness_failure "diff_probe did not write ${OUT_FILE}"
echo "[diff] Report written to ${OUT_FILE}"
