#!/usr/bin/env bash
# 5-part differential validation & C99 oracle suite for WpQed_core:
#   Part A: UB-free C99 ground-truth oracle compiled 4 ways (gcc/clang x -O0/-O2
#           with -std=c99 -ffp-contract=off -frounding-math -Wall -Wextra -Werror)
#           plus ASan/UBSan, asserting byte-identical output and zero sanitizer errors.
#   Part B: Live Frama-C 34.0~beta WP reproducers (24 confirmed CLI defects) +
#           24 sound sibling controls (diff/live/).
#   Part C: 44 seeded UB-free C99 + ACSL programs (seed=42) verified under both
#           `frama-c -wp` and native `gcc`.
#   Part D: Compiled OCaml probe linking directly against live Frama-C 34.0~beta
#           `qed` and `frama-c-wp.core` reproducing 10 OCaml API defects + 1,290
#           randomized direct comparisons against `Wp_qed_core_rocq`.
#   Part E: Native OCaml harness running 13,000+ checks across all 148 exported
#           operations (111 verified + 37 _upstream), cross-checking Part A oracle
#           records, and verifying 8/8 deliberate mutants are caught.
#
# Runs offline inside framac-analysis:latest. Writes diff_report.json.
# Exit code: 0 passed, 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${WP_QED_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/wp-qed-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 4)}"
SEED="${DIFF_SEED:-42}"
CFLAGS_STRICT="-std=c99 -ffp-contract=off -frounding-math -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done

mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 4-way byte-identical + ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_wp_qed_oracle.c"
for cc in gcc clang; do
  for opt in O0 O2; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" -lm \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done

for other in gcc_O0 clang_O0 clang_O2; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "4-way oracle disagreement (gcc_O2 vs ${other})"
done

# shellcheck disable=SC2086
clang ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" -lm \
  || harness_failure "oracle ASan/UBSan build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { cat "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle triggered ASan/UBSan"; }
if [[ -s "${BUILD_DIR}/c99_san.err" ]]; then
  cat "${BUILD_DIR}/c99_san.err" >&2
  harness_failure "oracle produced sanitizer stderr output"
fi
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "ASan/UBSan oracle output disagrees with gcc_O2"
echo "[diff-A] 4-way C99 oracle + ASan/UBSan clean and byte-identical ($(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines)."

# ---------------------------------------------------------------------------
# Build extracted Wp_qed_diff_rocq (ExtractDiff.v) + zarith_shim for Parts D & E
# ---------------------------------------------------------------------------
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/wp_qed_diff_rocq.ml" \
   "${ROCQ_DIR}/extracted/wp_qed_diff_rocq.mli" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${BUILD_DIR}/"

(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
    || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c wp_qed_diff_rocq.mli wp_qed_diff_rocq.ml \
    || harness_failure "wp_qed_diff_rocq failed to compile"

  # Part D: Frama-C plugin module linking live qed + frama-c-wp.core
  ocamlfind ocamlopt -package frama-c.kernel,frama-c-wp.core,qed,zarith \
    -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe_upstream.ml \
    || harness_failure "diff_probe_upstream.ml failed to compile"
  ocamlfind ocamlopt -package frama-c.kernel,frama-c-wp.core,qed,zarith \
    -shared zarith_shim.cmx wp_qed_diff_rocq.cmx diff_probe_upstream.cmx \
    -o diff_probe_upstream.cmxs \
    || harness_failure "diff_probe_upstream.cmxs failed to link"
  DIFF_SEED="${SEED}" DIFF_UPSTREAM_OUT="${BUILD_DIR}/probe_d.json" \
    frama-c -load-module ./diff_probe_upstream.cmxs > probe_d.log 2>&1 \
    || { tail -n 30 probe_d.log >&2; harness_failure "Part D probe execution failed"; }
  grep '^\[diff-D\]' probe_d.log || true

  # Part E: Standalone native executable covering all 148 ops + oracle + mutants
  ocamlfind ocamlopt -package zarith -w +a-4-9-26-27-32..42-44-45-69-70 \
    -linkpkg zarith_shim.cmx wp_qed_diff_rocq.cmx diff_probe_extracted.ml \
    -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  DIFF_SEED="${SEED}" \
    DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" \
    DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    ./diff_probe_extracted > probe_e.log 2>&1 \
    || { tail -n 30 probe_e.log >&2; harness_failure "Part E probe execution failed"; }
  grep '^\[diff-E\]' probe_e.log || true
)

[[ -s "${BUILD_DIR}/probe_d.json" ]] || harness_failure "Part D wrote no probe_d.json"
[[ -s "${BUILD_DIR}/probe_e.json" ]] || harness_failure "Part E wrote no probe_e.json"

# ---------------------------------------------------------------------------
# Parts A (facts), B, C, and final diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" \
  --probe-d "${BUILD_DIR}/probe_d.json" \
  --probe-e "${BUILD_DIR}/probe_e.json" \
  --live-dir "${SCRIPT_DIR}/live" \
  --build "${BUILD_DIR}" \
  --out "${OUT_FILE}" \
  --jobs "${JOBS}" \
  --seed "${SEED}" || rc=$?

[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
