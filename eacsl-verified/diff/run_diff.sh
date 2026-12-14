#!/usr/bin/env bash
# Five-part differential validation and C99 oracle suite for Eacsl_core:
#   Part A: UB-free C99 ground-truth oracle compiled 4 ways (gcc/clang x -O0/-O2,
#           -std=c99 -ffp-contract=off -frounding-math -Wall -Wextra -Werror),
#           byte-identical output, plus a gcc ASan+UBSan build with no report
#           (clang's sanitizer runtimes are not installed in the image).
#   Part B: every live Frama-C E-ACSL defect reproducer and its control
#           (diff/live/), built with e-acsl-gcc and run.
#   Part C: seeded UB-free C99 programs with true and false non-blocking
#           checks; live outcome versus exact Python truth versus the extracted
#           api_eval_pred (three-way).
#   Part D: direct OCaml probe loaded into live Frama-C (Floating_point.pretty,
#           Ival.c_rem) and structural signatures of every defect in the
#           generated C and the E-ACSL runtime sources.
#   Part E: native harness over the extracted Eacsl_core_rocq (all exported
#           operations, oracle records, live model agreement, randomized
#           sweeps, intentional mutants).
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev; framac-analysis:latest is not available on this host).
# Writes diff_report.json. Exit code: 0 passed, 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${EACSL_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/eacsl-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 4)}"
SEED="${DIFF_SEED:-42}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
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
# e-acsl-gcc wiring (the script is shipped uninstalled in the source tree)
# ---------------------------------------------------------------------------
FRAMAC_SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
SHARE="$(frama-c -print-share-path)/e-acsl"
EACSL_LIB="$(ocamlfind query frama-c-e-acsl 2>/dev/null || true)"
[[ -n "${EACSL_LIB}" ]] || EACSL_LIB="$(dirname "$(frama-c -print-lib-path)")/frama-c-e-acsl"
mkdir -p "${BUILD_DIR}/eacsl/bin" "${BUILD_DIR}/eacsl/lib"
cp "${FRAMAC_SRC}/plugins/e-acsl/scripts/e-acsl-gcc" "${BUILD_DIR}/eacsl/bin/e-acsl-gcc" \
  || harness_failure "e-acsl-gcc script not found under ${FRAMAC_SRC}"
ln -sfn "${EACSL_LIB}" "${BUILD_DIR}/eacsl/lib/frama-c-e-acsl"
[[ -f "${BUILD_DIR}/eacsl/lib/frama-c-e-acsl/libeacsl-dlmalloc.a" ]] \
  || harness_failure "libeacsl-dlmalloc.a not found in ${EACSL_LIB}"
EACSL_GCC="${BUILD_DIR}/eacsl/bin/e-acsl-gcc"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 4-way byte-identical + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_eacsl_oracle.c"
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
gcc ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" -lm \
  || harness_failure "oracle ASan/UBSan build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { cat "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle triggered ASan/UBSan"; }
if [[ -s "${BUILD_DIR}/c99_san.err" ]]; then
  cat "${BUILD_DIR}/c99_san.err" >&2
  harness_failure "oracle produced sanitizer output"
fi
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "ASan/UBSan oracle output disagrees with gcc_O2"
echo "[diff-A] 4-way C99 oracle + ASan/UBSan clean and byte-identical ($(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines)."

# ---------------------------------------------------------------------------
# Part C preparation (case module for the extracted harness)
# ---------------------------------------------------------------------------
python3 -I "${SCRIPT_DIR}/diff_driver.py" prepare --build "${BUILD_DIR}" --seed "${SEED}" \
  || harness_failure "Part C preparation failed"

# ---------------------------------------------------------------------------
# Parts D and E: OCaml probes
# ---------------------------------------------------------------------------
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/eacsl_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/eacsl_core_rocq.mli" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c eacsl_core_rocq.mli eacsl_core_rocq.ml \
    || harness_failure "eacsl_core_rocq failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c seeded_cases.ml || harness_failure "seeded_cases.ml failed to compile"

  ocamlfind ocamlopt -package frama-c.kernel,zarith -w +a-4-9-26-27-32..42-44-45-69-70 \
    -c diff_probe_upstream.ml || harness_failure "diff_probe_upstream.ml failed to compile"
  ocamlfind ocamlopt -package frama-c.kernel,zarith -shared zarith_shim.cmx eacsl_core_rocq.cmx \
    diff_probe_upstream.cmx -o diff_probe_upstream.cmxs || harness_failure "diff_probe_upstream.cmxs failed to link"
  DIFF_SEED="${SEED}" DIFF_UPSTREAM_OUT="${BUILD_DIR}/probe_d.json" \
    frama-c -load-module ./diff_probe_upstream.cmxs > probe_d.log 2>&1 \
    || { tail -n 30 probe_d.log >&2; harness_failure "Part D probe execution failed"; }
  grep '^\[diff-D\]' probe_d.log || true

  ocamlfind ocamlopt -package zarith -w +a-4-9-26-27-32..42-44-45-69-70 -linkpkg \
    zarith_shim.cmx eacsl_core_rocq.cmx seeded_cases.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    ./diff_probe_extracted > probe_e.log 2>&1 \
    || { tail -n 30 probe_e.log >&2; harness_failure "Part E probe execution failed"; }
  grep '^\[diff-E\]' probe_e.log | head -n 20 || true
)
[[ -s "${BUILD_DIR}/probe_d.json" ]] || harness_failure "Part D wrote no probe_d.json"
[[ -s "${BUILD_DIR}/probe_e.json" ]] || harness_failure "Part E wrote no probe_e.json"

# ---------------------------------------------------------------------------
# Parts A (facts), B, C, D (structural) and diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --build "${BUILD_DIR}" --seed "${SEED}" --jobs "${JOBS}" \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" \
  --probe-d "${BUILD_DIR}/probe_d.json" --probe-e "${BUILD_DIR}/probe_e.json" \
  --live-dir "${SCRIPT_DIR}/live" --eacsl-gcc "${EACSL_GCC}" --share "${SHARE}" \
  --image "${IMAGE}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
