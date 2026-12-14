#!/usr/bin/env bash
# Five-part differential validation suite for AcslTyping_core:
#   Part A: UB-free C99 ground-truth oracle (c99_acsl_oracle.c: truncated
#           division/remainder, conversions to _Bool and to the integer
#           kinds, xor truth table, double/float literal facts) compiled
#           4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror),
#           byte-identical output, plus a gcc ASan+UBSan build with no
#           report.
#   Part B: every live Frama-C defect reproducer and its control
#           (diff/live/manifest.json) on a scratch copy of diff/live, plus the
#           C99 execution witnesses (gcc ASan+UBSan and clang -O2).
#   Part C: seeded ACSL assertions over constants (seeded_programs.py):
#           gcc ASan+UBSan execution of the equivalent C expression (ground
#           truth), the extracted model's verdict (partc_model.ml) and live
#           frama-c -wp / -print (three-way); every live soundness
#           disagreement must be explained by a known defect.
#   Part D: OCaml probe loaded into the live kernel (diff_probe_upstream.ml):
#           Logic_const connectives, Logic_utils.constFoldTermToInt,
#           numeric_coerce and is_same_behavior against the model's
#           _upstream (must agree) and verified (must differ exactly on the
#           defect inputs) operations.
#   Part E: native harness over the extracted Acsl_typing_core_rocq
#           (diff_probe_extracted.ml): oracle replay, model witnesses of every
#           defect, seeded sweeps of the proved theorems, mutants, coverage
#           of every exported api_* operation.
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev (Bromine)). Writes diff_report.json. Exit code: 0 passed,
# 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${ACSL_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/acsl-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-40}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3 timeout; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 4-way byte-identical + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_acsl_oracle.c"
for cc in gcc clang; do
  for opt in O0 O2; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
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
gcc ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" \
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
# Part B: live reproducers and controls on a scratch copy of diff/live
# ---------------------------------------------------------------------------
rm -rf "${BUILD_DIR}/live"
cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
python3 -I "${SCRIPT_DIR}/diff_driver.py" partb "${BUILD_DIR}/live" "${BUILD_DIR}/partb.json" \
  || harness_failure "Part B driver failed"

# ---------------------------------------------------------------------------
# Extracted model, Part C model side, Part D probe, Part E harness
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
mkdir -p "${PC}/corpus" "${PC}/wp" "${PC}/print" "${PC}/san"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}/corpus" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C/D generation failed"
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/acsl_typing_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/acsl_typing_core_rocq.mli" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c acsl_typing_core_rocq.mli acsl_typing_core_rocq.ml \
    || harness_failure "acsl_typing_core_rocq failed to compile"

  # Part C model side
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx acsl_typing_core_rocq.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ./partc_model "${PC}/corpus/partc_corpus.txt" > "${PC}/model.jsonl" || harness_failure "partc_model failed"

  # Part D: live probe
  ocamlfind ocamlopt -package frama-c.kernel -w "${OCAML_WARN}" \
    -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs || harness_failure "diff_probe_upstream.cmxs failed to build"
  # a trivial C file sets up the default x86_64 machdep (plain char signed)
  echo 'int main(void) { return 0; }' > probe_d_main.c
  DIFF_PARTD_IN="${PC}/corpus/partd_cases.txt" DIFF_UPSTREAM_OUT="${BUILD_DIR}/probe_d.json" \
    timeout 600 frama-c -load-module ./diff_probe_upstream.cmxs probe_d_main.c > probe_d.log 2>&1 \
    || { tail -n 30 probe_d.log >&2; harness_failure "Part D probe execution failed"; }
  grep '^\[diff-D\]' probe_d.log || true

  # Part E: extracted harness
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx acsl_typing_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_PARTD_IN="${PC}/corpus/partd_cases.txt" \
    DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" timeout 900 ./diff_probe_extracted > probe_e.log 2>&1 || true
  grep '^\[diff-E\]' probe_e.log | head -n 20 || true
)
[[ -s "${BUILD_DIR}/probe_d.json" ]] || harness_failure "Part D wrote no probe_d.json"
[[ -s "${BUILD_DIR}/probe_e.json" ]] || harness_failure "Part E wrote no probe_e.json"

# ---------------------------------------------------------------------------
# Part C: live frama-c -wp / -print and gcc ASan+UBSan on every program
# ---------------------------------------------------------------------------
partc_one() {
  local c="$1" n
  n="$(basename "${c}" .c)"
  (cd "$(dirname "${c}")" && timeout 300 frama-c -wp -wp-prover qed,alt-ergo -wp-timeout 8 -wp-par 1 -wp-cache none \
     -wp-session "${PC}/sess_${n}" "$(basename "${c}")" -then -report) > "${PC}/wp/${n}.txt" 2>&1 || true
  (cd "$(dirname "${c}")" && timeout 120 frama-c -no-unicode "$(basename "${c}")" -print) > "${PC}/print/${n}.txt" 2>&1 || true
  if gcc -std=c99 -O0 -g -DRUN -fsanitize=address,undefined -fno-sanitize-recover=all "${c}" -o "${PC}/bin_${n}" 2> /dev/null; then
    ASAN_OPTIONS=detect_leaks=0 "${PC}/bin_${n}" > "${PC}/san/${n}.txt" 2>&1 || true
  else
    echo "build failed" > "${PC}/san/${n}.txt"
  fi
}
export -f partc_one
export PC
find "${PC}/corpus" -maxdepth 1 -name 'prog_*.c' -print0 | xargs -0 -n 1 -P "${JOBS}" bash -c 'partc_one "$0"'
rc_c=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}/corpus" "${PC}/wp" "${PC}/print" "${PC}/san" "${PC}/model.jsonl" \
  "${BUILD_DIR}/partc.json" || rc_c=$?
[[ -s "${BUILD_DIR}/partc.json" ]] || harness_failure "Part C wrote no partc.json (rc=${rc_c})"

# ---------------------------------------------------------------------------
# diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" --partb "${BUILD_DIR}/partb.json" --partc "${BUILD_DIR}/partc.json" \
  --probe-d "${BUILD_DIR}/probe_d.json" --probe-e "${BUILD_DIR}/probe_e.json" \
  --ml "${BUILD_DIR}/acsl_typing_core_rocq.ml" --mli "${BUILD_DIR}/acsl_typing_core_rocq.mli" \
  --image "${IMAGE}" --seed "${SEED}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
