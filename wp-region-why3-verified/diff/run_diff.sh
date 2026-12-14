#!/usr/bin/env bash
# Five-part differential validation suite for WpRegionWhy3_core:
#   Part A: UB-free C99 ground-truth oracle (c99_wrw_oracle.c: truncated
#           division, integer conversions, shifts, bitwise operations,
#           little-endian byte codec via memcpy, byte-range overlap and
#           inclusion on concrete arrays, memcpy, list repetition) compiled 4
#           ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror),
#           byte-identical output, plus a gcc ASan+UBSan build with no report.
#   Part B: every live Frama-C reproducer and its control
#           (diff/live/manifest.json) on a scratch copy of diff/live, plus the
#           C99 execution witnesses (gcc ASan+UBSan and clang -O2).
#   Part C: seeded straight-line pointer programs (seeded_programs.py): gcc
#           ASan+UBSan run-time targets (ground truth), the extracted model
#           (api_exec_target, api_may_alias, api_may_alias_upstream) and live
#           frama-c -alias (three-way).
#   Part D: OCaml probe loaded into live Frama-C (diff_probe_upstream.ml):
#           the Alias API queried in-process on every seeded program and on
#           the Alias reproducers, compared with the CLI and the model.
#   Part E: native harness over the extracted Wp_region_why3_core_rocq
#           (diff_probe_extracted.ml): oracle replay, model witnesses of every
#           defect, seeded soundness sweeps, mutants, api coverage.
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev (Bromine)). Writes diff_report.json. Exit code: 0 passed,
# 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${WRW_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/wrw-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-40}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
PARTS="${DIFF_PARTS:-ABCDE}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: C99 oracle, 4-way byte-identical + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_wrw_oracle.c"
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
if [[ "${PARTS}" == *B* ]]; then
  rm -rf "${BUILD_DIR}/live"
  cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
  python3 -I "${SCRIPT_DIR}/diff_driver.py" partb "${BUILD_DIR}/live" "${BUILD_DIR}/partb.json" \
    || harness_failure "Part B driver failed"
fi

# ---------------------------------------------------------------------------
# Extracted model, Part C model side, Part D probe build, Part E harness
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
mkdir -p "${PC}/corpus" "${PC}/live" "${PC}/san" "${PC}/probe"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}/corpus" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C generation failed"
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/wp_region_why3_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/wp_region_why3_core_rocq.mli" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${PC}/corpus/partc_corpus.ml" \
   "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c wp_region_why3_core_rocq.mli wp_region_why3_core_rocq.ml \
    || harness_failure "wp_region_why3_core_rocq failed to compile"

  # Part C model side
  ocamlfind ocamlopt -package zarith -w -a -c partc_corpus.ml || harness_failure "partc_corpus.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx wp_region_why3_core_rocq.cmx partc_corpus.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ./partc_model > "${PC}/model.jsonl" || harness_failure "partc_model failed"

  # Part D: live in-process Alias probe
  ocamlfind ocamlopt -package frama-c.kernel,frama-c-alias.core -w "${OCAML_WARN}" \
    -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs || harness_failure "diff_probe_upstream.cmxs failed to build"

  # Part E: extracted harness
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx wp_region_why3_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  rm -f "${BUILD_DIR}/probe_e.json"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    ./diff_probe_extracted > probe_e.log 2>&1 || true
  grep '^\[diff-E\]' probe_e.log | head -n 20 || true
)
[[ -s "${BUILD_DIR}/probe_e.json" ]] || { tail -n 30 "${BUILD_DIR}/probe_e.log" >&2; harness_failure "Part E wrote no probe_e.json"; }
if [[ "${PARTS}" != *C* ]]; then
  echo "[diff] DIFF_PARTS=${PARTS}: stopping after Parts A/E."
  exit 0
fi

# ---------------------------------------------------------------------------
# Part C: live frama-c -alias and gcc ASan+UBSan on every seeded program;
# Part D: the in-process probe on the same programs and the Alias reproducers
# ---------------------------------------------------------------------------
partc_one() {
  local c="$1" n
  n="$(basename "${c}" .c)"
  (cd "$(dirname "${c}")" && timeout 600 frama-c -alias -alias-verbose 1 "$(basename "${c}")") > "${PC}/live/${n}.txt" 2>&1 || true
  (cd "$(dirname "${c}")" && DIFF_D_OUT="${PC}/probe/${n}.jsonl" DIFF_D_NAME="${n}.c" \
     timeout 600 frama-c "$(basename "${c}")" -load-module "${BUILD_DIR}/diff_probe_upstream.cmxs") \
     > "${PC}/probe/${n}.log" 2>&1 || true
  if gcc -std=c99 -O0 -g -fsanitize=address,undefined -fno-sanitize-recover=all "${c}" -o "${PC}/bin_${n}" 2> /dev/null; then
    ASAN_OPTIONS=detect_leaks=0 "${PC}/bin_${n}" > "${PC}/san/${n}.txt" 2>&1 || true
  else
    echo "build failed" > "${PC}/san/${n}.txt"
  fi
}
export -f partc_one
export PC BUILD_DIR
find "${PC}/corpus" -maxdepth 1 -name 'prog_*.c' -print0 | xargs -0 -n 1 -P "${JOBS}" bash -c 'partc_one "$0"'
for f in bug_alias_a5.c bug_alias_a5b.c bug_alias_a6.c bug_alias_a7.c bug_alias_a8.c bug_alias_a10.c \
         ctl_alias_a5.c ctl_alias_a6.c ctl_alias_a7.c ctl_alias_a8.c ctl_alias_a10.c; do
  (cd "${SCRIPT_DIR}/live" && DIFF_D_OUT="${PC}/probe/${f%.c}.jsonl" DIFF_D_NAME="${f}" \
     timeout 600 frama-c -no-variadic-translation "${f}" -load-module "${BUILD_DIR}/diff_probe_upstream.cmxs") \
     > "${PC}/probe/${f%.c}.log" 2>&1 || true
done
cat "${PC}"/probe/*.jsonl > "${PC}/probe/probe_d.jsonl" 2> /dev/null || true

rc_c=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}/corpus" "${PC}/live" "${PC}/san" "${PC}/model.jsonl" \
  "${BUILD_DIR}/partc.json" || rc_c=$?
[[ -s "${BUILD_DIR}/partc.json" ]] || harness_failure "Part C wrote no partc.json (rc=${rc_c})"
python3 -I "${SCRIPT_DIR}/diff_driver.py" partd "${PC}/corpus" "${PC}/probe" "${BUILD_DIR}/partc.json" \
  "${BUILD_DIR}/partd.json" || harness_failure "Part D driver failed"
if [[ "${PARTS}" != *B* ]]; then
  echo "[diff] DIFF_PARTS=${PARTS}: no Part B, no report."
  exit 0
fi

# ---------------------------------------------------------------------------
# diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" --partb "${BUILD_DIR}/partb.json" --partc "${BUILD_DIR}/partc.json" \
  --partd "${BUILD_DIR}/partd.json" --probe-e "${BUILD_DIR}/probe_e.json" \
  --image "${IMAGE}" --seed "${SEED}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
