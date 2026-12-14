#!/usr/bin/env bash
# Five-part differential validation and C99 oracle suite for Rte_core:
#   Part A: UB-free C99 ground-truth oracle (c99_rte_oracle.c) compiled 4 ways
#           (gcc/clang x -O0/-O2, -std=c99 -ffp-contract=off -frounding-math
#           -Wall -Wextra -Werror), byte-identical output, plus a gcc
#           ASan+UBSan build with no report (clang's sanitizer runtimes are
#           not installed in the image).
#   Part B: every live Frama-C RTE defect reproducer and its control
#           (diff/live/): frama-c -rte expectations, WP goal status where
#           relevant, and a gcc ASan+UBSan run as C99 ground truth.
#   Part C: seeded programs (seeded_programs.py): live frama-c -rte alarms
#           against the extracted upstream and verified models statement by
#           statement, and every run of every program against gcc
#           ASan+UBSan (three-way: live, model, sanitizers).
#   Part D: direct OCaml probe loaded into live Frama-C (RteGen.Visit,
#           Alarms.create_predicate) on probe_cases.c, compared with the
#           extracted model on the same statements.
#   Part E: native harness over the extracted Rte_core_rocq (oracle replay,
#           exported operations, property sweeps, intentional mutants).
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev (Bromine); framac-analysis:latest is not available on this
# host). Writes diff_report.json. Exit code: 0 passed, 1 failed, 2 harness
# failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${RTE_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/rte-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 4)}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-40}"
STMTS="${DIFF_STMTS:-25}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
CFLAGS_STRICT="-std=c99 -ffp-contract=off -frounding-math -Wall -Wextra -Werror"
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
ORACLE_C="${SCRIPT_DIR}/c99_rte_oracle.c"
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
# Extracted model: compile once
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
mkdir -p "${PC}/corpus" "${PC}/live" "${PC}/san"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}/corpus" --count "${PROGRAMS}" --stmts "${STMTS}" --seed "${SEED}" \
  || harness_failure "Part C generation failed"
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/rte_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/rte_core_rocq.mli" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${SCRIPT_DIR}/probe_cases.c" \
   "${PC}/corpus/partc_corpus.ml" \
   "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c rte_core_rocq.mli rte_core_rocq.ml \
    || harness_failure "rte_core_rocq failed to compile"

  # Part C model side
  ocamlfind ocamlopt -package zarith -w -a -c partc_corpus.ml || harness_failure "partc_corpus.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx rte_core_rocq.cmx partc_corpus.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ./partc_model > "${PC}/model.jsonl" || harness_failure "partc_model failed"

  # Part D: live probe
  ocamlfind ocamlopt -package frama-c.kernel,frama-c-rtegen.core -w "${OCAML_WARN}" \
    -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs || harness_failure "diff_probe_upstream.cmxs failed to build"
  DIFF_UPSTREAM_OUT="${BUILD_DIR}/probe_d.json" \
    frama-c -machdep gcc_x86_64 probe_cases.c -load-module ./diff_probe_upstream.cmxs > probe_d.log 2>&1 \
    || { tail -n 30 probe_d.log >&2; harness_failure "Part D probe execution failed"; }
  grep '^\[diff-D\]' probe_d.log || true

  # Part E: extracted harness
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx rte_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    ./diff_probe_extracted > probe_e.log 2>&1 \
    || { tail -n 30 probe_e.log >&2; harness_failure "Part E probe execution failed"; }
  grep '^\[diff-E\]' probe_e.log | head -n 20 || true
)
[[ -s "${BUILD_DIR}/probe_d.json" ]] || harness_failure "Part D wrote no probe_d.json"
[[ -s "${BUILD_DIR}/probe_e.json" ]] || harness_failure "Part E wrote no probe_e.json"

# ---------------------------------------------------------------------------
# Part C: live frama-c -rte and gcc ASan+UBSan on every seeded program
# ---------------------------------------------------------------------------
partc_one() {
  local c="$1" n flags runs j
  n="$(basename "${c}" .c)"
  flags="$(python3 -I -c "import json,sys;print([p['framac_flags'] for p in json.load(open(sys.argv[1])) if p['name']==sys.argv[2]][0])" \
    "${PC}/corpus/partc_meta.json" "${n}")"
  runs="$(python3 -I -c "import json,sys;print([p['runs'] for p in json.load(open(sys.argv[1])) if p['name']==sys.argv[2]][0])" \
    "${PC}/corpus/partc_meta.json" "${n}")"
  # shellcheck disable=SC2086
  frama-c -rte ${flags} "${c}" -print -no-unicode > "${PC}/live/${n}.txt" 2>&1 || true
  gcc -std=c99 -O0 -g -ffp-contract=off -fsanitize=address,undefined,float-cast-overflow \
    -fno-sanitize-recover=all "${c}" "${PC}/corpus/main_${n}.c" -o "${PC}/bin_${n}" 2> /dev/null \
    || { echo "build failed" > "${PC}/san/${n}_build.txt"; return 0; }
  for ((j = 0; j < runs; j++)); do
    if ASAN_OPTIONS=detect_leaks=0 "${PC}/bin_${n}" "${j}" > "${PC}/san/${n}_${j}.txt" 2>&1; then
      echo "EXIT 0" >> "${PC}/san/${n}_${j}.txt"
    fi
  done
}
export -f partc_one
export PC
find "${PC}/corpus" -maxdepth 1 -name 'prog*.c' -print0 | xargs -0 -n 1 -P "${JOBS}" bash -c 'partc_one "$0"'
if ls "${PC}"/san/*_build.txt > /dev/null 2>&1; then
  harness_failure "a seeded program failed to build"
fi
rc_c=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}/corpus" "${PC}/live" "${PC}/san" "${PC}/model.jsonl" \
  "${BUILD_DIR}/partc.json" || rc_c=$?
[[ -s "${BUILD_DIR}/partc.json" ]] || harness_failure "Part C wrote no partc.json (rc=${rc_c})"

# ---------------------------------------------------------------------------
# Parts A (facts), B, D, E and diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --build "${BUILD_DIR}" --seed "${SEED}" --jobs "${JOBS}" \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" --partc "${BUILD_DIR}/partc.json" \
  --probe-d "${BUILD_DIR}/probe_d.json" --probe-e "${BUILD_DIR}/probe_e.json" \
  --live-dir "${SCRIPT_DIR}/live" --image "${IMAGE}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
