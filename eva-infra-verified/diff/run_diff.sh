#!/usr/bin/env bash
# Offline 5-part differential validation of EvaInfra_core inside framac-analysis:latest:
#   A. 4-way C99 oracle (gcc/clang x -O2/-O0) + ASan/UBSan clean;
#   B. Live reproducers + controls for all 14 confirmed defects (#140..#153);
#   C. Seeded generated C99 snippets (Results, Cvalue_queries, Red_statuses,
#      Widen, Eva_automata, builtins_misc), 4-way + ASan/UBSan + Frama-C Eva;
#   D. Direct OCaml API checks against Eva__Eva_ast, Eva__Eval_typ, Eva__Widen,
#      Eva__Results, Eva__Eva_results, Eva__Red_statuses (diff_probe.ml);
#   E. Extracted Eva_infra_core_rocq replay on oracle lines + all 14 contrasts.
#
# Exit code: 0 passed, 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${EVA_INFRA_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/evainfra-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 2)}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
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
# Part A: 4-way C99 oracle + ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_eva_infra_oracle.c"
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
    || harness_failure "four-way oracle disagreement (gcc_O2 vs ${other})"
done
# shellcheck disable=SC2086
clang ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" \
  || harness_failure "oracle sanitizer build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || harness_failure "oracle triggered a sanitizer"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "sanitizer oracle disagrees"
echo "[diff] Part A C99 oracle: 4-way + ASan/UBSan agree byte-for-byte on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

# ---------------------------------------------------------------------------
# Generate Part B & C inputs, compile + run Part C snippets 4-way + ASan/UBSan
# ---------------------------------------------------------------------------
cp "${SCRIPT_DIR}/diff_driver.py" "${SCRIPT_DIR}/diff_probe.ml" "${ROCQ_DIR}/zarith_shim.ml" \
  "${ROCQ_DIR}/extracted/eva_infra_core_rocq.ml" "${ROCQ_DIR}/extracted/eva_infra_core_rocq.mli" "${BUILD_DIR}/"
cd "${BUILD_DIR}"
python3 diff_driver.py gen "${BUILD_DIR}" || harness_failure "generation failed"

c_one() {
  local base="$1" cc opt
  for cc in gcc clang; do
    for opt in O2 O0; do
      # shellcheck disable=SC2086
      "${cc}" ${CFLAGS_STRICT} "-${opt}" "${base}.c" -o "${base}.${cc}_${opt}" || return 1
      timeout 20 "./${base}.${cc}_${opt}" > "${base}.${cc}_${opt}.txt" || return 1
    done
  done
  cmp -s "${base}.gcc_O2.txt" "${base}.gcc_O0.txt" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.clang_O2.txt" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.clang_O0.txt" || return 1
  # shellcheck disable=SC2086
  clang ${CFLAGS_STRICT} ${SAN_FLAGS} "${base}.c" -o "${base}.san" || return 1
  ASAN_OPTIONS=detect_leaks=0 timeout 20 "./${base}.san" > "${base}.san.txt" 2> "${base}.san.err" || return 1
  cmp -s "${base}.gcc_O2.txt" "${base}.san.txt" || return 1
  rm -f "${base}".gcc_O? "${base}".clang_O? "${base}".san
}
export -f c_one
export CFLAGS_STRICT SAN_FLAGS
xargs -P "${JOBS}" -I{} bash -c 'c_one {} || { echo "C snippet {} failed" >&2; exit 255; }' \
  < c_files.txt || harness_failure "a seeded C snippet failed 4-way/sanitizer checks"
echo "[diff] Part C concrete runs: $(wc -l < c_files.txt) seeded snippets 4-way + ASan/UBSan clean."

# ---------------------------------------------------------------------------
# Parts B and C: Frama-C CLI runs
# ---------------------------------------------------------------------------
DIFF_FRAMAC_VERSION="$(frama-c -version)"
export DIFF_FRAMAC_VERSION
echo "[diff] Parts B & C: $(wc -l < runs.txt) frama-c runs (${DIFF_FRAMAC_VERSION})..."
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
# Parts D and E: OCaml API probe + extracted Eva_infra_core_rocq replay
# ---------------------------------------------------------------------------
echo "[diff] Parts D & E: compiling extracted Eva_infra_core_rocq + diff_probe.ml..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed"
ocamlfind ocamlopt -package zarith -w -a -c eva_infra_core_rocq.mli eva_infra_core_rocq.ml \
  || harness_failure "eva_infra_core_rocq failed"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe.ml failed"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx eva_infra_core_rocq.cmx diff_probe.cmx \
  -o diff_probe.cmxs || harness_failure "diff_probe.cmxs link failed"

run_probe() {
  local stage="$1"
  shift
  DIFF_STAGE="${stage}" frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs "$@" \
    > "probe_${stage}.out" 2> "probe_${stage}.err" || true
  grep '^\[diff\]' "probe_${stage}.err" || true
}

run_probe ast_evaltyp probe_res.c
run_probe results probe_res.c
run_probe no_results -eva-no-results probe_res.c
run_probe callee probe_callee.c
run_probe roundtrip probe_rt.c
run_probe widen_top probe_widen_top.c
run_probe red_at b150_red_at.c
run_probe red_kglobal -warn-invalid-pointer probe_red_kglobal.c
run_probe part_e probe_res.c

for f in part_d_ast.json part_d_results.json part_d_nores.json part_d_callee.json \
         part_d_roundtrip.json part_d_widen_top.json part_d_red_at.json \
         part_d_red_kglobal.json part_e.json; do
  [[ -s "${f}" ]] || harness_failure "probe did not write ${f}"
done

# ---------------------------------------------------------------------------
# Assemble final diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 diff_driver.py report "${BUILD_DIR}" "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "no diff_report.json written"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
