#!/usr/bin/env bash
# Differential validation of LogicEvalExt_core against real C executions and
# the installed Frama-C 34.0~beta, in five parts:
#   A. C99 oracle: gcc and clang at -O2 and -O0 agree byte for byte, and the
#      ASan/UBSan build agrees and is clean (this script); its facts are
#      checked by diff_runner.py;
#   B. live reproducers of the catalogued defects, with controls, variants
#      and native runs (diff_runner.py);
#   C. seeded ACSL snippets on floats, lifetime, loops and contracts, true by
#      construction, in two analysis configurations (diff_runner.py);
#   D. direct OCaml checks of the extracted operations against the installed
#      Fval and Ival (diff_probe.ml, loaded into frama-c);
#   E. replay of the extracted Logic_eval_ext_core_rocq on random concrete
#      instances, mutants and the negative witnesses (diff_probe.ml).
#
# Runs inside framac-analysis:latest, offline.  All work happens in a scratch
# directory; the only file written outside it is the report (default:
# diff_report.json next to this script).
#
# Exit code: 0 passed, 1 failed (a property of the report), 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${LOGIC_EVAL_EXT_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/logic-eval-ext-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 2)}"
SEED="${DIFF_SEED:-42}"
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
# Part A: C99 oracle, four ways plus sanitizers
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_logic_eval_ext_oracle.c"
for cc in gcc clang; do
  for opt in O2 O0; do
    # shellcheck disable=SC2086
    "${cc}" ${CFLAGS_STRICT} "-${opt}" "${ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" -lm \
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
clang ${CFLAGS_STRICT} ${SAN_FLAGS} "${ORACLE_C}" -o "${BUILD_DIR}/c99_san" -lm \
  || harness_failure "oracle sanitizer build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || harness_failure "oracle triggered a sanitizer"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "sanitizer build of the oracle disagrees"
echo "[diff] C99 oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree byte for byte on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines; ASan/UBSan clean."

# ---------------------------------------------------------------------------
# Parts D and E: extracted core + shims + diff_probe.ml as a Frama-C module
# ---------------------------------------------------------------------------
cp "${SCRIPT_DIR}/diff_probe.ml" "${ROCQ_DIR}/zarith_shim.ml" "${ROCQ_DIR}/float_shim.ml" \
  "${ROCQ_DIR}/float_shim_stubs.c" \
  "${ROCQ_DIR}/extracted/logic_eval_ext_core_rocq.ml" \
  "${ROCQ_DIR}/extracted/logic_eval_ext_core_rocq.mli" "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  OCAML_INC="$(ocamlc -where)"
  gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror \
    -I "${OCAML_INC}" -c float_shim_stubs.c -o float_shim_stubs.o \
    || harness_failure "float_shim_stubs.c does not compile"
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml float_shim.ml \
    || harness_failure "the shims do not compile"
  ocamlfind ocamlopt -package zarith -w -a -c logic_eval_ext_core_rocq.mli logic_eval_ext_core_rocq.ml \
    || harness_failure "extracted core does not compile"
  ocamlfind ocamlopt -package frama-c.kernel,zarith -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
    || harness_failure "diff_probe.ml does not compile"
  ocamlfind ocamlopt -package frama-c.kernel,zarith -shared zarith_shim.cmx float_shim.cmx \
    logic_eval_ext_core_rocq.cmx diff_probe.cmx float_shim_stubs.o -cclib -lm -o diff_probe.cmxs \
    || harness_failure "diff_probe.cmxs does not link"
  DIFF_SEED="${SEED}" DIFF_PROBE_OUT="${BUILD_DIR}/probe_de.json" \
    frama-c -no-autoload-plugins -load-module ./diff_probe.cmxs > probe.log 2>&1 \
    || { tail -n 30 probe.log >&2; harness_failure "the probe did not run"; }
  grep '^\[diff\]' probe.log || true
)
[[ -s "${BUILD_DIR}/probe_de.json" ]] || harness_failure "the probe wrote no report"

# ---------------------------------------------------------------------------
# Parts A (facts), B and C, and the report
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_runner.py" \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" \
  --probe "${BUILD_DIR}/probe_de.json" \
  --repro-dir "${SCRIPT_DIR}/reproducers" \
  --build "${BUILD_DIR}" \
  --out "${OUT_FILE}" \
  --jobs "${JOBS}" \
  --seed "${SEED}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_runner.py wrote no report (exit code ${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
