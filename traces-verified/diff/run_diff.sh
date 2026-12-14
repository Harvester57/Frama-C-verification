#!/usr/bin/env bash
# Differential probe: live Frama-C 34.0~beta traces domain (-eva-domains traces)
# and extracted, verified Traces_core_rocq against real C99 concrete execution
# traces (Parts A-E):
#   A. 4-way C99 concrete execution-trace oracle (gcc/clang, -O2/-O0,
#      -std=c99 -Wall -Wextra -Werror) + ASan/UBSan clean, byte-identical;
#      exact NFA trace acceptance on live Frama-C -eva-domains traces (default,
#      -eva-slevel 16, -eva-no-traces-unroll-loop, -eva-traces-unify-loop) and
#      extracted Traces_core_rocq;
#   B. Live replay of all 10 confirmed Frama-C 34.0~beta Traces_domain defects
#      (#72-#81) via CLI and OCaml Eva__Traces_domain.D API + contrast against
#      extracted Traces_core_rocq _upstream vs verified fixed models;
#   C. 40 seeded C99 snippets (4-way + ASan/UBSan clean) covering branches,
#      loops/widening, calls, recursion, Mem_exec, goto/break, specs, slevel,
#      checked on live Frama-C (-eva-domains traces default & -eva-slevel 8)
#      and extracted Traces_core_rocq;
#   D. All 111/111 exported api_* ops + randomized lattice & transfer law checks
#      on extracted Traces_core_rocq + direct live Eva__Traces_domain.D checks;
#   E. Cross-checks & stress tests: -eva-traces-dot export, -eva-traces-project
#      regeneration, nested loops/edge-cases, latent design contrasts, and
#      negative-mutant detection.
#
# Runs inside framac-analysis:latest, offline. Writes DIFF_OUT (default
# diff/diff_report.json). Exit code: 0 when passed, 1 when failed, 2 on
# harness/build failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_traces_oracle.c"
ROCQ_EXTRACTED_DIR="${TRACES_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-200}"
export DIFF_SINGLE_TIMEOUT="${DIFF_SINGLE_TIMEOUT:-45}"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 16 ]]; then JOBS=16; fi

for required in "${DIFF_PROBE_ML}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/traces_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/traces_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/traces_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

for tool in gcc clang ocamlfind frama-c; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done

echo "[diff] Part A: building and running 4-way C99 trace oracle (gcc + clang, -O2 and -O0)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "four-way oracle disagreement (gcc_O2 against ${other})"
done

echo "[diff] Part A: ASan + UBSan check on C99 trace oracle..."
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_san" || harness_failure "oracle sanitizer build failed"
ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1 "${BUILD_DIR}/c99_san" \
  > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle sanitizer run failed"; }
[[ ! -s "${BUILD_DIR}/c99_san.err" ]] || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle sanitizer stderr non-empty"; }
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "oracle sanitizer output differs from gcc -O2"
cp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/oracle_truth.txt"
echo "[diff] C99 oracle: 4-way + ASan/UBSan agree byte-for-byte on $(wc -l < "${BUILD_DIR}/oracle_truth.txt") lines."

grep -oE '^val api_[A-Za-z0-9_]+' "${ROCQ_EXTRACTED_DIR}/traces_core_rocq.mli" | sed 's/^val //' \
  > "${BUILD_DIR}/api_ops.txt"
export DIFF_API_OPS_FILE="${BUILD_DIR}/api_ops.txt"
echo "[diff] Extraction exports $(wc -l < "${BUILD_DIR}/api_ops.txt") api_* operations."

cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
cp "${C99_ORACLE_C}" "${BUILD_DIR}/c99_traces_oracle.c"
cp "${ZARITH_SHIM_ML}" "${ROCQ_EXTRACTED_DIR}/traces_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/traces_core_rocq.mli" "${BUILD_DIR}/"

cd "${BUILD_DIR}"
export DIFF_ORACLE_C="c99_traces_oracle.c"

echo "[diff] Compiling extracted Traces_core_rocq and diff_probe.ml against OCaml $(ocamlopt -version)..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
  || harness_failure "zarith_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -w -a -c traces_core_rocq.mli traces_core_rocq.ml \
  || harness_failure "extracted traces_core_rocq does not compile"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe.ml does not compile"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx traces_core_rocq.cmx diff_probe.cmx -o diff_probe.cmxs \
  || harness_failure "diff_probe.cmxs does not link"

printf 'int traces_diff_dummy(void) { return 0; }\n' > dummy.c

echo "[diff] Generating oracle harnesses, 40 seeded snippets, and live-defect reproducers (seed ${DIFF_SEED})..."
DIFF_STAGE=gen frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c 2>&1 | grep '^\[diff\]' || true
for generated in snippets.c runs.txt snippet_count.txt repro_files.txt dummy_ast.c; do
  [[ -s "${generated}" ]] || harness_failure "stage gen did not write ${generated}"
done

echo "[diff] Part C: building and running 40 seeded C99 snippets (4-way + ASan/UBSan)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror snippets.c -o "snip_${cc}_${opt}" \
      || harness_failure "snippet build failed (${cc} -${opt})"
    timeout 60 "./snip_${cc}_${opt}" > "snip_${cc}_${opt}.txt" \
      || harness_failure "snippet run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp "snip_gcc_O2.txt" "snip_${other}.txt" \
    || harness_failure "snippet outputs differ (gcc_O2 against ${other})"
done
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
  snippets.c -o snip_san || harness_failure "snippet sanitizer build failed"
ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1 timeout 60 ./snip_san \
  > snip_san.txt 2> snip_san.err || { head -n 20 snip_san.err >&2; harness_failure "snippet sanitizer run failed"; }
[[ ! -s snip_san.err ]] || { head -n 20 snip_san.err >&2; harness_failure "snippet sanitizer stderr non-empty"; }
cmp "snip_gcc_O2.txt" "snip_san.txt" || harness_failure "snippet sanitizer output differs"
cp snip_gcc_O2.txt snip_truth.txt
echo "[diff] Snippets: 4-way + ASan/UBSan agree on $(wc -l < snip_truth.txt) lines."

echo "[diff] Parts A, B, C, E: running $(wc -l < runs.txt) Frama-C jobs (${JOBS} parallel, $(frama-c -version))..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

echo "[diff] Checking Parts A-E and writing ${OUT_FILE}..."
rm -f "${OUT_FILE}"
rc=0
DIFF_STAGE=check frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy_ast.c \
  > probe_stdout.log 2> probe_stderr.log || rc=$?
grep '^\[diff\]' probe_stderr.log || true
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] probe stopped before writing a report (exit code ${rc}); last lines:" >&2
  tail -n 30 probe_stderr.log >&2 || true
  tail -n 30 probe_stdout.log >&2 || true
  exit 2
fi
echo "[diff] Report written to ${OUT_FILE} (probe exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
