#!/usr/bin/env bash
# Differential probe: live Frama-C 34.0~beta Mthread (-eva -mthread) and
# extracted, verified Mthread_core_rocq against real C99 + POSIX pthreads
# interleaving executions (Parts A-E):
#   A. 4-way C99 + pthreads interleaving oracle (gcc/clang, -O2/-O0,
#      -std=c99 -Wall -Wextra -Werror -pthread) + ASan/UBSan clean, byte-identical;
#   B. live replay of all 9 confirmed Frama-C 34.0~beta Mthread soundness
#      defects (#95-#103) plus control runs;
#   C. 40 seeded multithreaded C99 snippets (4-way + ASan/UBSan clean),
#      analyzed under default -eva -mthread and -eva-slevel 8;
#   D. direct OCaml checks on live Eva__Mt_register.{Mutex,Thread};
#   E. extracted verified Mthread_core_rocq (all 111 api_* ops): lattice/
#      algebraic laws, 240 randomized concrete interleaving checks, contrast
#      vs faithful _upstream bug models on all 9 defects, and no-inject mutant.
#
# Runs inside framac-analysis:latest, offline. Writes DIFF_OUT (default
# diff/diff_report.json). Exit code: 0 when passed, 1 when failed, 2 on
# harness/build failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_mthread_oracle.c"
ROCQ_EXTRACTED_DIR="${MTHREAD_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_SNIPPETS="${DIFF_SNIPPETS:-40}"
export DIFF_SINGLE_TIMEOUT="${DIFF_SINGLE_TIMEOUT:-60}"
export FRAMAC_VERSION="$(frama-c -version)"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 16 ]]; then JOBS=16; fi

for required in "${DIFF_PROBE_ML}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/mthread_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/mthread_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/mthread_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

echo "[diff] Part A: building and running 4-way C99 + pthreads oracle (gcc + clang, -O2 and -O0)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror -pthread "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    timeout 60 "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "four-way oracle disagreement (gcc_O2 against ${other})"
done

echo "[diff] Part A: ASan + UBSan check on C99 + pthreads oracle..."
clang -std=c99 -O1 -g -Wall -Wextra -Werror -pthread -fsanitize=address,undefined -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_san" || harness_failure "oracle sanitizer build failed"
ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1 timeout 60 "${BUILD_DIR}/c99_san" \
  > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle sanitizer run failed"; }
[[ ! -s "${BUILD_DIR}/c99_san.err" ]] || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle sanitizer stderr non-empty"; }
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "oracle sanitizer output differs from gcc -O2"
echo "[diff] C99 + pthreads oracle: 4-way + ASan/UBSan agree byte-for-byte on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

grep -oE '^val api_[A-Za-z0-9_]+' "${ROCQ_EXTRACTED_DIR}/mthread_core_rocq.mli" | sed 's/^val //' \
  > "${BUILD_DIR}/api_ops.txt"
export DIFF_API_OPS_FILE="${BUILD_DIR}/api_ops.txt"
echo "[diff] Extraction exports $(wc -l < "${BUILD_DIR}/api_ops.txt") api_* operations."

cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
cp "${C99_ORACLE_C}" "${BUILD_DIR}/c99_mthread_oracle.c"
cp "${ZARITH_SHIM_ML}" "${ROCQ_EXTRACTED_DIR}/mthread_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/mthread_core_rocq.mli" "${BUILD_DIR}/"

cd "${BUILD_DIR}"

echo "[diff] Compiling extracted Mthread_core_rocq and diff_probe.ml against OCaml $(ocamlopt -version)..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
  || harness_failure "zarith_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -w -a -c mthread_core_rocq.mli mthread_core_rocq.ml \
  || harness_failure "extracted mthread_core_rocq does not compile"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe.ml does not compile"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx mthread_core_rocq.cmx diff_probe.cmx -o diff_probe.cmxs \
  || harness_failure "diff_probe.cmxs does not link"

printf 'int main(void) { return 0; }\n' > dummy.c

echo "[diff] Generating live-defect reproducers and seeded snippets (seed ${DIFF_SEED})..."
DIFF_STAGE=gen frama-c -no-unicode -mthread -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c 2>&1 | grep '^\[diff\]' || true
for generated in snippets.c runs.txt snippet_count.txt repro_files.txt; do
  [[ -s "${generated}" ]] || harness_failure "stage gen did not write ${generated}"
done

echo "[diff] Part C: building and running generated snippets oracle (4-way + ASan/UBSan)..."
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
echo "[diff] Snippets oracle: 4-way + ASan/UBSan agree on $(wc -l < snip_gcc_O2.txt) snippet specs."

echo "[diff] Parts B & C: running $(wc -l < runs.txt) Frama-C -eva -mthread jobs (${JOBS} parallel, $(frama-c -version))..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

echo "[diff] Checking Parts A-D and running Part E extracted Mthread_core_rocq differential suite..."
rm -f "${OUT_FILE}"
rc=0
DIFF_STAGE=check frama-c -no-unicode -mthread -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c \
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
