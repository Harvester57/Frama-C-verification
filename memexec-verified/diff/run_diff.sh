#!/usr/bin/env bash
# Differential probe: live Frama-C 34.0~beta memexec, inout, recursion, and
# cross-domain call caching + extracted Memexec_core_rocq against C99 truth:
#   A. C99 memexec/recursion oracle built 4 ways (gcc/clang, -O2/-O0) + ASan/UBSan;
#   B. live frama-c -eva (memexec ON) vs -eva -eva-no-memexec on the 42 oracle
#      programs across -eva-unroll-recursive-calls {0,1,2,3}, -eva-slevel 10,
#      and domains {cvalue, octagon, octagon-through-calls, equality,
#      symbolic-locations, bitwise, gauges, taint, traces};
#   C. seeded generated interprocedural/recursive C99 snippets (4-way + ASan/UBSan);
#   D. direct OCaml checks of extracted Memexec_core_rocq (Inout_access,
#      Function_calls, diff_base_full_zone, expand_inputs_with_relations,
#      store/replay cache, recursion frame push/pop);
#   E. live replays of confirmed Frama-C 34.0~beta soundness defects (#32-#34).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_memexec_oracle.c"
ROCQ_EXTRACTED_DIR="${MEMEXEC_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-100}"
export DIFF_BATCH_TIMEOUT="${DIFF_BATCH_TIMEOUT:-240}"
export DIFF_SINGLE_TIMEOUT="${DIFF_SINGLE_TIMEOUT:-60}"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 16 ]]; then JOBS=16; fi

for required in "${DIFF_PROBE_ML}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/memexec_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/memexec_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/memexec_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

echo "[diff] Part A: building and running the C99 memexec oracle (gcc + clang, -O2 and -O0, ASan+UBSan)..."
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
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_san" \
  || harness_failure "oracle sanitizer build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "oracle sanitizer run failed"
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "oracle sanitizer output disagrees with gcc_O2"

echo "[diff] C99 oracle: 4-way + ASan/UBSan agree byte for byte on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
cp "${C99_ORACLE_C}" "${BUILD_DIR}/c99_memexec_oracle.c"
cp "${ZARITH_SHIM_ML}" "${ROCQ_EXTRACTED_DIR}/memexec_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/memexec_core_rocq.mli" "${BUILD_DIR}/"

cd "${BUILD_DIR}"
export DIFF_ORACLE_C="c99_memexec_oracle.c"

echo "[diff] Compiling extracted Memexec_core_rocq and diff_probe.ml against OCaml $(ocamlopt -version) and Frama-C..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml \
  || harness_failure "zarith_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -w -a -c memexec_core_rocq.mli memexec_core_rocq.ml \
  || harness_failure "extracted memexec_core_rocq does not compile"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe.ml does not compile"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx memexec_core_rocq.cmx diff_probe.cmx -o diff_probe.cmxs \
  || harness_failure "diff_probe.cmxs does not link"

printf 'int memexec_diff_dummy(void) { return 0; }\n' > dummy.c

echo "[diff] Generating oracle_harness.c, snippets.c, and live-defect reproducers (seed ${DIFF_SEED})..."
DIFF_STAGE=gen frama-c -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c 2>&1 | grep '^\[diff\]' || true
for generated in oracle_harness.c snippets.c runs.txt snippet_count.txt repro_files.txt; do
  [[ -s "${generated}" ]] || harness_failure "stage gen did not write ${generated}"
done

echo "[diff] Part C: building and running seeded snippets (gcc + clang, -O2 and -O0, ASan/UBSan)..."
SNIP_FLAGS="-std=c99 -w"
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" ${SNIP_FLAGS} "-${opt}" snippets.c -o "snip_${cc}_${opt}" \
      || harness_failure "snippet build failed (${cc} -${opt})"
    timeout 120 "./snip_${cc}_${opt}" > "snip_${cc}_${opt}.txt" \
      || harness_failure "snippet run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp "snip_gcc_O2.txt" "snip_${other}.txt" \
    || harness_failure "snippet outputs differ (gcc_O2 against ${other})"
done
cp snip_gcc_O2.txt snip_truth.txt
echo "[diff] Snippets: 4-way outputs agree on $(wc -l < snip_truth.txt) records."

clang ${SNIP_FLAGS} -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all snippets.c -o snip_san \
  || harness_failure "sanitizer build of snippets failed"
SNIPPETS="$(cat snippet_count.txt)"
: > snip_ub.txt
san_one() {
  local k="$1"
  if ! ASAN_OPTIONS=detect_leaks=0 timeout 30 ./snip_san "${k}" > "san_${k}.txt" 2> "san_${k}.err"; then
    echo "${k} sanitizer" > "san_${k}.bad"
  elif ! ./snip_gcc_O2 "${k}" | cmp -s - "san_${k}.txt"; then
    echo "${k} output" > "san_${k}.bad"
  fi
}
export -f san_one
seq 0 $((SNIPPETS - 1)) | xargs -P "${JOBS}" -I{} bash -c 'san_one {}'
for k in $(seq 0 $((SNIPPETS - 1))); do
  if [[ -f "san_${k}.bad" ]]; then cat "san_${k}.bad" >> snip_ub.txt; fi
done
echo "[diff] Snippets: sanitizer cross-check done, $(wc -l < snip_ub.txt) of ${SNIPPETS} dropped."

echo "[diff] Live defects: building and running reproducers concretely (gcc -O0, clang -O2, ASan/UBSan)..."
while read -r repro; do
  base="${repro%.c}"
  gcc -std=c99 -O0 -w "${repro}" -o "${base}.bin" || harness_failure "reproducer build failed (${repro})"
  timeout 30 "./${base}.bin" > "${base}.conc.txt" || true
  clang -std=c99 -O2 -w "${repro}" -o "${base}.clang" || harness_failure "reproducer build failed (${repro}, clang)"
  timeout 30 "./${base}.clang" > "${base}.clang.txt" || true
  cmp -s "${base}.conc.txt" "${base}.clang.txt" || harness_failure "reproducer outputs differ between gcc and clang (${repro})"
  clang -std=c99 -O1 -g -w -fsanitize=undefined,address -fno-sanitize-recover=all "${repro}" -o "${base}.san" \
    || harness_failure "reproducer sanitizer build failed (${repro})"
  ASAN_OPTIONS=detect_leaks=0 timeout 30 "./${base}.san" > /dev/null \
    || harness_failure "reproducer triggered sanitizer (${repro})"
done < repro_files.txt

echo "[diff] Parts B, C & Live Reproducers: $(wc -l < runs.txt) frama-c runs, ${JOBS} at a time ($(frama-c -version))..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

echo "[diff] Checking logs against concrete runs and running Parts D & E..."
rm -f "${OUT_FILE}"
rc=0
DIFF_STAGE=check frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c \
  > probe_stdout.log 2> probe_stderr.log || rc=$?
grep '^\[diff\]' probe_stderr.log || true
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] probe stopped before writing a report (exit code ${rc}); last lines of output:" >&2
  tail -n 30 probe_stderr.log >&2 || true
  tail -n 30 probe_stdout.log >&2 || true
  exit 2
fi
echo "[diff] Report written to ${OUT_FILE} (probe exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
