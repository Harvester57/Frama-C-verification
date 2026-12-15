#!/usr/bin/env bash
# Differential verification suite for bitwise-offsm-verified (Parts A-E):
#   A. 4-way C99 oracle (gcc/clang, -O2/-O0, -std=c99 -Wall -Wextra -Werror) + Clang ASan/UBSan
#   B. Live frama-c -eva -eva-domains bitwise vs control on x86_64 (LE) and ppc_32 (BE)
#   C. >= 150 seeded C99 bit-manipulation snippets across gcc/clang, ASan/UBSan, LE & BE Eva
#   D. Direct OCaml sweeps against Eva__Offsm_value / Eva__Offsm_domain + live defects #35-#41, #17
#   E. Extracted Bitwise_offsm_diff_rocq (all 65 api_* ops + randomized concrete LE/BE + all 9 witnesses)
# Runs offline inside framac-analysis:latest. Writes DIFF_OUT (default diff/diff_report.json).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_bitwise_offsm_oracle.c"
ROCQ_EXTRACTED_DIR="${BITWISE_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
# The harness links bitwise_offsm_diff_rocq (rocq/ExtractDiff.v): the values Frama-C links
# (bitwise_offsm_rocq, rocq/Extract.v) and the operations no Frama-C file names, under the same
# directives.

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-160}"
export DIFF_BATCH_TIMEOUT="${DIFF_BATCH_TIMEOUT:-240}"
export DIFF_SINGLE_TIMEOUT="${DIFF_SINGLE_TIMEOUT:-60}"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 16 ]]; then JOBS=16; fi

for required in "${DIFF_PROBE_ML}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/bitwise_offsm_diff_rocq.ml" "${ROCQ_EXTRACTED_DIR}/bitwise_offsm_diff_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/bitwise_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

echo "[diff] Part A: building and running C99 oracle (gcc + clang, -O2 and -O0, plus Clang ASan/UBSan)..."
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_${cc}_${opt}" \
      || harness_failure "oracle build failed (${cc} -${opt})"
    "${BUILD_DIR}/c99_${cc}_${opt}" > "${BUILD_DIR}/c99_${cc}_${opt}.txt" \
      || harness_failure "oracle run failed (${cc} -${opt})"
  done
done
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_san" || harness_failure "oracle ASan/UBSan build failed"
ASAN_OPTIONS=detect_leaks=0 "${BUILD_DIR}/c99_san" > "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "oracle ASan/UBSan execution failed"
for other in gcc_O0 clang_O2 clang_O0 san; do
  cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_${other}.txt" \
    || harness_failure "oracle outputs differ (gcc_O2 vs ${other})"
done
echo "[diff] Part A oracle: 4-way + ASan/UBSan agree byte-for-byte on $(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

grep -oE '^val api_[A-Za-z0-9_]+' "${ROCQ_EXTRACTED_DIR}/bitwise_offsm_diff_rocq.mli" | sed 's/^val //' \
  | grep -v '^api_exported_ops$' > "${BUILD_DIR}/api_ops.txt"
export DIFF_API_OPS_FILE="${BUILD_DIR}/api_ops.txt"
echo "[diff] Extraction exports $(wc -l < "${BUILD_DIR}/api_ops.txt") api_* operations."

cp "${DIFF_PROBE_ML}" "${ROCQ_EXTRACTED_DIR}/bitwise_offsm_diff_rocq.ml" "${ROCQ_EXTRACTED_DIR}/bitwise_offsm_diff_rocq.mli" "${ZARITH_SHIM_ML}" "${BUILD_DIR}/"
cd "${BUILD_DIR}"

echo "[diff] Compiling Bitwise_offsm_diff_rocq + diff_probe.cmxs against Frama-C ($(frama-c -version))..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim compile failed"
ocamlfind ocamlopt -package zarith -w -a -c bitwise_offsm_diff_rocq.mli bitwise_offsm_diff_rocq.ml \
  || harness_failure "bitwise_offsm_diff_rocq compile failed"
ocamlfind ocamlopt -package "${PKGS}" -w +a-4-9-26-27-32..42-44-45-69-70 -c diff_probe.ml \
  || harness_failure "diff_probe compile failed"
ocamlfind ocamlopt -package "${PKGS}" -shared zarith_shim.cmx bitwise_offsm_diff_rocq.cmx diff_probe.cmx -o diff_probe.cmxs \
  || harness_failure "diff_probe.cmxs link failed"

printf 'int bitwise_diff_dummy(void) { return 0; }\n' > dummy.c

echo "[diff] Generating oracle_harness.c, snippets.c, reproducers, and runs.txt..."
DIFF_STAGE=gen frama-c -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c 2>&1 | grep '^\[diff\]' || true
for generated in oracle_harness.c snippets.c runs.txt snippet_count.txt repro_files.txt; do
  [[ -s "${generated}" ]] || harness_failure "stage gen missing ${generated}"
done

echo "[diff] Part C: compiling & checking snippets (gcc/clang -O2/-O0 + Clang ASan/UBSan)..."
SNIP_FLAGS="-std=gnu99 -w"
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" ${SNIP_FLAGS} "-${opt}" snippets.c -o "snip_${cc}_${opt}" \
      || harness_failure "snippets build failed (${cc} -${opt})"
    timeout 120 "./snip_${cc}_${opt}" > "snip_${cc}_${opt}.txt" \
      || harness_failure "snippets run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp snip_gcc_O2.txt "snip_${other}.txt" || harness_failure "snippet outputs disagree (gcc_O2 vs ${other})"
done
cp snip_gcc_O2.txt snip_truth.txt

clang ${SNIP_FLAGS} -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all snippets.c -o snip_san \
  || harness_failure "snippet sanitizer build failed"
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
echo "[diff] Snippets verified: $(wc -l < snip_truth.txt) lines, $(wc -l < snip_ub.txt) of ${SNIPPETS} UB-dropped."

echo "[diff] Building & running live reproducers concretely..."
while read -r repro; do
  base="${repro%.c}"
  gcc -std=c99 -O0 -w "${repro}" -o "${base}.bin" || harness_failure "repro build failed"
  timeout 30 "./${base}.bin" > "${base}.conc.txt" || true
  clang -std=c99 -O1 -g -w -fsanitize=undefined,address -fno-sanitize-recover=all "${repro}" -o "${base}.san" \
    || harness_failure "repro sanitizer build failed"
  ASAN_OPTIONS=detect_leaks=0 timeout 30 "./${base}.san" > /dev/null || harness_failure "repro triggered sanitizer"
done < repro_files.txt

echo "[diff] Parts B & C & Live Reproducers: running $(wc -l < runs.txt) Frama-C analyses in parallel..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

echo "[diff] Running Stage check (Parts A-E verification & diff_report.json emission)..."
rm -f "${OUT_FILE}"
rc=0
DIFF_STAGE=check frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe.cmxs dummy.c \
  > probe_stdout.log 2> probe_stderr.log || rc=$?
grep '^\[diff\]' probe_stderr.log || true
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] ERROR: probe exited ${rc} without writing ${OUT_FILE}" >&2
  tail -n 30 probe_stderr.log >&2 || true
  tail -n 30 probe_stdout.log >&2 || true
  exit 2
fi
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
