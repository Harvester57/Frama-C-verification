#!/usr/bin/env bash
# Differential probe: live Frama-C 34.0~beta Eva multi-domain product and
# per-function domain modes + extracted Domain_product_core_rocq against
# C99 truth:
#   A. C99 domain-product oracle built 4 ways (gcc/clang, -O2/-O0) +
#      ASan/UBSan, for the full and the non-recursive entry points;
#   B. live frama-c -eva on the 24 oracle programs across 7 domain
#      combinations (cvalue; cvalue,octagon,equality;
#      cvalue,bitwise,symbolic-locations; cvalue,gauges,multidim;
#      cvalue,taint,equality; cvalue,sign,bitwise; all), 6 domain modes
#      (-eva-domains-function on shared helpers, including caller-only and
#      callee-only enabling) and -eva-slevel, plus the
#      live reproducers of the confirmed defects (#104, #105) and controls;
#   C. seeded generated cross-domain C99 snippets (4-way + ASan/UBSan)
#      under the same configurations;
#   D. direct randomized checks of extracted Domain_product_core_rocq
#      (merge, value product, reducer, narrow_any_truth, modes, products,
#      restricted taint, store, configuration);
#   E. replays of the live defects on the extracted upstream models and
#      the verified functions.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
DIFF_CHECK_PY="${SCRIPT_DIR}/diff_check.py"
C99_ORACLE_C="${SCRIPT_DIR}/c99_domain_product_oracle.c"
ROCQ_EXTRACTED_DIR="${DOMAIN_PRODUCT_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-60}"
export DIFF_BATCH_TIMEOUT="${DIFF_BATCH_TIMEOUT:-300}"
export DIFF_SINGLE_TIMEOUT="${DIFF_SINGLE_TIMEOUT:-60}"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 16 ]]; then JOBS=16; fi

for required in "${DIFF_PROBE_ML}" "${DIFF_CHECK_PY}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/domain_product_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/domain_product_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/domain_product_diff_build.XXXXXX)"
if [[ -n "${DIFF_KEEP_BUILD:-}" ]]; then
  echo "[diff] Build directory kept: ${BUILD_DIR}"
else
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

build_four_ways() {
  # build_four_ways <source> <prefix> <extra cflags>
  local src="$1" prefix="$2" extra="$3"
  for cc in gcc clang; do
    for opt in O2 O0; do
      "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror ${extra} "${src}" -o "${prefix}_${cc}_${opt}" \
        || harness_failure "build failed (${src} ${cc} -${opt} ${extra})"
    done
  done
  clang -std=c99 -O1 -g -Wall -Wextra -Werror ${extra} -fsanitize=undefined,address \
    -fno-sanitize-recover=all "${src}" -o "${prefix}_san" \
    || harness_failure "sanitizer build failed (${src} ${extra})"
}

cp "${DIFF_PROBE_ML}" "${DIFF_CHECK_PY}" "${C99_ORACLE_C}" "${BUILD_DIR}/"
cp "${ZARITH_SHIM_ML}" "${ROCQ_EXTRACTED_DIR}/domain_product_core_rocq.ml" \
  "${ROCQ_EXTRACTED_DIR}/domain_product_core_rocq.mli" "${BUILD_DIR}/"
cd "${BUILD_DIR}"

echo "[diff] Part A: building and running the C99 domain-product oracle (gcc + clang, -O2 and -O0, ASan+UBSan)..."
for variant in full norec; do
  flags=""
  if [[ "${variant}" == norec ]]; then flags="-DORACLE_NOREC"; fi
  build_four_ways c99_domain_product_oracle.c "c99_${variant}" "${flags}"
  for b in gcc_O2 gcc_O0 clang_O2 clang_O0; do
    "./c99_${variant}_${b}" > "c99_${variant}_${b}.txt" || harness_failure "oracle run failed (${variant} ${b})"
  done
  for other in gcc_O0 clang_O2 clang_O0; do
    cmp "c99_${variant}_gcc_O2.txt" "c99_${variant}_${other}.txt" \
      || harness_failure "four-way oracle disagreement (${variant}: gcc_O2 against ${other})"
  done
  ASAN_OPTIONS=detect_leaks=0 "./c99_${variant}_san" > "c99_${variant}_san.txt" \
    || harness_failure "oracle sanitizer run failed (${variant})"
  cmp "c99_${variant}_gcc_O2.txt" "c99_${variant}_san.txt" \
    || harness_failure "oracle sanitizer output disagrees with gcc_O2 (${variant})"
  cp "c99_${variant}_gcc_O2.txt" "c99_truth_${variant}.txt"
done
echo "[diff] C99 oracle: 4-way + ASan/UBSan agree on $(wc -l < c99_truth_full.txt) records (full) and $(wc -l < c99_truth_norec.txt) (non-recursive)."

echo "[diff] Generating snippets.c, live-defect reproducers and runs.txt (seed ${DIFF_SEED})..."
python3 diff_check.py gen
for generated in snippets.c runs.txt snippet_count.txt repro_files.txt; do
  [[ -s "${generated}" ]] || harness_failure "stage gen did not write ${generated}"
done

echo "[diff] Part C: building and running seeded snippets (gcc + clang, -O2 and -O0, ASan/UBSan)..."
SNIP_FLAGS="-Wno-unused-function"
for variant in full norec; do
  flags="${SNIP_FLAGS}"
  if [[ "${variant}" == norec ]]; then flags="${flags} -DSNIP_NOREC"; fi
  build_four_ways snippets.c "snip_${variant}" "${flags}"
  for b in gcc_O2 gcc_O0 clang_O2 clang_O0; do
    timeout 120 "./snip_${variant}_${b}" > "snip_${variant}_${b}.txt" \
      || harness_failure "snippet run failed (${variant} ${b})"
  done
  for other in gcc_O0 clang_O2 clang_O0; do
    cmp "snip_${variant}_gcc_O2.txt" "snip_${variant}_${other}.txt" \
      || harness_failure "snippet outputs differ (${variant}: gcc_O2 against ${other})"
  done
  cp "snip_${variant}_gcc_O2.txt" "snip_truth_${variant}.txt"
done
SNIPPETS="$(cat snippet_count.txt)"
: > snip_ub.txt
san_one() {
  local k="$1"
  if ! ASAN_OPTIONS=detect_leaks=0 timeout 30 ./snip_full_san "${k}" > "san_${k}.txt" 2> "san_${k}.err"; then
    echo "${k} sanitizer" > "san_${k}.bad"
  elif ! ./snip_full_gcc_O2 "${k}" | cmp -s - "san_${k}.txt"; then
    echo "${k} output" > "san_${k}.bad"
  fi
}
export -f san_one
seq 0 $((SNIPPETS - 1)) | xargs -P "${JOBS}" -I{} bash -c 'san_one {}'
for k in $(seq 0 $((SNIPPETS - 1))); do
  if [[ -f "san_${k}.bad" ]]; then cat "san_${k}.bad" >> snip_ub.txt; fi
done
echo "[diff] Snippets: 4-way outputs agree on $(wc -l < snip_truth_full.txt) records; sanitizer dropped $(wc -l < snip_ub.txt) of ${SNIPPETS}."

echo "[diff] Live defects: building and running reproducers concretely (gcc -O0, clang -O2, ASan/UBSan)..."
while read -r repro; do
  base="${repro%.c}"
  gcc -std=c99 -O0 -Wall -Wextra -Werror "${repro}" -o "${base}.bin" || harness_failure "reproducer build failed (${repro})"
  timeout 30 "./${base}.bin" > "${base}.conc.txt" || harness_failure "reproducer run failed (${repro})"
  clang -std=c99 -O2 -Wall -Wextra -Werror "${repro}" -o "${base}.clang" \
    || harness_failure "reproducer build failed (${repro}, clang)"
  timeout 30 "./${base}.clang" > "${base}.clang.txt" || harness_failure "reproducer run failed (${repro}, clang)"
  cmp -s "${base}.conc.txt" "${base}.clang.txt" || harness_failure "reproducer outputs differ (${repro})"
  clang -std=c99 -O1 -g -w -fsanitize=undefined,address -fno-sanitize-recover=all "${repro}" -o "${base}.san" \
    || harness_failure "reproducer sanitizer build failed (${repro})"
  ASAN_OPTIONS=detect_leaks=0 timeout 30 "./${base}.san" > /dev/null \
    || harness_failure "reproducer triggered sanitizer (${repro})"
done < repro_files.txt

echo "[diff] Parts D & E: compiling extracted Domain_product_core_rocq and diff_probe.ml (OCaml $(ocamlopt -version))..."
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml does not compile"
ocamlfind ocamlopt -package zarith -w -a -c domain_product_core_rocq.mli domain_product_core_rocq.ml \
  || harness_failure "extracted domain_product_core_rocq does not compile"
ocamlfind ocamlopt -package zarith -linkpkg -w +a-4-9-40-41-42-44-45-70 \
  zarith_shim.cmx domain_product_core_rocq.cmx diff_probe.ml -o diff_probe \
  || harness_failure "diff_probe.ml does not compile"
./diff_probe > probe_out.json || harness_failure "diff_probe crashed"
echo "[diff] Parts D & E: $(python3 -c 'import json;print(json.load(open("probe_out.json"))["status"])')."

export FRAMAC_VERSION="$(frama-c -version)"
echo "[diff] Parts B, C & live reproducers: $(wc -l < runs.txt) frama-c runs, ${JOBS} at a time (${FRAMAC_VERSION})..."
fc_one() {
  local base="$1" tmo="$2"
  shift 2
  local rc=0
  timeout "${tmo}" "$@" > "${base}.log" 2>&1 || rc=$?
  echo "${rc}" > "${base}.rc"
}
export -f fc_one
xargs -P "${JOBS}" -L 1 bash -c 'fc_one "$@"' _ < runs.txt

echo "[diff] Checking logs against the concrete truth and assembling the report..."
rm -f "${OUT_FILE}"
rc=0
python3 diff_check.py check || rc=$?
if [[ ! -s "${OUT_FILE}" ]]; then
  echo "[diff] checker stopped before writing a report (exit code ${rc})" >&2
  exit 2
fi
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
exit "${rc}"
