#!/usr/bin/env bash
# Offline 5-part differential suite for ApronGlue_core inside framac-analysis:latest:
#   Part A: 36-program C99 oracle built 4 ways (gcc/clang, -O2/-O0) + ASan/UBSan;
#   Part B: Live Frama-C 34.0~beta Eva on the 36-program oracle and 5 live
#           reproducers with controls, driving both "apron-glue" (extracted
#           Apron_glue_core_rocq) and "apron-upstream-replay" (verbatim
#           upstream apron_domain.ml logic);
#   Part C: 40 seeded generated C99 snippets (4-way + ASan/UBSan + live Eva);
#   Part D: Direct OCaml checks of compiled upstream Eva Locations_product,
#           Context_product, Eval_typ, Ival (Error_Bottom confirmation) plus
#           500 randomized checks of extracted Apron_glue_core_rocq;
#   Part E: Extracted Apron_glue_core_rocq replay on all 5 confirmed defect
#           classes and design traps, writing diff_report.json.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
GEN_SNIPPETS_PY="${SCRIPT_DIR}/gen_snippets.py"
C99_ORACLE_C="${SCRIPT_DIR}/c99_apron_glue_oracle.c"
LIVE_DIR="${SCRIPT_DIR}/live"
ROCQ_EXTRACTED_DIR="${APRON_GLUE_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"
ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_SNIPPETS="${DIFF_SNIPPETS:-40}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-500}"

for required in "${DIFF_PROBE_ML}" "${GEN_SNIPPETS_PY}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/apron_glue_core_rocq.ml" "${ROCQ_EXTRACTED_DIR}/apron_glue_core_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/apron_glue_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

echo "[diff] Part A: building and running 36-program C99 oracle (gcc + clang, -O2 and -O0, ASan+UBSan)..."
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
    || harness_failure "four-way oracle disagreement (gcc_O2 vs ${other})"
done
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_san" || harness_failure "oracle sanitizer build failed"
ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1 "${BUILD_DIR}/c99_san" \
  > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle sanitizer failed"; }
[[ ! -s "${BUILD_DIR}/c99_san.err" ]] || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "oracle sanitizer stderr non-empty"; }
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" || harness_failure "oracle sanitizer output differs"
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"
export DIFF_ORACLE_SANITIZER="clang -O1 -fsanitize=address,undefined -fno-sanitize-recover=all: clean, byte-identical"
echo "[diff] Part A passed: 4-way + ASan/UBSan agree byte-for-byte on $(grep -c '^R ' "${C99_ORACLE_FILE}") records."

cp "${DIFF_PROBE_ML}" "${GEN_SNIPPETS_PY}" "${C99_ORACLE_C}" "${BUILD_DIR}/"
cp "${ZARITH_SHIM_ML}" "${ROCQ_EXTRACTED_DIR}/apron_glue_core_rocq.ml" \
   "${ROCQ_EXTRACTED_DIR}/apron_glue_core_rocq.mli" "${BUILD_DIR}/"
cp "${LIVE_DIR}"/*.c "${BUILD_DIR}/"
cd "${BUILD_DIR}"

echo "[diff] Part C: generating and verifying ${DIFF_SNIPPETS} seeded C99 snippets (4-way + ASan/UBSan)..."
python3 gen_snippets.py snippets.c snippet_count.txt
for cc in gcc clang; do
  for opt in O2 O0; do
    "${cc}" -std=c99 "-${opt}" -Wall -Wextra -Werror snippets.c -o "snip_${cc}_${opt}" \
      || harness_failure "snippet build failed (${cc} -${opt})"
    "./snip_${cc}_${opt}" > "snip_${cc}_${opt}.txt" \
      || harness_failure "snippet run failed (${cc} -${opt})"
  done
done
for other in gcc_O0 clang_O2 clang_O0; do
  cmp snip_gcc_O2.txt "snip_${other}.txt" || harness_failure "snippet 4-way mismatch (${other})"
done
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
  snippets.c -o snip_san || harness_failure "snippet sanitizer build failed"
ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=print_stacktrace=1 ./snip_san > snip_san.txt 2> snip_san.err \
  || harness_failure "snippet sanitizer run failed"
[[ ! -s snip_san.err ]] || harness_failure "snippet sanitizer stderr non-empty"
cmp snip_gcc_O2.txt snip_san.txt || harness_failure "snippet sanitizer output differs"
cp snip_gcc_O2.txt snip_truth.txt
echo "[diff] Part C concrete oracle passed on $(grep -c '^S ' snip_truth.txt) snippet records."

echo "[diff] Compiling and running all 5 live reproducers concretely (gcc -O0, clang -O2, ASan/UBSan)..."
for f in repro_def01_cast_wrap.c repro_def02_start_call.c repro_def03_truncate_itv.c \
         repro_def04_reduce_bottom.c repro_def05_env_scope.c; do
  stem="${f%.c}"
  gcc -std=c99 -O0 -Wall -Wextra -Werror "$f" -o "bin_${stem}_gcc" || harness_failure "repro gcc failed: $f"
  clang -std=c99 -O2 -Wall -Wextra -Werror "$f" -o "bin_${stem}_clang" || harness_failure "repro clang failed: $f"
  clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
    "$f" -o "bin_${stem}_san" || harness_failure "repro san failed: $f"
  "./bin_${stem}_gcc" > "conc_${stem}_gcc.txt"
  "./bin_${stem}_clang" > "conc_${stem}_clang.txt"
  ASAN_OPTIONS=detect_leaks=0 "./bin_${stem}_san" > "conc_${stem}_san.txt" 2> "conc_${stem}_san.err"
  [[ ! -s "conc_${stem}_san.err" ]] || harness_failure "repro sanitizer error: $f"
  cmp "conc_${stem}_gcc.txt" "conc_${stem}_clang.txt" || harness_failure "repro gcc/clang mismatch: $f"
  cmp "conc_${stem}_gcc.txt" "conc_${stem}_san.txt" || harness_failure "repro san mismatch: $f"
done

echo "[diff] Compiling extracted Apron_glue_core_rocq and diff_probe.cmxs against OCaml $(ocamlopt -version)..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml compile failed"
ocamlfind ocamlopt -package zarith -c apron_glue_core_rocq.mli || harness_failure "apron_glue_core_rocq.mli compile failed"
ocamlfind ocamlopt -package zarith -c apron_glue_core_rocq.ml || harness_failure "apron_glue_core_rocq.ml compile failed"
ocamlfind ocamlopt -package "${PKGS}" -c diff_probe.ml || harness_failure "diff_probe.ml compile failed"
ocamlfind ocamlopt -shared -package "${PKGS}" zarith_shim.cmx apron_glue_core_rocq.cmx diff_probe.cmx \
  -o diff_probe.cmxs || harness_failure "diff_probe.cmxs link failed"

run_fc() {
  local tag="$1"
  shift
  set +e
  timeout 120 "$@" > "log_${tag}.txt" 2>&1
  local rc=$?
  set -e
  echo "${rc}" > "rc_${tag}.txt"
}

echo "[diff] Part B & C: running live Frama-C Eva on oracle, snippets, and 5 reproducers..."
run_fc oracle_ctrl frama-c -no-unicode -cpp-extra-args=-DFRAMA_C_ORACLE -eva -eva-slevel 16 c99_apron_glue_oracle.c
run_fc oracle_glue frama-c -no-unicode -load-module ./diff_probe.cmxs -cpp-extra-args=-DFRAMA_C_ORACLE -eva -eva-domains cvalue,apron-glue -eva-slevel 16 c99_apron_glue_oracle.c
run_fc snip_ctrl frama-c -no-unicode -cpp-extra-args=-DFRAMA_C_ORACLE -eva -eva-slevel 16 snippets.c
run_fc snip_glue frama-c -no-unicode -load-module ./diff_probe.cmxs -cpp-extra-args=-DFRAMA_C_ORACLE -eva -eva-domains cvalue,apron-glue -eva-slevel 16 snippets.c

run_fc repro1_up   frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains cvalue,apron-upstream-replay repro_def01_cast_wrap.c
run_fc repro1_glue frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains cvalue,apron-glue repro_def01_cast_wrap.c
run_fc repro1_ctrl frama-c -no-unicode -eva repro_def01_cast_wrap.c

run_fc repro2_up   frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains cvalue,apron-upstream-replay repro_def02_start_call.c
run_fc repro2_glue frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains cvalue,apron-glue repro_def02_start_call.c
run_fc repro2_ctrl frama-c -no-unicode -eva repro_def02_start_call.c

run_fc repro3_glue frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains cvalue,apron-glue repro_def03_truncate_itv.c
run_fc repro4_glue frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains cvalue,apron-glue repro_def04_reduce_bottom.c
run_fc repro5_glue frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains cvalue,apron-glue -eva-slevel 8 repro_def05_env_scope.c

echo "[diff] Part D & E: running direct OCaml checks and extracted replay, writing ${DIFF_OUT}..."
DIFF_STAGE=check frama-c -no-unicode -load-module ./diff_probe.cmxs
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
