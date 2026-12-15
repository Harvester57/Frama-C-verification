#!/usr/bin/env bash
# Differential probe for MultidimGlue_core against live Frama-C 34.0~beta
# multidim and real C99 executions:
#   A. 158-program C99 oracle built four ways (gcc + clang, -O2 and -O0),
#      byte-identical outputs, plus ASan + UBSan;
#   B. frama-c -eva -eva-domains multidim on the 158 oracle programs across
#      multiple option sets, paired with control runs without multidim;
#   D. direct calls of extracted MultidimGlue_core (9 targeted glue/guard
#      checks + 600 random multi-base state sequences checking ref_inv and
#      gamma_cm);
#   E. extracted MultidimGlue_core registered as Eva domain "multidim-glue"
#      (thin CIL-to-AST marshalling only) on the 158 oracle programs;
#   catalogue: all 10 live reproducers replayed on concrete binary, upstream
#      multidim, control, and multidim-glue.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

DIFF_PROBE_ML="${SCRIPT_DIR}/diff_probe.ml"
C99_ORACLE_C="${SCRIPT_DIR}/c99_multidim_glue_oracle.c"
LIVE_DIR="${SCRIPT_DIR}/live"
ROCQ_EXTRACTED_DIR="${MULTIDIM_GLUE_EXTRACTED_DIR:-${ROOT_DIR}/rocq/extracted}"

OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"
export DIFF_OUT="${OUT_FILE}"
export DIFF_SEED="${DIFF_SEED:-42}"
export DIFF_RANDOM_CASES="${DIFF_RANDOM_CASES:-600}"
export DIFF_BATCH_TIMEOUT="${DIFF_BATCH_TIMEOUT:-900}"
export DIFF_SINGLE_TIMEOUT="${DIFF_SINGLE_TIMEOUT:-120}"
MIN_RECORDS="${DIFF_MIN_RECORDS:-15000}"
JOBS="${DIFF_JOBS:-$(nproc)}"
if [[ "${JOBS}" -gt 16 ]]; then JOBS=16; fi

ZARITH_SHIM_ML="${ROOT_DIR}/rocq/zarith_shim.ml"
# The harness links multidim_glue_diff_rocq (rocq/ExtractDiff.v): the values Frama-C links
# (multidim_glue_rocq, rocq/Extract.v) and the operations no Frama-C file names, under the same
# directives.
for required in "${DIFF_PROBE_ML}" "${C99_ORACLE_C}" "${ZARITH_SHIM_ML}" \
  "${ROCQ_EXTRACTED_DIR}/multidim_glue_diff_rocq.ml" "${ROCQ_EXTRACTED_DIR}/multidim_glue_diff_rocq.mli"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/multidim_glue_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

harness_failure() {
  echo "ERROR: $1" >&2
  exit 2
}

echo "[diff] Part A: building and running the 158-program C99 oracle (gcc + clang, -O2 and -O0)..."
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
RECORDS="$(grep -c -E '^[SR] ' "${BUILD_DIR}/c99_gcc_O2.txt" || true)"
TOTAL_LINE="$(tail -n 1 "${BUILD_DIR}/c99_gcc_O2.txt")"
[[ "${TOTAL_LINE}" == "TOTAL ${RECORDS}" ]] || harness_failure "oracle output truncated"
[[ "${RECORDS}" -ge "${MIN_RECORDS}" ]] || harness_failure "oracle wrote ${RECORDS} records, fewer than ${MIN_RECORDS}"
echo "[diff] C99 oracle: gcc (-O2/-O0) and clang (-O2/-O0) agree byte for byte on ${RECORDS} records."
export C99_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt"

echo "[diff] Part A: ASan + UBSan run of the oracle..."
clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
  "${C99_ORACLE_C}" -o "${BUILD_DIR}/c99_san" || harness_failure "sanitizer build failed"
ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1 "${BUILD_DIR}/c99_san" \
  > "${BUILD_DIR}/c99_san.txt" 2> "${BUILD_DIR}/c99_san.err" \
  || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "sanitizer reported error"; }
[[ ! -s "${BUILD_DIR}/c99_san.err" ]] || { head -n 20 "${BUILD_DIR}/c99_san.err" >&2; harness_failure "sanitizer wrote to stderr"; }
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" || harness_failure "sanitizer output differs"
export DIFF_ORACLE_SANITIZER="clang -O1 -fsanitize=address,undefined -fno-sanitize-recover=all: clean, output identical to the four builds"
echo "[diff] C99 oracle: sanitizer run clean, same output."

cp "${DIFF_PROBE_ML}" "${BUILD_DIR}/diff_probe.ml"
cp "${C99_ORACLE_C}" "${BUILD_DIR}/c99_multidim_glue_oracle.c"
cp "${ZARITH_SHIM_ML}" "${ROCQ_EXTRACTED_DIR}/multidim_glue_diff_rocq.ml" "${ROCQ_EXTRACTED_DIR}/multidim_glue_diff_rocq.mli" "${BUILD_DIR}/"
cp "${LIVE_DIR}"/*.c "${BUILD_DIR}/" || harness_failure "no reproducers under ${LIVE_DIR}"

cd "${BUILD_DIR}"
export DIFF_ORACLE_C="c99_multidim_glue_oracle.c"

echo "[diff] Compiling extracted MultidimGlue_core and diff_probe.ml against OCaml $(ocamlopt -version)..."
PKGS="frama-c.kernel,frama-c-eva.core,zarith,unix"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml compile failed"
ocamlfind ocamlopt -package zarith -c multidim_glue_diff_rocq.mli || harness_failure "multidim_glue_diff_rocq.mli compile failed"
ocamlfind ocamlopt -package zarith -c multidim_glue_diff_rocq.ml || harness_failure "multidim_glue_diff_rocq.ml compile failed"
ocamlfind ocamlopt -package "${PKGS}" -c diff_probe.ml || harness_failure "diff_probe.ml compile failed"
ocamlfind ocamlopt -shared -package "${PKGS}" zarith_shim.cmx multidim_glue_diff_rocq.cmx diff_probe.cmx -o diff_probe.cmxs \
  || harness_failure "diff_probe.cmxs link failed"

echo "[diff] Stage 1: generating Eva oracle harness and run manifest..."
DIFF_STAGE=gen frama-c -no-unicode -load-module ./diff_probe.cmxs >/dev/null || harness_failure "stage gen failed"

echo "[diff] Running Frama-C jobs in parallel (jobs=${JOBS})..."
python3 - "${JOBS}" "${DIFF_BATCH_TIMEOUT}" "${DIFF_SINGLE_TIMEOUT}" <<'PY'
import concurrent.futures, pathlib, subprocess, sys

jobs = int(sys.argv[1])
batch_to = int(sys.argv[2])
single_to = int(sys.argv[3])
lines = [l.strip() for l in pathlib.Path("runs.txt").read_text(encoding="utf-8").splitlines() if l.strip()]

def run_one(line):
    tag, kind, cmd = line.split("\t", 2)
    to = batch_to if kind == "batch" else single_to
    out_log = pathlib.Path(f"log_{tag}.txt")
    rc_file = pathlib.Path(f"rc_{tag}.txt")
    try:
        r = subprocess.run(["bash", "-c", cmd], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=to, text=True)
        out_log.write_text(r.stdout, encoding="utf-8", errors="replace")
        rc_file.write_text(str(r.returncode) + "\n", encoding="utf-8")
    except subprocess.TimeoutExpired as e:
        out_log.write_text((e.stdout or "") + "\nTIMEOUT\n", encoding="utf-8", errors="replace")
        rc_file.write_text("124\n", encoding="utf-8")
    return tag

with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    done = list(ex.map(run_one, lines))
print(f"[diff] Completed {len(done)} Frama-C runs.")
PY

echo "[diff] Compiling and running concrete binaries for all 10 live reproducers (with ASan+UBSan)..."
for f in union_padding.c copy_loses_referers.c unsigned_wrap_bound.c unsigned_wrap_incr.c \
         scope_drops_referers.c oracle_addrof_crash.c pointer_index_range.c \
         linearity_addrof.c partition_empty_crash.c memexec_stale_bounds.c; do
  stem="${f%.c}"
  clang -std=c99 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
    "$f" -o "bin_${stem}" || harness_failure "reproducer compile failed: $f"
  if [[ "$stem" == "union_padding" ]]; then
    ./"bin_${stem}" 1 > "conc_${stem}.txt" 2> "conc_${stem}.err" || harness_failure "reproducer run failed: $f"
  else
    ./"bin_${stem}" > "conc_${stem}.txt" 2> "conc_${stem}.err" || harness_failure "reproducer run failed: $f"
  fi
  [[ ! -s "conc_${stem}.err" ]] || harness_failure "reproducer sanitizer error: $f"
done

echo "[diff] Stage 2: running Part D direct calls, checking Part B/E/Catalogue, writing ${DIFF_OUT}..."
DIFF_STAGE=check frama-c -no-unicode -load-module ./diff_probe.cmxs
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
