#!/usr/bin/env bash
# Five-part differential validation suite for WpBackend_core:
#   Part A: UB-free C99 ground-truth oracle (c99_wb_oracle.c: exact values of
#           C99 hexadecimal and decimal floating constants, uint32 shift,
#           quotient, remainder, mask and bit-test identities) compiled 4 ways
#           (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror),
#           byte-identical output, plus a gcc ASan+UBSan build with no report.
#   Part B: every live Frama-C reproducer and its control
#           (diff/live/manifest.json) on a scratch copy of diff/live, plus the
#           C99 execution witnesses (gcc ASan+UBSan and clang -O2).
#   Part C: seeded variations of the reproducers (seeded_programs.py): live
#           frama-c -wp, gcc ASan+UBSan execution (ground truth) and the
#           extracted model (partc_model.ml): the upstream model must predict
#           every live verdict, the fixed model must never contradict
#           execution.
#   Part D: OCaml probe loaded into live Frama-C WP (diff_probe_upstream.ml):
#           step ids of Conditions.index, Cfloat.code_lit under -wp-model real
#           and LogicUsage.get_name, replayed by partd_model.ml against the
#           extracted _upstream functions.
#   Part E: native harness over the extracted Wp_backend_core_rocq
#           (diff_probe_extracted.ml): oracle replay, model witnesses of every
#           defect, seeded soundness sweeps, mutants, api coverage.
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev (Bromine)). Writes diff_report.json. Exit code: 0 passed,
# 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${WB_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/wb-diff.XXXXXX)}"
export DIFF_JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-32}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
PARTS="${DIFF_PARTS:-ABCDE}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"
MOD="wp_backend_core_rocq"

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
ORACLE_C="${SCRIPT_DIR}/c99_wb_oracle.c"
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
# Seeded corpus, extracted model, model-side binaries, live probe
# ---------------------------------------------------------------------------
PC="${BUILD_DIR}/partc"
rm -rf "${PC}"
mkdir -p "${PC}"
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C generation failed"
cp "${ROCQ_DIR}/zarith_shim.ml" "${ROCQ_DIR}/extracted/${MOD}.ml" "${ROCQ_DIR}/extracted/${MOD}.mli" \
   "${SCRIPT_DIR}/partc_model.ml" "${SCRIPT_DIR}/partd_model.ml" "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" "${PC}/partc_corpus.ml" "${BUILD_DIR}/"
(
  cd "${BUILD_DIR}"
  # Api_hits: one counting wrapper per api_* entry point of the .mli.
  {
    echo "let hits : (string, unit) Hashtbl.t = Hashtbl.create 64"
    echo "let hit n = Hashtbl.replace hits n ()"
    grep -o '^val api_[a-z0-9_]*' "${MOD}.mli" | sed 's/^val //' | while read -r n; do
      echo "let ${n} x = hit \"${n}\"; ${MOD^}.${n} x"
    done
    echo "let all_ops = ["
    grep -o '^val api_[a-z0-9_]*' "${MOD}.mli" | sed 's/^val \(.*\)/  "\1";/'
    echo "]"
  } > api_hits.ml
  ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c "${MOD}.mli" "${MOD}.ml" || harness_failure "${MOD} failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c api_hits.ml || harness_failure "api_hits.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w -a -c partc_corpus.ml || harness_failure "partc_corpus.ml failed to compile"
  ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx "${MOD}.cmx" partc_corpus.cmx partc_model.ml -o partc_model \
    || harness_failure "partc_model failed to build"
  ocamlfind ocamlopt -package zarith,yojson -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx "${MOD}.cmx" partd_model.ml -o partd_model || harness_failure "partd_model failed to build"
  ocamlfind ocamlopt -package zarith,yojson -w "${OCAML_WARN}" -linkpkg \
    zarith_shim.cmx "${MOD}.cmx" api_hits.cmx diff_probe_extracted.ml -o diff_probe_extracted \
    || harness_failure "diff_probe_extracted failed to build"
  ocamlfind ocamlopt -package frama-c-wp.core,yojson -w "${OCAML_WARN}" \
    -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs || harness_failure "diff_probe_upstream.cmxs failed to build"
  ./partc_model > "${PC}/model.jsonl" || harness_failure "partc_model failed"
)

# ---------------------------------------------------------------------------
# Part E: extracted harness
# ---------------------------------------------------------------------------
rm -f "${BUILD_DIR}/probe_e.json"
(
  cd "${BUILD_DIR}"
  DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
    DIFF_E_LITS="${BUILD_DIR}/e_lits.txt" ./diff_probe_extracted > probe_e.log 2>&1 || true
  grep '^\[diff-E\]' probe_e.log | head -n 40 || true
)
[[ -s "${BUILD_DIR}/probe_e.json" ]] || { tail -n 30 "${BUILD_DIR}/probe_e.log" >&2; harness_failure "Part E wrote no probe_e.json"; }
[[ -s "${BUILD_DIR}/e_lits.txt" ]] || harness_failure "Part E wrote no e_lits.txt"
# literals for the live Cfloat probe of Part D: oracle, seeded programs, Part E
{
  grep '^LIT ' "${BUILD_DIR}/c99_gcc_O2.txt" | cut -d' ' -f2
  cat "${PC}/seeded_lits.txt" "${BUILD_DIR}/e_lits.txt"
} > "${BUILD_DIR}/probe_lits.txt"

# ---------------------------------------------------------------------------
# Part B: live reproducers and controls on a scratch copy of diff/live
# ---------------------------------------------------------------------------
rm -rf "${BUILD_DIR}/live"
cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
if [[ "${PARTS}" == *B* ]]; then
  python3 -I "${SCRIPT_DIR}/diff_driver.py" partb "${BUILD_DIR}/live" "${BUILD_DIR}/partb.json" \
    || harness_failure "Part B driver failed"
fi

# ---------------------------------------------------------------------------
# Part C: seeded programs, live vs execution vs model
# ---------------------------------------------------------------------------
if [[ "${PARTS}" == *C* ]]; then
  python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}" "${PC}/model.jsonl" "${BUILD_DIR}/partc.json" \
    || harness_failure "Part C driver failed"
fi

# ---------------------------------------------------------------------------
# Part D: in-process probe of live WP vs the extracted model
# ---------------------------------------------------------------------------
if [[ "${PARTS}" == *D* ]]; then
  python3 -I "${SCRIPT_DIR}/diff_driver.py" partd "${BUILD_DIR}/live" "${PC}" \
    "${BUILD_DIR}/diff_probe_upstream.cmxs" "${BUILD_DIR}/partd_model" "${BUILD_DIR}/probe_lits.txt" \
    "${BUILD_DIR}/partd.json" || harness_failure "Part D driver failed"
fi

if [[ "${PARTS}" != "ABCDE" ]]; then
  echo "[diff] DIFF_PARTS=${PARTS}: no report."
  exit 0
fi

# ---------------------------------------------------------------------------
# diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" --partb "${BUILD_DIR}/partb.json" --partc "${BUILD_DIR}/partc.json" \
  --partd "${BUILD_DIR}/partd.json" --probe-e "${BUILD_DIR}/probe_e.json" \
  --image "${IMAGE}" --seed "${SEED}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
