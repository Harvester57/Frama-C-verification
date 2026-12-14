#!/usr/bin/env bash
# Five-part offline differential validation suite for EvaGap_core (Stage 50):
#   Part A: UB-free C99 ground-truth oracle (c99_eva_gap_oracle.c) compiled
#           4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror -lm),
#           byte-identical output, plus gcc ASan+UBSan clean run.
#   Part B: live vanilla Frama-C 35.0~~dev Eva reproducers, paired controls,
#           and C99 execution witnesses from diff/live/manifest.json.
#   Part C: seeded C99 corpus (seeded_programs.py), 4-way + gcc ASan/UBSan
#           clean, analyzed by live Frama-C Eva.
#   Part D: direct OCaml API probe loaded into live Frama-C 35.0~~dev
#           (diff_probe_upstream.ml) exercising Abstract_interp/Eva libraries.
#   Part E: extracted-OCaml replay of Eva_gap_core_rocq (diff_probe_extracted.ml)
#           covering all api_* ops (Areas 1-4 + 24 Section 3B glue fixes),
#           lattice/algebraic/randomized property checks, and mutant-kill suite.
#
# Runs offline (--network=none) inside framac-dropin-src:local.
# Writes diff/diff_report.json. Exit code: 0 passed, 1 failed, 2 harness error.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${EVAGAP_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/evagap-diff.XXXXXX)}"
export DIFF_JOBS="${DIFF_JOBS:-4}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-32}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
PARTS="${DIFF_PARTS:-ABCDE}"
CFLAGS_STRICT="-std=c99 -Wall -Wextra -Werror"
SAN_FLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"
MOD="eva_gap_core_rocq"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

if [[ -z "${DIFF_KEEP_BUILD:-}" ]]; then
  trap 'rm -rf "${BUILD_DIR}"' EXIT
fi

eval "$(opam env 2>/dev/null)" || true
for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Part A: 4-way C99 oracle + gcc ASan/UBSan
# ---------------------------------------------------------------------------
ORACLE_C="${SCRIPT_DIR}/c99_eva_gap_oracle.c"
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
  harness_failure "oracle produced sanitizer stderr"
fi
cmp "${BUILD_DIR}/c99_gcc_O2.txt" "${BUILD_DIR}/c99_san.txt" \
  || harness_failure "ASan/UBSan oracle differs from gcc_O2"
echo "[diff-A] 4-way C99 oracle + ASan/UBSan clean and byte-identical ($(wc -l < "${BUILD_DIR}/c99_gcc_O2.txt") lines)."

# ---------------------------------------------------------------------------
# Part B: live Frama-C Eva reproducers & paired controls
# ---------------------------------------------------------------------------
if [[ "${PARTS}" == *B* ]]; then
  rm -rf "${BUILD_DIR}/live"
  cp -r "${SCRIPT_DIR}/live" "${BUILD_DIR}/live"
  (
    cd "${BUILD_DIR}/live"
    ocamlfind ocamlopt -package frama-c.kernel,frama-c-eva.core,zarith -w "${OCAML_WARN}" \
      -shared eg_api_repro.ml -o eg_api_repro.cmxs \
      || harness_failure "eg_api_repro.cmxs failed to build"
  )
  python3 -I "${SCRIPT_DIR}/diff_driver.py" partb "${BUILD_DIR}/live" "${BUILD_DIR}/partb.json" \
    || harness_failure "Part B driver failed"
fi

# ---------------------------------------------------------------------------
# Part C: seeded C99 corpus (4-way + ASan/UBSan + live Frama-C Eva)
# ---------------------------------------------------------------------------
if [[ "${PARTS}" == *C* ]]; then
  PC="${BUILD_DIR}/partc"
  rm -rf "${PC}"
  python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${PC}" --count "${PROGRAMS}" --seed "${SEED}" \
    || harness_failure "Part C corpus generation failed"
  python3 -I "${SCRIPT_DIR}/diff_driver.py" partc "${PC}" "${BUILD_DIR}/partc.json" \
    || harness_failure "Part C driver failed"
fi

# ---------------------------------------------------------------------------
# Part D: direct OCaml API probe against Frama-C Eva / Abstract_interp
# ---------------------------------------------------------------------------
if [[ "${PARTS}" == *D* ]]; then
  cp "${SCRIPT_DIR}/diff_probe_upstream.ml" "${BUILD_DIR}/"
  (
    cd "${BUILD_DIR}"
    ocamlfind ocamlopt -package frama-c.kernel,frama-c-eva.core,yojson -w "${OCAML_WARN}" \
      -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs \
      || harness_failure "diff_probe_upstream.cmxs failed to build"
    DIFF_FRAMAC_VERSION="$(frama-c -version)" DIFF_UPSTREAM_OUT="${BUILD_DIR}/partd.json" \
      frama-c -no-unicode -kernel-verbose 0 -load-module ./diff_probe_upstream.cmxs > partd.log 2>&1 \
      || { tail -n 30 partd.log >&2; harness_failure "Part D probe execution failed"; }
    grep '^\[diff-D\]' partd.log || true
  )
  [[ -s "${BUILD_DIR}/partd.json" ]] || harness_failure "Part D wrote no partd.json"
fi

# ---------------------------------------------------------------------------
# Part E: extracted Eva_gap_core_rocq replay + property checks + mutants
# ---------------------------------------------------------------------------
if [[ "${PARTS}" == *E* ]]; then
  for req in "${ROCQ_DIR}/zarith_shim.ml" "${ROCQ_DIR}/extracted/${MOD}.ml" "${ROCQ_DIR}/extracted/${MOD}.mli"; do
    [[ -f "${req}" ]] || harness_failure "Part E missing required extracted file: ${req}"
  done
  cp "${ROCQ_DIR}/zarith_shim.ml" "${ROCQ_DIR}/extracted/${MOD}.ml" "${ROCQ_DIR}/extracted/${MOD}.mli" \
     "${SCRIPT_DIR}/diff_probe_extracted.ml" "${BUILD_DIR}/"
  SHIM_CMX=("zarith_shim.cmx")
  if [[ -f "${ROCQ_DIR}/float_shim.ml" ]]; then
    cp "${ROCQ_DIR}/float_shim.ml" "${BUILD_DIR}/"
  fi
  (
    cd "${BUILD_DIR}"
    {
      echo "let hits : (string, unit) Hashtbl.t = Hashtbl.create 128"
      echo "let hit n = Hashtbl.replace hits n ()"
      grep -o '^val api_[A-Za-z0-9_]*' "${MOD}.mli" | sed 's/^val //' | while read -r n; do
        echo "let ${n} x = hit \"${n}\"; ${MOD^}.${n} x"
      done
      echo "let all_ops = ["
      grep -o '^val api_[A-Za-z0-9_]*' "${MOD}.mli" | sed 's/^val \(.*\)/  "\1";/'
      echo "]"
    } > api_hits.ml
    ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
    if [[ -f float_shim.ml ]]; then
      ocamlfind ocamlopt -package zarith -c float_shim.ml || harness_failure "float_shim.ml failed to compile"
      SHIM_CMX+=("float_shim.cmx")
    fi
    ocamlfind ocamlopt -package zarith -w -a -c "${MOD}.mli" "${MOD}.ml" \
      || harness_failure "${MOD} failed to compile"
    ocamlfind ocamlopt -package zarith -w -a -c api_hits.ml || harness_failure "api_hits.ml failed to compile"
    ocamlfind ocamlopt -package zarith,yojson -w "${OCAML_WARN}" -linkpkg \
      "${SHIM_CMX[@]}" "${MOD}.cmx" api_hits.cmx diff_probe_extracted.ml -o diff_probe_extracted \
      || harness_failure "diff_probe_extracted failed to build"
    DIFF_SEED="${SEED}" DIFF_ORACLE_FILE="${BUILD_DIR}/c99_gcc_O2.txt" DIFF_EXTRACTED_OUT="${BUILD_DIR}/probe_e.json" \
      ./diff_probe_extracted > probe_e.log 2>&1 || true
    grep '^\[diff-E\]' probe_e.log | head -n 40 || true
  )
  [[ -s "${BUILD_DIR}/probe_e.json" ]] || { tail -n 30 "${BUILD_DIR}/probe_e.log" >&2; harness_failure "Part E wrote no probe_e.json"; }
fi

if [[ "${PARTS}" != "ABCDE" ]]; then
  echo "[diff] DIFF_PARTS=${PARTS}: partial run completed."
  exit 0
fi

# ---------------------------------------------------------------------------
# Assemble diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --oracle "${BUILD_DIR}/c99_gcc_O2.txt" \
  --partb "${BUILD_DIR}/partb.json" \
  --partc "${BUILD_DIR}/partc.json" \
  --partd "${BUILD_DIR}/partd.json" \
  --probe-e "${BUILD_DIR}/probe_e.json" \
  --image "${IMAGE}" \
  --seed "${SEED}" \
  --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
