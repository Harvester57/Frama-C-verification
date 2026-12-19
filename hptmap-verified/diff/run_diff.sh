#!/usr/bin/env bash
# Offline differential probe for Hptmap_core (Stage A) against stock Frama-C.
# Compiles and runs diff/diff_harness.ml against Frama-C Hptmap/Hptset and
# OCaml Map.Make(Z)/Set.Make(Z), writing diff/diff_report.json.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
ROCQ_DIR="${ROOT_DIR}/rocq"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
mkdir -p "$(dirname "${OUT_FILE}")"
OUT_FILE="$(cd "$(dirname "${OUT_FILE}")" && pwd)/$(basename "${OUT_FILE}")"

DIFF_SEED="${DIFF_SEED:-42}"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

for required in \
  "${ROCQ_DIR}/zarith_shim.ml" \
  "${ROCQ_DIR}/extracted/hptmap_diff_rocq.mli" \
  "${ROCQ_DIR}/extracted/hptmap_diff_rocq.ml" \
  "${SCRIPT_DIR}/hc_hptmap.mli" \
  "${SCRIPT_DIR}/hc_hptmap.ml" \
  "${SCRIPT_DIR}/diff_harness.ml" \
  "${SCRIPT_DIR}/diff_prefix_checks.ml"; do
  if [[ ! -f "${required}" ]]; then
    echo "ERROR: required file missing: ${required}" >&2
    exit 2
  fi
done

BUILD_DIR="$(mktemp -d /tmp/hptmap_diff_build.XXXXXX)"
trap 'rm -rf "${BUILD_DIR}"' EXIT

cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/hptmap_diff_rocq.mli" \
   "${ROCQ_DIR}/extracted/hptmap_diff_rocq.ml" \
   "${SCRIPT_DIR}/hc_hptmap.mli" \
   "${SCRIPT_DIR}/hc_hptmap.ml" \
   "${SCRIPT_DIR}/diff_harness.ml" \
   "${SCRIPT_DIR}/diff_prefix_checks.ml" \
   "${BUILD_DIR}/"

FRAMAC_VER="$(frama-c -version)"
echo "[diff] Compiling & running Hptmap_core diff_harness against Frama-C (${FRAMAC_VER})..."

cd "${BUILD_DIR}"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml
ocamlfind ocamlopt -package zarith -w -a -c hptmap_diff_rocq.mli hptmap_diff_rocq.ml
ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -c hc_hptmap.mli hc_hptmap.ml
ocamlfind ocamlopt -package frama-c.kernel,zarith -w "${OCAML_WARN}" -linkpkg \
  zarith_shim.cmx hptmap_diff_rocq.cmx hc_hptmap.cmx diff_harness.ml -o diff_harness
ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
  zarith_shim.cmx hptmap_diff_rocq.cmx diff_prefix_checks.ml -o diff_prefix_checks

DIFF_SEED="${DIFF_SEED}" DIFF_REPORT_OUT="${OUT_FILE}" ./diff_harness
DIFF_SEED="${DIFF_SEED}" ./diff_prefix_checks
echo "[diff] Report written to ${OUT_FILE}"
