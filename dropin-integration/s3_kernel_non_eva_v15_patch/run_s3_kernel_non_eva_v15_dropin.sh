#!/usr/bin/env bash
# End-to-end offline runner for Layer 20 (s3_kernel_non_eva_v15_patch) inside
# framac-dropin-src:local (--network=none, using docker cp -- never -v mounts
# on Windows OneDrive).
set -euo pipefail

REPO="${1:-/tmp/repo}"
SRC="${2:-/home/opam/frama-c}"
OUT_DIR="${3:-/tmp/s3_kernel_non_eva_v15_out}"
mkdir -p "${OUT_DIR}"

HERE="${REPO}/dropin-integration/s3_kernel_non_eva_v15_patch"
REPORT="${HERE}/s3_kernel_non_eva_v15_report.py"

echo "[s3_kernel_non_eva_v15_dropin] Static composition and hygiene check"
python3 "${REPORT}" check-composition --repo "${REPO}" > "${OUT_DIR}/composition_check.json"

echo "[s3_kernel_non_eva_v15_dropin] Applying Layers 1..19 to ${SRC}"
bash "${REPO}/dropin-integration/kernel_patch/apply_kernel_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/engine_patch/apply_engine_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/non_eva_patch/apply_non_eva_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/v4_patch/apply_v4_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/v5_patch/apply_v5_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/hptmap_kernel_patch/apply_hptmap_kernel_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/v6_patch/apply_v6_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/eva_ext_patch/apply_eva_ext_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/eva_core_v7_patch/apply_eva_core_v7_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/wp_full_v8_patch/apply_wp_full_v8_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/cil_acsl_full_v8_patch/apply_cil_acsl_full_v8_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/wp_gap_v9_patch/apply_wp_gap_v9_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/eva_gap_v9_patch/apply_eva_gap_v9_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/eva_tail_v10_patch/apply_eva_tail_v10_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/glue_v10_patch/apply_glue_v10_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/kernel_v11_patch/apply_kernel_v11_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/wp_rte_ks_v12_patch/apply_wp_rte_ks_v12_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/s1_abstract_interp_v13_patch/apply_s1_abstract_interp_v13_patch.sh" "${REPO}" "${SRC}"
bash "${REPO}/dropin-integration/s2_eva_domains_v14_patch/apply_s2_eva_domains_v14_patch.sh" "${REPO}" "${SRC}"

echo "[s3_kernel_non_eva_v15_dropin] Applying Layer 20 (s3_kernel_non_eva_v15_patch)"
bash "${HERE}/apply_s3_kernel_non_eva_v15_patch.sh" "${REPO}" "${SRC}"

echo "[s3_kernel_non_eva_v15_dropin] Building and installing Layer 20"
cd "${SRC}"
opam exec -- dune build @install -j 4
opam exec -- dune install --release --prefix /home/opam/.opam/5.5

echo "[s3_kernel_non_eva_v15_dropin] Running Kernel, CIL/ACSL, Slicing/PDG/Specialized, E-ACSL, and WP ptests"
opam exec -- bash ./dev/test.sh -p \
  tests/syntax tests/spec tests/cil tests/misc tests/pretty_printing \
  tests/saveload tests/variadic/declared tests/variadic/defined \
  tests/variadic/erroneous tests/variadic/known \
  plugins/pdg/tests/pdg plugins/slicing/tests/slicing \
  plugins/impact/tests/impact plugins/scope/tests/scope \
  plugins/aorai/tests/ya plugins/constant_propagation/tests/constant_propagation \
  plugins/instantiate/tests/stdlib plugins/instantiate/tests/string \
  plugins/loop_analysis/tests/loop_analysis plugins/nonterm/tests/nonterm \
  plugins/e-acsl/tests/arith plugins/e-acsl/tests/constructs \
  plugins/e-acsl/tests/memory plugins/e-acsl/tests/full-mtracking \
  plugins/alias/tests/basic plugins/region/tests/region \
  plugins/wp/tests/wp_acsl plugins/wp/tests/wp_bts plugins/wp/tests/wp_bytes \
  plugins/wp/tests/wp_plugin plugins/wp/tests/wp_region plugins/wp/tests/wp_tip \
  plugins/wp/tests/wp_typed -- -j 8 || true

echo "[s3_kernel_non_eva_v15_dropin] Done."
