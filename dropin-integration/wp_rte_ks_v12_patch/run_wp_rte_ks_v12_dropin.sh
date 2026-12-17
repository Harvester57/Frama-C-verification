#!/usr/bin/env bash
# End-to-end offline runner for Layer 17 (wp_rte_ks_v12_patch) inside
# framac-dropin-src:local (--network=none, using docker cp -- never -v mounts
# on Windows OneDrive).
set -euo pipefail

REPO="${1:-/tmp/repo}"
SRC="${2:-/home/opam/frama-c}"
OUT_DIR="${3:-/tmp/wp_rte_ks_v12_out}"
mkdir -p "${OUT_DIR}"

HERE="${REPO}/dropin-integration/wp_rte_ks_v12_patch"
REPORT="${HERE}/wp_rte_ks_v12_report.py"

echo "[wp_rte_ks_v12_dropin] Static composition and hygiene check"
python3 "${REPORT}" check-composition --repo "${REPO}" > "${OUT_DIR}/composition_check.json"

echo "[wp_rte_ks_v12_dropin] Applying Layers 1..16 to ${SRC}"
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

echo "[wp_rte_ks_v12_dropin] Applying Layer 17 (wp_rte_ks_v12_patch)"
bash "${HERE}/apply_wp_rte_ks_v12_patch.sh" "${REPO}" "${SRC}"

echo "[wp_rte_ks_v12_dropin] Building and installing Layer 17"
cd "${SRC}"
opam exec -- dune build @install -j 4
opam exec -- dune install --release --prefix /home/opam/.opam/5.5

echo "[wp_rte_ks_v12_dropin] Running WP, Region, Alias, RTE, Report, Spec, and Misc ptests"
opam exec -- bash ./dev/test.sh -p \
  plugins/rte/tests/basic plugins/rte/tests/manual \
  plugins/wp/tests/wp_acsl plugins/wp/tests/wp_bts plugins/wp/tests/wp_bytes \
  plugins/wp/tests/wp_eva plugins/wp/tests/wp_gallery plugins/wp/tests/wp_hoare \
  plugins/wp/tests/wp_plugin plugins/wp/tests/wp_region plugins/wp/tests/wp_store \
  plugins/wp/tests/wp_tip plugins/wp/tests/wp_typed plugins/wp/tests/wp_usage \
  plugins/region/tests/code plugins/region/tests/datamodels \
  plugins/region/tests/guards plugins/region/tests/region \
  plugins/alias/tests/basic plugins/alias/tests/fixed_bugs \
  plugins/alias/tests/offsets plugins/alias/tests/real_world \
  plugins/report/tests/report tests/spec tests/misc -- -j 8 || true

echo "[wp_rte_ks_v12_dropin] Done."
