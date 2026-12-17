#!/usr/bin/env bash
# End-to-end offline runner for Layer 21 (s4_eva_ext_gap_v16_patch) inside
# framac-dropin-src:local (--network=none, using docker cp -- never -v mounts
# on Windows OneDrive).
set -euo pipefail

REPO="${1:-/tmp/repo}"
SRC="${2:-/home/opam/frama-c}"
OUT_DIR="${3:-/tmp/s4_eva_ext_gap_v16_out}"
mkdir -p "${OUT_DIR}"

HERE="${REPO}/dropin-integration/s4_eva_ext_gap_v16_patch"
REPORT="${HERE}/s4_eva_ext_gap_v16_report.py"

echo "[s4_eva_ext_gap_v16_dropin] Static composition and hygiene check"
python3 "${REPORT}" check-composition --repo "${REPO}" > "${OUT_DIR}/composition_check.json"

echo "[s4_eva_ext_gap_v16_dropin] Applying Layers 1..19 to ${SRC}"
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

# Apply Layer 20 (s3_kernel_non_eva_v15_patch) when present; it is file-disjoint from Layer 21.
if [ -f "${REPO}/dropin-integration/s3_kernel_non_eva_v15_patch/apply_s3_kernel_non_eva_v15_patch.sh" ]; then
  echo "[s4_eva_ext_gap_v16_dropin] Applying Layer 20 (s3_kernel_non_eva_v15_patch)"
  bash "${REPO}/dropin-integration/s3_kernel_non_eva_v15_patch/apply_s3_kernel_non_eva_v15_patch.sh" "${REPO}" "${SRC}"
fi

echo "[s4_eva_ext_gap_v16_dropin] Applying Layer 21 (s4_eva_ext_gap_v16_patch)"
bash "${HERE}/apply_s4_eva_ext_gap_v16_patch.sh" "${REPO}" "${SRC}"

echo "[s4_eva_ext_gap_v16_dropin] Building and installing Layer 21"
cd "${SRC}"
opam exec -- dune build @install -j 4
opam exec -- dune install --release --prefix /home/opam/.opam/5.5

echo "[s4_eva_ext_gap_v16_dropin] Running Eva, Saveload, and Misc ptests"
opam exec -- bash ./dev/test.sh -p \
  plugins/eva/tests/value plugins/eva/tests/float \
  plugins/eva/tests/builtins plugins/eva/tests/idct \
  plugins/eva/tests/mthread plugins/eva/tests/numerors \
  plugins/eva/tests/secure_flow plugins/eva/tests/traces \
  plugins/eva/tests/utils tests/saveload tests/misc -- -j 8 || true

echo "[s4_eva_ext_gap_v16_dropin] Done."
