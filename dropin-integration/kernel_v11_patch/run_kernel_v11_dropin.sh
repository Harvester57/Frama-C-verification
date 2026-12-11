#!/usr/bin/env bash
# End-to-end offline runner for Layer 16 (kernel_v11_patch) inside
# framac-dropin-src:local (--network=none, using docker cp — never -v mounts
# on Windows OneDrive).
#
# Runs:
#   1. Static composition & anti-dummy-glue check (kernel_v11_report.py)
#   2. Layers 1..15 baseline apply + build + install + probes + C99 reproducers + ptests
#   3. Layer 16 additive patch application (apply_kernel_v11_patch.sh)
#   4. Layer 16 build + install + probes + C99 reproducers + ptests + diff
set -euo pipefail

REPO="${1:-/tmp/repo}"
SRC="${2:-/home/opam/frama-c}"
OUT_DIR="${3:-/tmp/kernel_v11_out}"
mkdir -p "${OUT_DIR}"

HERE="${REPO}/dropin-integration/kernel_v11_patch"
REPORT="${HERE}/kernel_v11_report.py"

echo "[kernel_v11_dropin] Static composition & hygiene check"
python3 "${REPORT}" check-composition --repo "${REPO}" > "${OUT_DIR}/composition_check.json"

echo "[kernel_v11_dropin] Applying Layers 1..15 to ${SRC}"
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

echo "[kernel_v11_dropin] Building Layer 15 baseline"
cd "${SRC}"
opam exec -- dune build @install -j 4
opam exec -- dune install --release --prefix /home/opam/.opam/5.5

echo "[kernel_v11_dropin] Running Layer 15 baseline ptests & probes"
bash "${REPO}/dropin-integration/kernel_patch/ptests_run.sh" l15 \
  plugins/eva/tests/value plugins/eva/tests/float plugins/eva/tests/builtins \
  plugins/eva/tests/idct tests/misc tests/spec tests/syntax
opam exec -- python3 "${REPORT}" \
  replay --label l15 --repro-dir "${HERE}/reproducers" \
  --out "${OUT_DIR}/l15_replay.json"

echo "[kernel_v11_dropin] Applying Layer 16 (kernel_v11_patch)"
bash "${HERE}/apply_kernel_v11_patch.sh" "${REPO}" "${SRC}"

echo "[kernel_v11_dropin] Building Layer 16"
opam exec -- dune build @install -j 4
opam exec -- dune install --release --prefix /home/opam/.opam/5.5

echo "[kernel_v11_dropin] Running Layer 16 ptests & probes"
bash "${REPO}/dropin-integration/kernel_patch/ptests_run.sh" l16 \
  plugins/eva/tests/value plugins/eva/tests/float plugins/eva/tests/builtins \
  plugins/eva/tests/idct tests/misc tests/spec tests/syntax
opam exec -- python3 "${REPORT}" \
  replay --label l16 --repro-dir "${HERE}/reproducers" \
  --out "${OUT_DIR}/l16_replay.json"

echo "[kernel_v11_dropin] Comparing Layer 16 vs Layer 15 ptests"
python3 "${REPORT}" diff-ptests --l15 /tmp/l15-results.tgz --l16 /tmp/l16-results.tgz \
  > "${OUT_DIR}/ptests_diff.json"

echo "[kernel_v11_dropin] Done."
