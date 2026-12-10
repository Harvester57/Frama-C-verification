#!/usr/bin/env bash
# End-to-end offline validation for dropin-integration/eva_gap_v9_patch/
# (Layer v9b: Stage 50 EvaGap_core -> 10 live defects #430--#439 + 24 Section 3B
# structural glue upgrades layered read-only on top of the 11-layer 46-core
# stack -> 47-core Frama-C 35.0~~dev) inside a fresh framac-dropin-src:local
# container (--network=none):
#
#   run_eva_gap_v9_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/eva_gap_v9_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
V5_DIR="${ROOT}/dropin-integration/v5_patch"
HPT_DIR="${ROOT}/dropin-integration/hptmap_kernel_patch"
V6_DIR="${ROOT}/dropin-integration/v6_patch"
EVA_EXT_DIR="${ROOT}/dropin-integration/eva_ext_patch"
EVA_V7_DIR="${ROOT}/dropin-integration/eva_core_v7_patch"
WP_V8_DIR="${ROOT}/dropin-integration/wp_full_v8_patch"
CIL_V8_DIR="${ROOT}/dropin-integration/cil_acsl_full_v8_patch"
UNI_DIR="${ROOT}/dropin-integration/unified_patch"
EVA_DIR="${ROOT}/dropin-integration/eva_plugins"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/eva_gap_v9_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

EVA_V9_SUITES=(
  plugins/eva/tests/value
  plugins/eva/tests/float
  plugins/eva/tests/builtins
  plugins/eva/tests/secure_flow
  plugins/eva/tests/numerors
  plugins/eva/tests/traces
  plugins/eva/tests/mthread
  tests/misc
)

fail() { echo "[eva_gap_v9] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition, hygiene & 24/24 Section 3B glue upgrade pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[eva_gap_v9] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/evav9ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 900 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${EVA_V9_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (vanilla Frama-C 35.0~~dev before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[eva_gap_v9] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" native "${NAT}/eva_gap_v9_replay.json" \
  > "${NAT}/eva_gap_v9_replay.log" 2>&1 || echo "[eva_gap_v9] NOTE: native replay exited non-zero (check log)"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Apply all 12 layers (11-layer 46-core stack + eva_gap_v9_patch -> 47 cores)
# ---------------------------------------------------------------------------
echo "[eva_gap_v9] applying 12-layer 47-core stack to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"
bash "${V5_DIR}/apply_v5_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v5.log" 2>&1 || fail "apply_v5_patch.sh failed"
bash "${HPT_DIR}/apply_hptmap_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_hptmap_kernel.log" 2>&1 || fail "apply_hptmap_kernel_patch.sh failed"
bash "${V6_DIR}/apply_v6_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v6.log" 2>&1 || fail "apply_v6_patch.sh failed"
bash "${EVA_EXT_DIR}/apply_eva_ext_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_ext.log" 2>&1 || fail "apply_eva_ext_patch.sh failed"
bash "${EVA_V7_DIR}/apply_eva_core_v7_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_v7.log" 2>&1 || fail "apply_eva_core_v7_patch.sh failed"
bash "${WP_V8_DIR}/apply_wp_full_v8_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_wp_v8.log" 2>&1 || fail "apply_wp_full_v8_patch.sh failed"
bash "${CIL_V8_DIR}/apply_cil_acsl_full_v8_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_cil_v8.log" 2>&1 || fail "apply_cil_acsl_full_v8_patch.sh failed"
bash "${HERE}/apply_eva_gap_v9_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_gap_v9.log" 2>&1 || fail "apply_eva_gap_v9_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 600 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "47-core dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "47-core dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[eva_gap_v9] 47-core rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase:
#    - 10/10 Stage 50 live defects + 10/10 paired controls
#    - 24/24 Section 3B dynamic glue-upgrade probe
#    - 67/67 eva_ext non-regression replay
#    - 109/109 simultaneous 8-domain Track 1 suite
#    - Full Eva + domains + mthread ptests
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}/oplug" "${PAT}/glue_probe"
echo "[eva_gap_v9] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

# Dynamic runtime verification of all 24 Section 3B api_glue_fix_* exports
cp "${HERE}/reproducers/glue_upgrade_probe.ml" "${PAT}/glue_probe/"
(cd "${PAT}/glue_probe" \
  && opam exec -- ocamlfind ocamlopt -package zarith,frama-c.verified_eva_gap_cores -linkpkg glue_upgrade_probe.ml -o glue_upgrade_probe.exe \
  && ./glue_upgrade_probe.exe) > "${PAT}/glue_upgrade_probe.log" 2>&1 \
  || fail "glue_upgrade_probe failed"
grep -qx "GLUE_UPGRADE_24_OF_24=OK" "${PAT}/glue_upgrade_probe.log" \
  || fail "glue_upgrade_probe missing OK marker"
echo "[eva_gap_v9] dynamic 24/24 Section 3B glue-upgrade probe passed"

timeout 600 python3 "${REPORT}" replay "${ROOT}" patched "${PAT}/eva_gap_v9_replay.json" \
  > "${PAT}/eva_gap_v9_replay.log" 2>&1 || echo "[eva_gap_v9] NOTE: patched v9 replay exited non-zero (check log)"

# Verify eva_ext_patch 67/67 non-regression on the 47-core binary
timeout 600 python3 "${EVA_EXT_DIR}/eva_ext_report.py" replay "${ROOT}" patched "${PAT}/eva_ext_replay.json" \
  > "${PAT}/eva_ext_replay.log" 2>&1 || echo "[eva_gap_v9] NOTE: eva_ext non-regression replay exited non-zero (check log)"

# Build 8 Track 1 Eva plugins against the 47-core binary & run simultaneous 8-domain suite
DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim" \
  bash "${EVA_DIR}/build.sh" "${ROOT}" "${PAT}/oplug" \
  > "${PAT}/plugin-build.log" 2>&1 || fail "non-overlay Track 1 plugin build failed"
bash "${ENGINE_DIR}/build_overlay_plugin.sh" "${ROOT}" "${PAT}/oplug" \
  > "${PAT}/overlay-build.log" 2>&1 || fail "overlay verified-taint plugin build failed"

timeout 600 python3 "${UNI_DIR}/unified_report.py" replay-unified "${ROOT}" "${PAT}/oplug" "${PAT}/replay_unified.json" \
  > "${PAT}/replay_unified.log" 2>&1 || fail "simultaneous 8-domain replay failed"

run_ptests patched "${PAT}"

# ---------------------------------------------------------------------------
# 5. Generate final eva_gap_v9_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/eva_gap_v9_dropin_report.json"
