#!/usr/bin/env bash
# End-to-end offline validation for dropin-integration/wp_full_v8_patch/
# (Drop-In v8a: wiring all 45 remaining unwired live defects from WpQed_core,
# WpVc_core, and WpRegionWhy3_core additively on top of the 46-core Frama-C
# 35.0~~dev stack) inside a fresh framac-dropin-src:local container
# (--network=none):
#
#   run_wp_full_v8_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/wp_full_v8_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
V5_DIR="${ROOT}/dropin-integration/v5_patch"
HPT_DIR="${ROOT}/dropin-integration/hptmap_kernel_patch"
V6_DIR="${ROOT}/dropin-integration/v6_patch"
EVA_EXT_DIR="${ROOT}/dropin-integration/eva_ext_patch"
EVA_V7_DIR="${ROOT}/dropin-integration/eva_core_v7_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/wp_full_v8_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

WP_V8_SUITES=(
  plugins/wp/tests/wp_acsl
  plugins/wp/tests/wp_bts
  plugins/wp/tests/wp_bytes
  plugins/wp/tests/wp_eva
  plugins/wp/tests/wp_gallery
  plugins/wp/tests/wp_hoare
  plugins/wp/tests/wp_manual
  plugins/wp/tests/wp_plugin
  plugins/wp/tests/wp_region
  plugins/wp/tests/wp_store
  plugins/wp/tests/wp_tip
  plugins/wp/tests/wp_typed
  plugins/wp/tests/wp_usage
  plugins/region/tests/code
  plugins/region/tests/datamodels
  plugins/region/tests/guards
  plugins/region/tests/region
  plugins/region/tests/units
  plugins/alias/tests/basic
  plugins/alias/tests/fixed_bugs
  plugins/alias/tests/offsets
  plugins/alias/tests/real_world
  plugins/alias/tests/unsupported
)

fail() { echo "[wp_v8_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition & hygiene pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[wp_v8_dropin] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/wpv8ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 1200 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${WP_V8_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (vanilla Frama-C 35.0~~dev before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[wp_v8_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 900 python3 "${REPORT}" replay "${ROOT}" native "${NAT}/wp_v8_replay.json" \
  > "${NAT}/wp_v8_replay.log" 2>&1 || echo "[wp_v8_dropin] NOTE: native replay exited non-zero (check log)"
if [ "${SKIP_PTESTS:-0}" != "1" ]; then
  run_ptests native "${NAT}"
fi

# ---------------------------------------------------------------------------
# 3. Apply all 10 layers (46-core stack + wp_full_v8_patch) & build
# ---------------------------------------------------------------------------
echo "[wp_v8_dropin] applying 10-layer stack to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"
bash "${V5_DIR}/apply_v5_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v5.log" 2>&1 || fail "apply_v5_patch.sh failed"
bash "${HPT_DIR}/apply_hptmap_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_hptmap_kernel.log" 2>&1 || fail "apply_hptmap_kernel_patch.sh failed"
bash "${V6_DIR}/apply_v6_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v6.log" 2>&1 || fail "apply_v6_patch.sh failed"
bash "${EVA_EXT_DIR}/apply_eva_ext_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_ext.log" 2>&1 || fail "apply_eva_ext_patch.sh failed"
bash "${EVA_V7_DIR}/apply_eva_core_v7_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_v7.log" 2>&1 || fail "apply_eva_core_v7_patch.sh failed"
bash "${HERE}/apply_wp_full_v8_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_wp_v8.log" 2>&1 || fail "apply_wp_full_v8_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "10-layer dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "10-layer dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[wp_v8_dropin] 10-layer rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase (45/45 v8a replay + non_eva WP & v4 WpBackend
#    non-regression + ptests)
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}"
echo "[wp_v8_dropin] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

timeout 900 python3 "${REPORT}" replay "${ROOT}" patched "${PAT}/wp_v8_replay.json" \
  > "${PAT}/wp_v8_replay.log" 2>&1 || echo "[wp_v8_dropin] NOTE: patched v8 replay exited non-zero (check log)"

# Verify existing non_eva_patch WP cases (#162/#164, #165, #221, #231-#233, #235, #282)
timeout 600 python3 "${NON_EVA_DIR}/non_eva_report.py" replay "${ROOT}" "${PAT}/non_eva_wp_replay.json" \
  > "${PAT}/non_eva_wp_replay.log" 2>&1 || echo "[wp_v8_dropin] NOTE: non_eva replay exited non-zero (check log)"

# Verify existing v4_patch WpBackend cases (#299-#310)
timeout 600 python3 "${V4_DIR}/v4_report.py" replay "${ROOT}" "${PAT}/v4_wpbackend_replay.json" \
  > "${PAT}/v4_wpbackend_replay.log" 2>&1 || echo "[wp_v8_dropin] NOTE: v4 replay exited non-zero (check log)"

if [ "${SKIP_PTESTS:-0}" != "1" ]; then
  run_ptests patched "${PAT}"
fi

# ---------------------------------------------------------------------------
# 5. Generate final wp_full_v8_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/wp_full_v8_dropin_report.json"
