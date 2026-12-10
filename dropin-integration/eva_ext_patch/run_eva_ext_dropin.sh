#!/usr/bin/env bash
# End-to-end offline validation for dropin-integration/eva_ext_patch/
# (8 standalone verified Eva cores layered read-only on top of Unified v5 ->
# 36-core Frama-C 35.0~~dev) inside a fresh framac-dropin-src:local container:
#
#   run_eva_ext_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/eva_ext_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
V5_DIR="${ROOT}/dropin-integration/v5_patch"
UNI_DIR="${ROOT}/dropin-integration/unified_patch"
EVA_DIR="${ROOT}/dropin-integration/eva_plugins"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/eva_ext_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

EVA_EXT_SUITES=(
  plugins/eva/tests/value
  plugins/eva/tests/float
  plugins/eva/tests/builtins
  plugins/eva/tests/secure_flow
  plugins/eva/tests/numerors
  plugins/eva/tests/traces
  plugins/eva/tests/mthread
)

fail() { echo "[eva_ext_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition & hygiene pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[eva_ext_dropin] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/evaextptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 600 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${EVA_EXT_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (vanilla Frama-C 35.0~~dev before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[eva_ext_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" native "${NAT}/eva_ext_replay.json" \
  > "${NAT}/eva_ext_replay.log" 2>&1 || echo "[eva_ext_dropin] NOTE: native replay exited non-zero (check log)"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Apply all 6 layers (kernel + engine + non_eva + v4 + v5 + eva_ext) & build
# ---------------------------------------------------------------------------
echo "[eva_ext_dropin] applying Unified v5 + eva_ext_patch to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"
bash "${V5_DIR}/apply_v5_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v5.log" 2>&1 || fail "apply_v5_patch.sh failed"
bash "${HERE}/apply_eva_ext_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_ext.log" 2>&1 || fail "apply_eva_ext_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "36-core dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "36-core dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[eva_ext_dropin] 36-core rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase (67-defect replay + 8-domain suite + ptests)
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}/oplug"
echo "[eva_ext_dropin] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" patched "${PAT}/eva_ext_replay.json" \
  > "${PAT}/eva_ext_replay.log" 2>&1 || echo "[eva_ext_dropin] NOTE: patched replay exited non-zero (check log)"

# Build 8 Track 1 Eva plugins against the 36-core binary & run simultaneous 8-domain suite
DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim" \
  bash "${EVA_DIR}/build.sh" "${ROOT}" "${PAT}/oplug" \
  > "${PAT}/plugin-build.log" 2>&1 || fail "non-overlay Track 1 plugin build failed"
bash "${ENGINE_DIR}/build_overlay_plugin.sh" "${ROOT}" "${PAT}/oplug" \
  > "${PAT}/overlay-build.log" 2>&1 || fail "overlay verified-taint plugin build failed"

timeout 600 python3 "${UNI_DIR}/unified_report.py" replay-unified "${ROOT}" "${PAT}/oplug" "${PAT}/replay_unified.json" \
  > "${PAT}/replay_unified.log" 2>&1 || fail "simultaneous 8-domain replay failed"

run_ptests patched "${PAT}"

# ---------------------------------------------------------------------------
# 5. Generate final eva_ext_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/eva_ext_dropin_report.json"
