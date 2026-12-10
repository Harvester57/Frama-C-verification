#!/usr/bin/env bash
# End-to-end offline validation for dropin-integration/eva_tail_v10_patch/
# (Layer v10: BuiltinsFloat_core #107/#110 + Cvalue_core assume_pointer/
# backward_binop + InoutSign_core #114--#116 + BitwiseOffsm_core
# #35--#37/#39--#40 layered read-only on top of the 13-layer 48-core stack ->
# 50-core Frama-C 35.0~~dev) inside a fresh framac-dropin-src:local container
# (--network=none):
#
#   run_eva_tail_v10_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/eva_tail_v10_patch"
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
WP_V9_DIR="${ROOT}/dropin-integration/wp_gap_v9_patch"
EVA_V9_DIR="${ROOT}/dropin-integration/eva_gap_v9_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/eva_tail_v10_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

EVA_V10_SUITES=(
  plugins/eva/tests/value
  plugins/eva/tests/float
  plugins/eva/tests/builtins
  plugins/eva/tests/secure_flow
  plugins/eva/tests/numerors
  plugins/eva/tests/traces
  plugins/eva/tests/mthread
  plugins/eva/tests/utils
)

fail() { echo "[eva_tail_v10] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition & hygiene pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[eva_tail_v10] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/evav10ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 900 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${EVA_V10_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (vanilla Frama-C 35.0~~dev before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[eva_tail_v10] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" native "${NAT}/eva_tail_v10_replay.json" \
  > "${NAT}/eva_tail_v10_replay.log" 2>&1 || echo "[eva_tail_v10] NOTE: native replay exited non-zero (check log)"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Apply all 14 layers (13-layer 48-core stack + eva_tail_v10_patch -> 50 cores)
# ---------------------------------------------------------------------------
echo "[eva_tail_v10] applying 14-layer 50-core stack to ${SRC}"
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
bash "${WP_V9_DIR}/apply_wp_gap_v9_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_wp_gap_v9.log" 2>&1 || fail "apply_wp_gap_v9_patch.sh failed"
bash "${EVA_V9_DIR}/apply_eva_gap_v9_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_gap_v9.log" 2>&1 || fail "apply_eva_gap_v9_patch.sh failed"
bash "${HERE}/apply_eva_tail_v10_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_tail_v10.log" 2>&1 || fail "apply_eva_tail_v10_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 600 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "50-core dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "50-core dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[eva_tail_v10] 50-core rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase:
#    - All Layer v10 CLI reproducers + compiled .cmxs OCaml API probes
#    - eva_gap_v9_patch non-regression (10/10 replay + 24/24 glue probe)
#    - eva_ext_patch non-regression (67/67 replay)
#    - Full Eva ptests across 8 suites
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}/glue_probe"
echo "[eva_tail_v10] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" patched "${PAT}/eva_tail_v10_replay.json" \
  > "${PAT}/eva_tail_v10_replay.log" 2>&1 || echo "[eva_tail_v10] NOTE: patched v10 replay exited non-zero (check log)"

# Verify eva_gap_v9_patch 24/24 dynamic glue probe + 10/10 replay non-regression
cp "${EVA_V9_DIR}/reproducers/glue_upgrade_probe.ml" "${PAT}/glue_probe/"
(cd "${PAT}/glue_probe" \
  && opam exec -- ocamlfind ocamlopt -package zarith,frama-c.verified_eva_gap_cores -linkpkg glue_upgrade_probe.ml -o glue_upgrade_probe.exe \
  && ./glue_upgrade_probe.exe) > "${PAT}/glue_upgrade_probe.log" 2>&1 \
  || fail "eva_gap_v9 glue_upgrade_probe failed"
grep -qx "GLUE_UPGRADE_24_OF_24=OK" "${PAT}/glue_upgrade_probe.log" \
  || fail "eva_gap_v9 glue_upgrade_probe missing OK marker"

timeout 600 python3 "${EVA_V9_DIR}/eva_gap_v9_report.py" replay "${ROOT}" patched "${PAT}/eva_gap_v9_replay.json" \
  > "${PAT}/eva_gap_v9_replay.log" 2>&1 || echo "[eva_tail_v10] NOTE: eva_gap_v9 non-regression replay exited non-zero (check log)"

# Verify eva_ext_patch 67/67 non-regression on the 50-core binary
timeout 600 python3 "${EVA_EXT_DIR}/eva_ext_report.py" replay "${ROOT}" patched "${PAT}/eva_ext_replay.json" \
  > "${PAT}/eva_ext_replay.log" 2>&1 || echo "[eva_tail_v10] NOTE: eva_ext non-regression replay exited non-zero (check log)"

run_ptests patched "${PAT}"

# ---------------------------------------------------------------------------
# 5. Generate final eva_tail_v10_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/eva_tail_v10_dropin_report.json"
