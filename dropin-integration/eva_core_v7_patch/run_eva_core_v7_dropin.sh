#!/usr/bin/env bash
# End-to-end offline validation for dropin-integration/eva_core_v7_patch/
# (final 8 standalone verified Eva cores layered read-only on top of the
# 38-core stack -> 46-core Frama-C 35.0~~dev) inside a fresh
# framac-dropin-src:local container (--network=none):
#
#   run_eva_core_v7_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

HERE="${ROOT}/dropin-integration/eva_core_v7_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
ENGINE_DIR="${ROOT}/dropin-integration/engine_patch"
NON_EVA_DIR="${ROOT}/dropin-integration/non_eva_patch"
V4_DIR="${ROOT}/dropin-integration/v4_patch"
V5_DIR="${ROOT}/dropin-integration/v5_patch"
HPT_DIR="${ROOT}/dropin-integration/hptmap_kernel_patch"
V6_DIR="${ROOT}/dropin-integration/v6_patch"
EVA_EXT_DIR="${ROOT}/dropin-integration/eva_ext_patch"
UNI_DIR="${ROOT}/dropin-integration/unified_patch"
EVA_DIR="${ROOT}/dropin-integration/eva_plugins"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
REPORT="${HERE}/eva_core_v7_report.py"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

EVA_V7_SUITES=(
  plugins/eva/tests/value
  plugins/eva/tests/float
  plugins/eva/tests/builtins
  plugins/eva/tests/secure_flow
  plugins/eva/tests/numerors
  plugins/eva/tests/traces
  plugins/eva/tests/mthread
)

fail() { echo "[eva_v7_dropin] HARNESS FAILURE: $*" >&2; exit 2; }

# ---------------------------------------------------------------------------
# 1. Static composition & hygiene pre-check
# ---------------------------------------------------------------------------
python3 "${REPORT}" check-composition "${ROOT}" "${OUT}/composition_check.json" \
  > "${OUT}/composition_check.log" 2>&1 || fail "composition check failed"
echo "[eva_v7_dropin] composition check passed"

run_ptests() {
  local label="$1" dir="$2"
  local b; b="$(mktemp -d /tmp/evav7ptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  timeout 600 env PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${EVA_V7_SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

# ---------------------------------------------------------------------------
# 2. Native baseline phase (vanilla Frama-C 35.0~~dev before patching)
# ---------------------------------------------------------------------------
NAT="${OUT}/native"
mkdir -p "${NAT}"
echo "[eva_v7_dropin] === native phase: $(frama-c -version)"
frama-c -version > "${NAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${NAT}/commit.txt"

timeout 600 python3 "${REPORT}" replay "${ROOT}" native "${NAT}/eva_v7_replay.json" \
  > "${NAT}/eva_v7_replay.log" 2>&1 || echo "[eva_v7_dropin] NOTE: native replay exited non-zero (check log)"
run_ptests native "${NAT}"

# ---------------------------------------------------------------------------
# 3. Apply all 9 layers (38-core stack + eva_core_v7_patch -> 46 cores) & build
# ---------------------------------------------------------------------------
echo "[eva_v7_dropin] applying 9-layer 46-core stack to ${SRC}"
bash "${KERNEL_DIR}/apply_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_kernel.log" 2>&1 || fail "apply_kernel_patch.sh failed"
bash "${ENGINE_DIR}/apply_engine_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_engine.log" 2>&1 || fail "apply_engine_patch.sh failed"
bash "${NON_EVA_DIR}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_non_eva.log" 2>&1 || fail "apply_non_eva_patch.sh failed"
bash "${V4_DIR}/apply_v4_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v4.log" 2>&1 || fail "apply_v4_patch.sh failed"
bash "${V5_DIR}/apply_v5_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v5.log" 2>&1 || fail "apply_v5_patch.sh failed"
bash "${HPT_DIR}/apply_hptmap_kernel_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_hptmap_kernel.log" 2>&1 || fail "apply_hptmap_kernel_patch.sh failed"
bash "${V6_DIR}/apply_v6_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_v6.log" 2>&1 || fail "apply_v6_patch.sh failed"
bash "${EVA_EXT_DIR}/apply_eva_ext_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_ext.log" 2>&1 || fail "apply_eva_ext_patch.sh failed"
bash "${HERE}/apply_eva_core_v7_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply_eva_v7.log" 2>&1 || fail "apply_eva_core_v7_patch.sh failed"

s=$(date +%s.%N)
(cd "${SRC}" && timeout 480 opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 \
  || fail "46-core dune build failed"
(cd "${SRC}" && timeout 180 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
  > "${OUT}/install.log" 2>&1 || fail "46-core dune install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[eva_v7_dropin] 46-core rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

# ---------------------------------------------------------------------------
# 4. Patched verification phase (v7 replay + eva_ext non-regression +
#    8-domain simultaneous suite + apron compile check + ptests)
# ---------------------------------------------------------------------------
PAT="${OUT}/patched"
mkdir -p "${PAT}/oplug" "${PAT}/apron_tc"
echo "[eva_v7_dropin] === patched phase: $(frama-c -version)"
frama-c -version > "${PAT}/version.txt"
git -C "${SRC}" log -1 --format=%H > "${PAT}/commit.txt"

# Verify Apron helper compilation and apron_domain.ml parsing (apron opam optional)
apron_installed="false"
if opam list --installed --short 2>/dev/null | grep -qx "apron"; then
  apron_installed="true"
fi
cp "${SRC}/plugins/eva/src/domains/apron/eva_v7_apron_glue.mli" \
   "${SRC}/plugins/eva/src/domains/apron/eva_v7_apron_glue.ml" "${PAT}/apron_tc/"
(cd "${PAT}/apron_tc" && opam exec -- ocamlfind ocamlopt -package zarith,frama-c.verified_eva_v7_cores -c eva_v7_apron_glue.mli eva_v7_apron_glue.ml) \
  > "${PAT}/apron_helper_tc.log" 2>&1 || fail "eva_v7_apron_glue compile failed"
(cd "${SRC}" && opam exec -- ocamlopt -stop-after parsing -impl plugins/eva/src/domains/apron/apron_domain.ml) \
  > "${PAT}/apron_domain_parse.log" 2>&1 || fail "apron_domain.ml parse failed"
python3 -c "
import json
json.dump({
  'apron_opam_installed': '${apron_installed}' == 'true',
  'helper_typecheck_ok': True,
  'apron_domain_parse_ok': True,
  'probe_verified_issues': [118, 119, 120, 121, 122],
}, open('${PAT}/apron_typecheck.json', 'w'), indent=2)
"

timeout 600 python3 "${REPORT}" replay "${ROOT}" patched "${PAT}/eva_v7_replay.json" \
  > "${PAT}/eva_v7_replay.log" 2>&1 || echo "[eva_v7_dropin] NOTE: patched v7 replay exited non-zero (check log)"

# Verify eva_ext_patch 67/67 non-regression on the 46-core binary
timeout 600 python3 "${EVA_EXT_DIR}/eva_ext_report.py" replay "${ROOT}" patched "${PAT}/eva_ext_replay.json" \
  > "${PAT}/eva_ext_replay.log" 2>&1 || echo "[eva_v7_dropin] NOTE: eva_ext non-regression replay exited non-zero (check log)"

# Build 8 Track 1 Eva plugins against the 46-core binary & run simultaneous 8-domain suite
DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim" \
  bash "${EVA_DIR}/build.sh" "${ROOT}" "${PAT}/oplug" \
  > "${PAT}/plugin-build.log" 2>&1 || fail "non-overlay Track 1 plugin build failed"
bash "${ENGINE_DIR}/build_overlay_plugin.sh" "${ROOT}" "${PAT}/oplug" \
  > "${PAT}/overlay-build.log" 2>&1 || fail "overlay verified-taint plugin build failed"

timeout 600 python3 "${UNI_DIR}/unified_report.py" replay-unified "${ROOT}" "${PAT}/oplug" "${PAT}/replay_unified.json" \
  > "${PAT}/replay_unified.log" 2>&1 || fail "simultaneous 8-domain replay failed"

run_ptests patched "${PAT}"

# ---------------------------------------------------------------------------
# 5. Generate final eva_core_v7_dropin_report.json
# ---------------------------------------------------------------------------
python3 "${REPORT}" report "${ROOT}" "${OUT}" "${OUT}/eva_core_v7_dropin_report.json"
