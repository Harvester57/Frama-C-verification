#!/usr/bin/env bash
# End-to-end offline Drop-In v8b verification runner inside framac-dropin-src:local.
#
# Usage:
#   bash dropin-integration/cil_acsl_full_v8_patch/run_cil_acsl_full_v8_dropin.sh \
#     [Frama-C-Verification root] [output dir]
set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="${1:-$(cd "${SCRIPT_DIR}/../.." && pwd)}"
OUT="${2:-/tmp/cil_acsl_v8_out}"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"
REPORT_PY="${REPO}/dropin-integration/cil_acsl_full_v8_patch/cil_acsl_full_v8_report.py"

mkdir -p "${OUT}"

SUITES=(
  tests/syntax
  tests/spec
  tests/cil
  tests/misc
  tests/pretty_printing
  plugins/eva/tests/value
  plugins/wp/tests/wp_acsl
)
if [ -d "${SRC}/tests/constfold" ]; then
  SUITES+=(tests/constfold)
fi

echo "=== [v8b] Phase 1: Static composition & hygiene pre-check ==="
python3 "${REPORT_PY}" check-composition "${REPO}" "${OUT}/composition.json" || exit 1

echo "=== [v8b] Phase 2: Native baseline replay & ptests ==="
frama-c -version > "${OUT}/native_version.txt" 2>&1 || true
git -C "${SRC}" log -1 --oneline > "${OUT}/git_commit.txt" 2>&1 || true
python3 "${REPORT_PY}" replay "${REPO}" native "${OUT}/native_replay.json"
NATIVE_REPLAY_RC=$?
echo "native_replay_rc=${NATIVE_REPLAY_RC}"

PTESTS_SH="$(mktemp /tmp/ptests_run.XXXXXX.sh)"
tr -d '\r' < "${REPO}/dropin-integration/kernel_patch/ptests_run.sh" > "${PTESTS_SH}"
chmod +x "${PTESTS_SH}"

PTESTS_JOBS="${PTESTS_JOBS}" bash "${PTESTS_SH}" native "${SUITES[@]}"
cp /tmp/native-results.tgz "${OUT}/native-results.tgz"

echo "=== [v8b] Phase 3: Apply full 46-core stack + Drop-In v8b & build ==="
for s in \
  kernel_patch/apply_kernel_patch.sh \
  engine_patch/apply_engine_patch.sh \
  non_eva_patch/apply_non_eva_patch.sh \
  v4_patch/apply_v4_patch.sh \
  v5_patch/apply_v5_patch.sh \
  hptmap_kernel_patch/apply_hptmap_kernel_patch.sh \
  v6_patch/apply_v6_patch.sh \
  eva_ext_patch/apply_eva_ext_patch.sh \
  eva_core_v7_patch/apply_eva_core_v7_patch.sh \
  cil_acsl_full_v8_patch/apply_cil_acsl_full_v8_patch.sh
do
  sed -i 's/\r$//' "${REPO}/dropin-integration/${s}" 2>/dev/null || true
  bash "${REPO}/dropin-integration/${s}" "${REPO}" "${SRC}" || exit 1
done

BUILD_START="$(date +%s)"
(cd "${SRC}" && timeout 600 opam exec -- dune build @install) > "${OUT}/dune_build.log" 2>&1
BUILD_RC=$?
if [ "${BUILD_RC}" -ne 0 ]; then
  echo "dune build failed (rc=${BUILD_RC}); last 50 lines:" >&2
  tail -n 50 "${OUT}/dune_build.log" >&2
  exit "${BUILD_RC}"
fi
(cd "${SRC}" && timeout 240 opam exec -- dune install --release --prefix /home/opam/.opam/5.5) > "${OUT}/dune_install.log" 2>&1
INSTALL_RC=$?
if [ "${INSTALL_RC}" -ne 0 ]; then
  echo "dune install failed (rc=${INSTALL_RC}); last 50 lines:" >&2
  tail -n 50 "${OUT}/dune_install.log" >&2
  exit "${INSTALL_RC}"
fi
BUILD_END="$(date +%s)"
echo "$((BUILD_END - BUILD_START))" > "${OUT}/build_seconds.txt"
echo "build_and_install_seconds=$((BUILD_END - BUILD_START))"

echo "=== [v8b] Phase 4: Patched replay, 4-way C99 oracle parity, non_eva non-regression, ptests ==="
python3 "${REPORT_PY}" replay "${REPO}" patched "${OUT}/patched_replay.json"
PATCHED_REPLAY_RC=$?
echo "patched_replay_rc=${PATCHED_REPLAY_RC}"

python3 "${REPORT_PY}" oracle-parity "${REPO}" "${OUT}/oracle_parity.json"
ORACLE_RC=$?
echo "oracle_parity_rc=${ORACLE_RC}"

python3 "${REPORT_PY}" non-eva-check "${REPO}" "${OUT}/non_eva_check.json"
NONEVA_RC=$?
echo "non_eva_check_rc=${NONEVA_RC}"

PTESTS_JOBS="${PTESTS_JOBS}" bash "${PTESTS_SH}" patched "${SUITES[@]}"
cp /tmp/patched-results.tgz "${OUT}/patched-results.tgz"
rm -f "${PTESTS_SH}"

echo "=== [v8b] Phase 5: Assemble final report ==="
python3 "${REPORT_PY}" report "${REPO}" "${OUT}" "${OUT}/cil_acsl_full_v8_dropin_report.json"
REPORT_RC=$?
echo "report_rc=${REPORT_RC}"
exit "${REPORT_RC}"
