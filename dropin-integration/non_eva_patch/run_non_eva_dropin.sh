#!/usr/bin/env bash
# Standalone offline runner for the non-Eva verified subsystem patch layer
# (RTE, ACSL typing, CIL/CilTransform, WP/Qed/Why3) on framac-dropin-src:local.
#
#   run_non_eva_dropin.sh <Frama-C-Verification root> <output dir>
set -uo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
OUT="${2:?output dir}"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"
HERE="${ROOT}/dropin-integration/non_eva_patch"
KERNEL_DIR="${ROOT}/dropin-integration/kernel_patch"
SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
PTESTS_JOBS="${PTESTS_JOBS:-$(nproc)}"

SUITES=(
  plugins/rte/tests/basic
  plugins/rte/tests/manual
  plugins/wp/tests/wp_acsl
  plugins/wp/tests/wp_bytes
  plugins/wp/tests/wp_typed
  plugins/wp/tests/wp_tip
  plugins/wp/tests/wp_bts
)

fail() { echo "[non_eva] HARNESS FAILURE: $*" >&2; exit 2; }

phase() {
  local label="$1" dir="${OUT}/$1"
  mkdir -p "${dir}"
  echo "[non_eva] === ${label}: $(frama-c -version)"
  frama-c -version > "${dir}/version.txt"
  git -C "${SRC}" log -1 --format=%H > "${dir}/commit.txt"

  python3 "${HERE}/non_eva_report.py" replay "${ROOT}" "${dir}/replay.json" \
    > "${dir}/replay.log" 2>&1 || fail "replay (${label})"

  local b; b="$(mktemp -d /tmp/neptests.XXXXXX)"
  tr -d '\r' < "${KERNEL_DIR}/ptests_run.sh" > "${b}/ptests_run.sh"
  PTESTS_JOBS="${PTESTS_JOBS}" bash "${b}/ptests_run.sh" "${label}" "${SUITES[@]}"
  cp "/tmp/${label}-ptests.log" "/tmp/${label}-ptests.json" "/tmp/${label}-results.tgz" "${dir}/"
  rm -rf "${b}"
}

phase native

echo "[non_eva] applying verified-non-eva.patch"
bash "${HERE}/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" > "${OUT}/apply.log" 2>&1 || fail "patch does not apply"
git -C "${SRC}" diff --stat > "${OUT}/patch_stat.txt"

s=$(date +%s.%N)
(cd "${SRC}" && opam exec -- dune build @install) > "${OUT}/build.log" 2>&1 || fail "build failed"
(cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) > "${OUT}/install.log" 2>&1 \
  || fail "install failed"
e=$(date +%s.%N)
python3 -c "print(round(${e} - ${s}, 3))" > "${OUT}/build_seconds.txt"
echo "[non_eva] rebuild + install took $(cat "${OUT}/build_seconds.txt")s"

phase verified

python3 "${HERE}/non_eva_report.py" report "${ROOT}" "${OUT}" "${OUT}/non_eva_dropin_report.json"
