#!/usr/bin/env bash
# Applies Layer 16 (kernel_v11_patch: Track 2 complete verified-core wiring
# across all 10 files under src/kernel/services/abstract_interp/) to a Frama-C
# 35.0~~dev source tree additively on top of the 15-layer 50-core stack
# (kernel_patch through glue_v10_patch).
#
# Introduces NO new src/verified_*_cores/ directory, NO vendored extracted
# .ml/.mli files, and touches NO dune files: Layer 1 (apply_kernel_patch.sh)
# already links the 5 updated Track 2 extracted cores (Ival_core_rocq,
# Fval_core_rocq, Offsetmap_core_rocq, Cvalue_core_rocq, Model_core_rocq)
# into frama-c.verified_cores.
#
#   apply_kernel_v11_patch.sh [--only <subpatch>] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid <subpatch> values:
#   int_interval_v11
#   int_val_ival_v11
#   fval_v11
#   cvalue_offsetmap_v11
#   model_lmap_v11
set -euo pipefail

ALL_SUBPATCHES=(
  int_interval_v11
  int_val_ival_v11
  fval_v11
  cvalue_offsetmap_v11
  model_lmap_v11
)

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
  found=0
  for s in "${ALL_SUBPATCHES[@]}"; do
    if [ "${s}" = "${ONLY}" ]; then
      found=1
      break
    fi
  done
  if [ "${found}" -ne 1 ]; then
    echo "[kernel_v11_patch] unknown --only sub-patch: ${ONLY}" >&2
    exit 1
  fi
fi

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export KERNEL_V11_ROOT="${_ROOT}"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[kernel_v11_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[kernel_v11_patch] empty patch file: ${name}.patch" >&2
    exit 1
  fi
  local tmp_patch="/tmp/kernel_v11_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[kernel_v11_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in "${ALL_SUBPATCHES[@]}"; do
    apply_one "${sub}"
  done
fi

echo "[kernel_v11_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
