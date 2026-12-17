#!/usr/bin/env bash
# Applies Layer 17 (wp_rte_ks_v12_patch: Class B -> Class A1 promotion across
# WP, RTE, and KernelSpec) to a Frama-C 35.0~~dev source tree additively on top
# of the 16-layer stack (kernel_patch through kernel_v11_patch).
#
# Introduces NO new src/verified_*_cores/ directory, NO vendored extracted
# .ml/.mli files, and touches NO dune files: existing layers already link the
# updated extracted cores (KernelSpec_core_rocq, Rte_core_rocq,
# Wp_backend_core_rocq, Wp_vc_core_rocq, Wp_region_why3_core_rocq,
# Wp_gap_core_rocq).
#
#   apply_wp_rte_ks_v12_patch.sh [--only <subpatch>] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid <subpatch> values:
#   kernelspec_v12
#   rte_v12
#   wp_backend_vc_v12
#   wp_region_alias_v12
#   wp_gap_v12
set -euo pipefail

ALL_SUBPATCHES=(
  kernelspec_v12
  rte_v12
  wp_backend_vc_v12
  wp_region_alias_v12
  wp_gap_v12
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
    echo "[wp_rte_ks_v12_patch] unknown --only sub-patch: ${ONLY}" >&2
    exit 1
  fi
fi

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export WP_RTE_KS_V12_ROOT="${_ROOT}"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[wp_rte_ks_v12_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[wp_rte_ks_v12_patch] empty patch file: ${name}.patch" >&2
    exit 1
  fi
  local tmp_patch="/tmp/wp_rte_ks_v12_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[wp_rte_ks_v12_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in "${ALL_SUBPATCHES[@]}"; do
    apply_one "${sub}"
  done
fi

echo "[wp_rte_ks_v12_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
