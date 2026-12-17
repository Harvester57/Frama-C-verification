#!/usr/bin/env bash
# Applies Layer 20 (s3_kernel_non_eva_v15_patch: Class B -> Class A1 promotion
# across the S3 kernel and non-Eva stack) to a Frama-C 35.0~~dev source tree
# additively on top of the 19-layer stack (kernel_patch through
# s2_eva_domains_v14_patch).
#
# Introduces NO new src/verified_*_cores/ directory, NO vendored extracted
# .ml/.mli files, NO adapter overlays, and touches NO dune files: existing
# layers already link all 13 extracted cores (Parser_core_rocq,
# Kernel_stdlib_aux_core_rocq, Cil_core_rocq, Cil_transform_core_rocq,
# Acsl_typing_core_rocq, From_pdg_slicing_core_rocq,
# Specialized_plugins_core_rocq, Eacsl_core_rocq, Eacsl_ext_core_rocq,
# Wp_backend_core_rocq, Wp_gap_core_rocq, Wp_region_why3_core_rocq,
# Wp_vc_core_rocq).
#
#   apply_s3_kernel_non_eva_v15_patch.sh [--only <subpatch>] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid <subpatch> values:
#   parser_v15
#   kernel_aux_v15
#   cil_acsl_v15
#   slicing_specialized_v15
#   eacsl_wp_v15
set -euo pipefail

ALL_SUBPATCHES=(
  parser_v15
  kernel_aux_v15
  cil_acsl_v15
  slicing_specialized_v15
  eacsl_wp_v15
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
    echo "[s3_kernel_non_eva_v15_patch] unknown --only sub-patch: ${ONLY}" >&2
    exit 1
  fi
fi

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export S3_KERNEL_NON_EVA_V15_ROOT="${_ROOT}"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[s3_kernel_non_eva_v15_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[s3_kernel_non_eva_v15_patch] empty patch file: ${name}.patch" >&2
    exit 1
  fi
  local tmp_patch="/tmp/s3_kernel_non_eva_v15_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[s3_kernel_non_eva_v15_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in "${ALL_SUBPATCHES[@]}"; do
    apply_one "${sub}"
  done
fi

echo "[s3_kernel_non_eva_v15_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
