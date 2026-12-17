#!/usr/bin/env bash
# Applies Layer 21 (s4_eva_ext_gap_v16_patch: Class B -> Class A1/A2 promotion
# across the 12 S4 Eva extension/gap stages) to a Frama-C 35.0~~dev source tree
# additively on top of the Layer 1..19 stack (kernel_patch through
# s2_eva_domains_v14_patch; pairwise disjoint from Layer 20
# s3_kernel_non_eva_v15_patch).
#
# Introduces NO new src/verified_*_cores/ directory, NO vendored extracted
# .ml/.mli files, NO adapter overlays, NO eva_plugins/ edits, and touches NO
# dune files: existing layers already link the 12 extracted cores
# (Eva_gap_core_rocq, Builtins_float_core_rocq, Logic_eval_core_rocq,
# Logic_eval_ext_core_rocq, Init_scoping_core_rocq, Builtins_mem_core_rocq,
# Numerors_core_rocq, Mthread_core_rocq, Traces_core_rocq, Eva_glue_core_rocq,
# Domain_product_core_rocq, Memexec_core_rocq).
#
#   apply_s4_eva_ext_gap_v16_patch.sh [--only <subpatch>] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid <subpatch> values:
#   eva_gap_engine_v16
#   eva_gap_domains_v16
#   eva_ext_logic_init_v16
#   eva_ext_v7_v16
set -euo pipefail

ALL_SUBPATCHES=(
  eva_gap_engine_v16
  eva_gap_domains_v16
  eva_ext_logic_init_v16
  eva_ext_v7_v16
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
    echo "[s4_eva_ext_gap_v16_patch] unknown --only sub-patch: ${ONLY}" >&2
    exit 1
  fi
fi

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export S4_EVA_EXT_GAP_V16_ROOT="${_ROOT}"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[s4_eva_ext_gap_v16_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[s4_eva_ext_gap_v16_patch] empty patch file: ${name}.patch" >&2
    exit 1
  fi
  local tmp_patch="/tmp/s4_eva_ext_gap_v16_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[s4_eva_ext_gap_v16_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in "${ALL_SUBPATCHES[@]}"; do
    apply_one "${sub}"
  done
fi

echo "[s4_eva_ext_gap_v16_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
