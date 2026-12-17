#!/usr/bin/env bash
# Applies Layer 18 (s1_abstract_interp_v13_patch: Class B -> Class A1 promotion
# across the S1 abstract-interpretation stack and companion builtins-float) to
# a Frama-C 35.0~~dev source tree additively on top of the 17-layer stack
# (kernel_patch through wp_rte_ks_v12_patch).
#
# Introduces NO new src/verified_*_cores/ directory, NO vendored extracted
# .ml/.mli files, and touches NO dune files: existing layers already link the
# extracted cores (Fval_core_rocq, Builtins_float_core_rocq, Ival_core_rocq,
# Cvalue_core_rocq, Offsetmap_core_rocq, Model_core_rocq, Hptmap_core_rocq).
#
#   apply_s1_abstract_interp_v13_patch.sh [--only <subpatch>] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid <subpatch> values:
#   fval_v13
#   ival_cvalue_v13
#   offsetmap_v13
#   model_lmap_v13
#   hptmap_v13
set -euo pipefail

ALL_SUBPATCHES=(
  fval_v13
  ival_cvalue_v13
  offsetmap_v13
  model_lmap_v13
  hptmap_v13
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
    echo "[s1_abstract_interp_v13_patch] unknown --only sub-patch: ${ONLY}" >&2
    exit 1
  fi
fi

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export S1_ABSTRACT_INTERP_V13_ROOT="${_ROOT}"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[s1_abstract_interp_v13_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[s1_abstract_interp_v13_patch] empty patch file: ${name}.patch" >&2
    exit 1
  fi
  local tmp_patch="/tmp/s1_abstract_interp_v13_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[s1_abstract_interp_v13_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in "${ALL_SUBPATCHES[@]}"; do
    apply_one "${sub}"
  done
fi

echo "[s1_abstract_interp_v13_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
