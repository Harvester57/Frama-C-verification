#!/usr/bin/env bash
# Applies Layer v10b (glue_v10_patch: upgrading the 13 remaining non_eva_patch
# structural fixes to direct live-data Rocq calls, fixing kernel crash #180 in
# translate_lightweight.ml, and upgrading Parser/KernelSpec/FromPdgSlicing/
# KernelStdlibAux/Taint glue across v4/v6/engine) to a Frama-C 35.0~~dev source
# tree additively on top of the 14-layer 50-core stack (kernel_patch through
# eva_tail_v10_patch).
#
# Introduces NO new src/verified_*_cores/ directory and touches NO dune files:
# every sub-patch upgrades call sites to already-linked verified core libraries
# (frama-c.verified_non_eva_cores, frama-c.verified_v4_cores,
# frama-c.verified_v6_cores, frama-c.verified_engine_cores), with updated
# extracted files automatically picked up by earlier layers from
# parser-verified/, taint-verified/, and kernel-stdlib-aux-verified/.
#
#   apply_glue_v10_patch.sh [--only <subpatch>] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid <subpatch> values:
#   rte_glue_v10
#   wp_tac_glue_v10
#   cil_acsl_glue_v10
#   kernel_180_fix
#   parser_v4_glue_v10
#   kernelspec_fps_v4_glue_v10
#   ksa_v6_glue_v10
#   taint_engine_glue_v10
set -euo pipefail

ALL_SUBPATCHES=(
  rte_glue_v10
  wp_tac_glue_v10
  cil_acsl_glue_v10
  kernel_180_fix
  parser_v4_glue_v10
  kernelspec_fps_v4_glue_v10
  ksa_v6_glue_v10
  taint_engine_glue_v10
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
    echo "[glue_v10_patch] unknown --only sub-patch: ${ONLY}" >&2
    exit 1
  fi
fi

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export GLUE_V10_ROOT="${_ROOT}"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[glue_v10_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[glue_v10_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/glue_v10_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[glue_v10_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in "${ALL_SUBPATCHES[@]}"; do
    apply_one "${sub}"
  done
fi

echo "[glue_v10_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
