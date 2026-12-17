#!/usr/bin/env bash
# Applies Layer 19 (s2_eva_domains_v14_patch: Class B -> Class A1/A2 promotion
# across the S2 Eva domain stack) to a Frama-C 35.0~~dev source tree additively
# on top of the 18-layer stack (kernel_patch through s1_abstract_interp_v13_patch).
#
# Introduces NO new src/verified_*_cores/ directory, NO vendored extracted
# .ml/.mli files, and touches NO dune files: existing layers already link the
# extracted cores (Octagons_core_rocq, Bitwise_offsm_rocq, Inout_sign_core_rocq,
# Gauges_core_rocq, Gauges_term_core_rocq, Equality_core_rocq,
# Symbolic_locs_core_rocq, Taint_core_rocq, Multidim_glue_rocq).
#
# Note: patches/verified_taint_overlay_v14.patch is an additive adapter overlay
# for plugins/verified_eva_domains/src/verified_taint.ml applied right after
# read-only Layer 2 engine_patch/verified-taint-overlay.patch (pass
# --apply-taint-overlay if the verified_eva_domains plugin is present in SRC).
#
#   apply_s2_eva_domains_v14_patch.sh [--only <subpatch>] [--apply-taint-overlay] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid <subpatch> values:
#   offsm_inout_v14
#   taint_hooks_v14
set -euo pipefail

ALL_SUBPATCHES=(
  offsm_inout_v14
  taint_hooks_v14
)

ONLY=""
APPLY_OVERLAY=0
while [ $# -gt 0 ]; do
  case "${1}" in
    --only)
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
        echo "[s2_eva_domains_v14_patch] unknown --only sub-patch: ${ONLY}" >&2
        exit 1
      fi
      ;;
    --apply-taint-overlay)
      APPLY_OVERLAY=1
      shift
      ;;
    *)
      break
      ;;
  esac
done

_ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export S2_EVA_DOMAINS_V14_ROOT="${_ROOT}"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[s2_eva_domains_v14_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[s2_eva_domains_v14_patch] empty patch file: ${name}.patch" >&2
    exit 1
  fi
  local tmp_patch="/tmp/s2_eva_domains_v14_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[s2_eva_domains_v14_patch] applied patches/${name}.patch"
}

if [ -n "${ONLY}" ]; then
  apply_one "${ONLY}"
else
  for sub in "${ALL_SUBPATCHES[@]}"; do
    apply_one "${sub}"
  done
fi

if [ "${APPLY_OVERLAY}" -eq 1 ]; then
  OVERLAY_PATCH="${HERE}/patches/verified_taint_overlay_v14.patch"
  if [ ! -f "${SRC}/plugins/verified_eva_domains/src/verified_taint.ml" ]; then
    echo "[s2_eva_domains_v14_patch] missing plugins/verified_eva_domains/src/verified_taint.ml in ${SRC}" >&2
    exit 1
  fi
  tmp_overlay="/tmp/s2_eva_domains_v14_verified_taint_overlay.patch"
  tr -d '\r' < "${OVERLAY_PATCH}" > "${tmp_overlay}"
  git -C "${SRC}" apply --directory plugins/verified_eva_domains/src --check "${tmp_overlay}"
  git -C "${SRC}" apply --directory plugins/verified_eva_domains/src "${tmp_overlay}"
  rm -f "${tmp_overlay}"
  echo "[s2_eva_domains_v14_patch] applied patches/verified_taint_overlay_v14.patch"
fi

echo "[s2_eva_domains_v14_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
