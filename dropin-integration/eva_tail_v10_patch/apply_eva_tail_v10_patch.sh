#!/usr/bin/env bash
# Applies Layer v10 (eva_tail_v10_patch: wiring BuiltinsFloat_core #107/#110,
# Cvalue_core assume_pointer/backward_binop, InoutSign_core #114--#116, and
# BitwiseOffsm_core #35--#37/#39--#40) to a Frama-C 35.0~~dev source tree
# additively on top of the 13-layer 48-core stack (kernel_patch + engine_patch +
# non_eva_patch + v4_patch + v5_patch + hptmap_kernel_patch + v6_patch +
# eva_ext_patch + eva_core_v7_patch + wp_full_v8_patch + cil_acsl_full_v8_patch +
# wp_gap_v9_patch + eva_gap_v9_patch -> 50-core unified Frama-C binary).
#
#   apply_eva_tail_v10_patch.sh [--only <eva_v10_dune|builtins_split_watch|inout_domain_v10|cvalue_fwd_bwd|offsm_native_v10>] \
#                               <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_eva_v10_cores/ with inout_sign_core_rocq.ml{,i}
#    copied read-only from inout-sign-verified/rocq/extracted/,
#    bitwise_offsm_rocq.ml{,i} copied read-only from
#    bitwise-offsm-verified/rocq/extracted/, shared zarith_shim.ml copied
#    read-only from fval-verified/rocq/, and verified_eva_v10_cores.dune
#    (public library frama-c.verified_eva_v10_cores, (libraries zarith)).
# 2. Applies patches/eva_v10_dune.patch and the 4 disjoint Eva sub-patches
#    under plugins/eva/src/ ONLY.
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_eva_v10_cores"

mkdir -p "${DST}"
cp "${ROOT}/inout-sign-verified/rocq/extracted/inout_sign_core_rocq.ml" \
   "${ROOT}/inout-sign-verified/rocq/extracted/inout_sign_core_rocq.mli" \
   "${ROOT}/bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq.ml" \
   "${ROOT}/bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_eva_v10_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[eva_tail_v10_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[eva_tail_v10_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/eva_v10_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[eva_tail_v10_patch] applied patches/${name}.patch"
}

apply_one "eva_v10_dune"
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "eva_v10_dune" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in builtins_split_watch inout_domain_v10 cvalue_fwd_bwd offsm_native_v10; do
    apply_one "${sub}"
  done
fi

echo "[eva_tail_v10_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
