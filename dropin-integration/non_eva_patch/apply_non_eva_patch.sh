#!/usr/bin/env bash
# Applies the strictly disjoint verified non-Eva subsystem patch to a Frama-C
# 35.0~~dev source tree (zero file overlap with kernel_patch/ and engine_patch/).
#
#   apply_non_eva_patch.sh <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_non_eva_cores/ with the 7 extracted non-Eva cores
#    copied read-only from their verified stage directories (rte-verified,
#    acsl-typing-verified, cil-verified, cil-transform-verified,
#    wp-qed-verified, wp-vc-verified, wp-region-why3-verified), one shared
#    zarith_shim.ml, and verified_non_eva_cores.dune (public library
#    frama-c.verified_non_eva_cores).
# 2. Applies verified-non-eva.patch (git apply --check first).
set -euo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_non_eva_cores"

mkdir -p "${DST}"
cp "${ROOT}/rte-verified/rocq/extracted/rte_core_rocq.ml" \
   "${ROOT}/rte-verified/rocq/extracted/rte_core_rocq.mli" \
   "${ROOT}/acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq.ml" \
   "${ROOT}/acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq.mli" \
   "${ROOT}/cil-verified/rocq/extracted/cil_core_rocq.ml" \
   "${ROOT}/cil-verified/rocq/extracted/cil_core_rocq.mli" \
   "${ROOT}/cil-transform-verified/rocq/extracted/cil_transform_core_rocq.ml" \
   "${ROOT}/cil-transform-verified/rocq/extracted/cil_transform_core_rocq.mli" \
   "${ROOT}/wp-qed-verified/rocq/extracted/wp_qed_core_rocq.ml" \
   "${ROOT}/wp-qed-verified/rocq/extracted/wp_qed_core_rocq.mli" \
   "${ROOT}/wp-vc-verified/rocq/extracted/wp_vc_core_rocq.ml" \
   "${ROOT}/wp-vc-verified/rocq/extracted/wp_vc_core_rocq.mli" \
   "${ROOT}/wp-region-why3-verified/rocq/extracted/wp_region_why3_core_rocq.ml" \
   "${ROOT}/wp-region-why3-verified/rocq/extracted/wp_region_why3_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_non_eva_cores.dune" > "${DST}/dune"

cd "${SRC}"
tr -d '\r' < "${HERE}/verified-non-eva.patch" > /tmp/verified-non-eva.patch
git apply --check /tmp/verified-non-eva.patch
git apply /tmp/verified-non-eva.patch
echo "[non_eva_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
