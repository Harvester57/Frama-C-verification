#!/usr/bin/env bash
# Applies the verified-kernel drop-in to a Frama-C source tree.
#
#   apply_kernel_patch.sh <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_cores/ in the Frama-C tree with the extracted cores
#    copied read-only from the stages (ival-verified, fval-verified,
#    builtins-float-verified, cvalue-verified), one Zarith shim, the float
#    shim and its C stubs, and the dune file verified_cores.dune (library
#    frama-c.verified_cores, C stubs built with -frounding-math).
# 2. Applies verified-kernel.patch (git apply --check first): the kernel
#    library depends on frama-c.verified_cores; Int_interval, Int_val, Ival,
#    and the Fval instance of Float_interval call the verified cores.
set -euo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_cores"

mkdir -p "${DST}"
cp "${ROOT}/ival-verified/rocq/extracted/ival_core_rocq.ml" \
   "${ROOT}/ival-verified/rocq/extracted/ival_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/extracted/fval_core_rocq.ml" \
   "${ROOT}/fval-verified/rocq/extracted/fval_core_rocq.mli" \
   "${ROOT}/builtins-float-verified/rocq/extracted/builtins_float_core_rocq.ml" \
   "${ROOT}/builtins-float-verified/rocq/extracted/builtins_float_core_rocq.mli" \
   "${ROOT}/cvalue-verified/rocq/extracted/cvalue_core_rocq.ml" \
   "${ROOT}/cvalue-verified/rocq/extracted/cvalue_core_rocq.mli" \
   "${ROOT}/offsetmap-verified/rocq/extracted/offsetmap_core_rocq.ml" \
   "${ROOT}/offsetmap-verified/rocq/extracted/offsetmap_core_rocq.mli" \
   "${ROOT}/model-verified/rocq/extracted/model_core_rocq.ml" \
   "${ROOT}/model-verified/rocq/extracted/model_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${ROOT}/fval-verified/rocq/float_shim.ml" \
   "${ROOT}/fval-verified/rocq/float_shim_stubs.c" \
   "${DST}/"
# ival-verified's zarith_shim.ml differs from fval-verified's only by its
# first comment line (checked by the host tests): one shim serves all three.
tr -d '\r' < "${HERE}/verified_cores.dune" > "${DST}/dune"

cd "${SRC}"
tr -d '\r' < "${HERE}/verified-kernel.patch" > /tmp/verified-kernel.patch
git apply --check /tmp/verified-kernel.patch
git apply /tmp/verified-kernel.patch
echo "[kernel_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
