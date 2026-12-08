#!/usr/bin/env bash
# Applies the verified-engine drop-in to a Frama-C source tree.
#
#   apply_engine_patch.sh <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_engine_cores/ in the Frama-C tree with the extracted
#    Taint_core copied read-only from taint-verified/rocq/ (taint_core_rocq.ml,
#    taint_core_rocq.mli, zarith_shim.ml) and the dune file
#    verified_engine_cores.dune (library frama-c.verified_engine_cores). The
#    directory and library names differ from the Track 2 kernel patch
#    (src/verified_cores, frama-c.verified_cores): the two patches share no
#    file.
# 2. Applies verified-engine.patch (git apply --check first): Eva depends on
#    frama-c.verified_engine_cores; Mem_exec extends its cache-key and output
#    bases with the bases written by ACSL taint annotations (#34); trace
#    partitioning joins all states of a statement that closes a tainted
#    control scope (#48). Both decisions are made by the extracted core
#    through plugins/eva/src/utils/engine_taint_hooks.ml.
set -euo pipefail

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_engine_cores"

mkdir -p "${DST}"
cp "${ROOT}/taint-verified/rocq/extracted/taint_core_rocq.ml" \
   "${ROOT}/taint-verified/rocq/extracted/taint_core_rocq.mli" \
   "${ROOT}/taint-verified/rocq/zarith_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_engine_cores.dune" > "${DST}/dune"

cd "${SRC}"
tr -d '\r' < "${HERE}/verified-engine.patch" > /tmp/verified-engine.patch
git apply --check /tmp/verified-engine.patch
git apply /tmp/verified-engine.patch
echo "[engine_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
