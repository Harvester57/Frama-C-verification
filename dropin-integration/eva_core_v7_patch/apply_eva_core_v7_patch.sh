#!/usr/bin/env bash
# Applies the final 8 standalone Rocq-verified Eva cores drop-in patch layer
# (eva_core_v7_patch) to a Frama-C 35.0~~dev source tree on top of the
# 38-core stack (kernel_patch + engine_patch + non_eva_patch + v4_patch +
# v5_patch + hptmap_kernel_patch + v6_patch + eva_ext_patch -> 46 cores).
#
#   apply_eva_core_v7_patch.sh [--only <eva_v7_dune|eva_infra|eva_glue_engine|eval_subdiv_memexec|domain_product|apron_glue>] \
#                              <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_eva_v7_cores/ with all 8 extracted standalone Eva
#    cores copied read-only from their verified stage directories
#    (eva-infra-verified, apron-glue-verified, eva-glue-verified,
#    memexec-verified, eval-transfer-verified, domain-product-verified,
#    subdivided-eval-verified, engine-verified), shared zarith_shim.ml +
#    float_shim.ml (linking C stubs from frama-c.verified_cores), and
#    verified_eva_v7_cores.dune (public library frama-c.verified_eva_v7_cores).
# 2. Applies patches/eva_v7_dune.patch and the requested disjoint Eva
#    sub-patches under plugins/eva/src/ ONLY.
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing sub-patch name for --only}"
  shift 2
fi

ROOT="$(cd "${1:?Frama-C-Verification root}" && pwd)"
SRC="$(cd "${2:?Frama-C source tree}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DST="${SRC}/src/verified_eva_v7_cores"

mkdir -p "${DST}"
cp "${ROOT}/eva-infra-verified/rocq/extracted/eva_infra_core_rocq.ml" \
   "${ROOT}/eva-infra-verified/rocq/extracted/eva_infra_core_rocq.mli" \
   "${ROOT}/apron-glue-verified/rocq/extracted/apron_glue_core_rocq.ml" \
   "${ROOT}/apron-glue-verified/rocq/extracted/apron_glue_core_rocq.mli" \
   "${ROOT}/eva-glue-verified/rocq/extracted/eva_glue_core_rocq.ml" \
   "${ROOT}/eva-glue-verified/rocq/extracted/eva_glue_core_rocq.mli" \
   "${ROOT}/memexec-verified/rocq/extracted/memexec_core_rocq.ml" \
   "${ROOT}/memexec-verified/rocq/extracted/memexec_core_rocq.mli" \
   "${ROOT}/eval-transfer-verified/rocq/extracted/eval_transfer_core_rocq.ml" \
   "${ROOT}/eval-transfer-verified/rocq/extracted/eval_transfer_core_rocq.mli" \
   "${ROOT}/domain-product-verified/rocq/extracted/domain_product_core_rocq.ml" \
   "${ROOT}/domain-product-verified/rocq/extracted/domain_product_core_rocq.mli" \
   "${ROOT}/subdivided-eval-verified/rocq/extracted/subdivided_eval_rocq.ml" \
   "${ROOT}/subdivided-eval-verified/rocq/extracted/subdivided_eval_rocq.mli" \
   "${ROOT}/engine-verified/rocq/extracted/engine_core_rocq.ml" \
   "${ROOT}/engine-verified/rocq/extracted/engine_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${ROOT}/fval-verified/rocq/float_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_eva_v7_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[eva_core_v7_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[eva_core_v7_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/eva_v7_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[eva_core_v7_patch] applied patches/${name}.patch"
}

apply_one "eva_v7_dune"
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "eva_v7_dune" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in eva_infra eva_glue_engine eval_subdiv_memexec domain_product apron_glue; do
    apply_one "${sub}"
  done
fi

echo "[eva_core_v7_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
