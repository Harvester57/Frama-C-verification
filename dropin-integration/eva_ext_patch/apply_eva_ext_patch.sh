#!/usr/bin/env bash
# Applies the standalone Eva cores drop-in patch layer (eva_ext_patch) to a
# Frama-C 35.0~~dev source tree on top of Unified v5 (kernel_patch +
# engine_patch + non_eva_patch + v4_patch + v5_patch).
#
#   apply_eva_ext_patch.sh [--only <eva_dune|builtins_init|logic_eval|partitioning|numerors|traces|mthread>] \
#                          <Frama-C-Verification root> <Frama-C source tree>
#
# 1. Creates src/verified_eva_ext_cores/ with all 8 extracted standalone Eva
#    cores copied read-only from their verified stage directories
#    (builtins-mem-verified, init-scoping-verified, partitioning-verified,
#    logic-eval-verified, logic-eval-ext-verified, numerors-verified,
#    traces-verified, mthread-verified), shared zarith_shim.ml + float_shim.ml
#    (linking C stubs from frama-c.verified_cores), and verified_eva_ext_cores.dune
#    (public library frama-c.verified_eva_ext_cores).
# 2. Applies patches/eva_dune.patch and the requested disjoint Eva sub-patches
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
DST="${SRC}/src/verified_eva_ext_cores"

mkdir -p "${DST}"
cp "${ROOT}/builtins-mem-verified/rocq/extracted/builtins_mem_core_rocq.ml" \
   "${ROOT}/builtins-mem-verified/rocq/extracted/builtins_mem_core_rocq.mli" \
   "${ROOT}/init-scoping-verified/rocq/extracted/init_scoping_core_rocq.ml" \
   "${ROOT}/init-scoping-verified/rocq/extracted/init_scoping_core_rocq.mli" \
   "${ROOT}/partitioning-verified/rocq/extracted/partitioning_core_rocq.ml" \
   "${ROOT}/partitioning-verified/rocq/extracted/partitioning_core_rocq.mli" \
   "${ROOT}/logic-eval-verified/rocq/extracted/logic_eval_core_rocq.ml" \
   "${ROOT}/logic-eval-verified/rocq/extracted/logic_eval_core_rocq.mli" \
   "${ROOT}/logic-eval-ext-verified/rocq/extracted/logic_eval_ext_core_rocq.ml" \
   "${ROOT}/logic-eval-ext-verified/rocq/extracted/logic_eval_ext_core_rocq.mli" \
   "${ROOT}/numerors-verified/rocq/extracted/numerors_core_rocq.ml" \
   "${ROOT}/numerors-verified/rocq/extracted/numerors_core_rocq.mli" \
   "${ROOT}/traces-verified/rocq/extracted/traces_core_rocq.ml" \
   "${ROOT}/traces-verified/rocq/extracted/traces_core_rocq.mli" \
   "${ROOT}/mthread-verified/rocq/extracted/mthread_core_rocq.ml" \
   "${ROOT}/mthread-verified/rocq/extracted/mthread_core_rocq.mli" \
   "${ROOT}/fval-verified/rocq/zarith_shim.ml" \
   "${ROOT}/fval-verified/rocq/float_shim.ml" \
   "${DST}/"
tr -d '\r' < "${HERE}/verified_eva_ext_cores.dune" > "${DST}/dune"

apply_one() {
  local name="$1"
  local patch_file="${HERE}/patches/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "[eva_ext_patch] missing patch file: ${patch_file}" >&2
    exit 1
  fi
  if [ ! -s "${patch_file}" ]; then
    echo "[eva_ext_patch] skipping empty patch: ${name}.patch"
    return 0
  fi
  local tmp_patch="/tmp/eva_ext_${name}.patch"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "[eva_ext_patch] applied patches/${name}.patch"
}

apply_one "eva_dune"
if [ -n "${ONLY}" ]; then
  if [ "${ONLY}" != "eva_dune" ]; then
    apply_one "${ONLY}"
  fi
else
  for sub in builtins_init logic_eval partitioning numerors traces mthread; do
    apply_one "${sub}"
  done
fi

echo "[eva_ext_patch] applied to $(git -C "${SRC}" log -1 --format=%h) ($(git -C "${SRC}" diff --stat | tail -1))"
