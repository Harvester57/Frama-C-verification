#!/usr/bin/env bash
# Apply Drop-In v8b (CIL + CilTransform + ACSL Typing full wiring) additively
# on top of the 46-core verified stack (specifically requiring non_eva_patch
# which compiles and exports frama-c.verified_non_eva_cores).
#
# Usage:
#   apply_cil_acsl_full_v8_patch.sh [--only <subpatch>] <Frama-C-Verification root> <Frama-C source tree>
#
# Valid --only values:
#   cil_core_full | cil_transform_full | acsl_typing_full
set -euo pipefail

ONLY=""
if [ "${1:-}" = "--only" ]; then
  ONLY="${2:?missing subpatch name after --only}"
  shift 2
fi

REPO="${1:?usage: apply_cil_acsl_full_v8_patch.sh [--only <subpatch>] <repo> <framac_src>}"
SRC="${2:?usage: apply_cil_acsl_full_v8_patch.sh [--only <subpatch>] <repo> <framac_src>}"
PATCH_DIR="${REPO}/dropin-integration/cil_acsl_full_v8_patch/patches"

if [ ! -d "${SRC}/src/verified_non_eva_cores" ]; then
  echo "error: ${SRC}/src/verified_non_eva_cores not found; apply non_eva_patch first" >&2
  exit 2
fi

for core in cil_core_rocq cil_transform_core_rocq acsl_typing_core_rocq; do
  if [ ! -f "${SRC}/src/verified_non_eva_cores/${core}.ml" ]; then
    echo "error: missing ${core}.ml in ${SRC}/src/verified_non_eva_cores" >&2
    exit 2
  fi
done

apply_one() {
  local name="$1"
  local patch_file="${PATCH_DIR}/${name}.patch"
  if [ ! -f "${patch_file}" ]; then
    echo "error: missing patch ${patch_file}" >&2
    exit 2
  fi
  local tmp_patch
  tmp_patch="$(mktemp "/tmp/cil_acsl_v8_${name}.XXXXXX.patch")"
  tr -d '\r' < "${patch_file}" > "${tmp_patch}"
  git -C "${SRC}" apply --check "${tmp_patch}"
  git -C "${SRC}" apply "${tmp_patch}"
  rm -f "${tmp_patch}"
  echo "applied: ${name}.patch"
}

if [ -n "${ONLY}" ]; then
  case "${ONLY}" in
    cil_core_full|cil_transform_full|acsl_typing_full)
      apply_one "${ONLY}"
      ;;
    *)
      echo "error: unknown --only target '${ONLY}'" >&2
      exit 2
      ;;
  esac
else
  for name in cil_core_full cil_transform_full acsl_typing_full; do
    apply_one "${name}"
  done
fi
