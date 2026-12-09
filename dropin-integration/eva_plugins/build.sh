#!/usr/bin/env bash
# Builds the drop-in Eva domain plugins against the installed Frama-C
# (framac-analysis:latest, 34.0~beta). Runs inside the container, offline.
#
#   build.sh <repo root> <output dir>
#
# The extracted verified cores and their shims are compiled from the
# read-only originals under <repo root>/*-verified/rocq/ (never copied into
# dropin-integration/). Outputs, in <output dir>:
#   dropin_profile.cmxs   GC counters at exit (loaded in native AND verified runs)
#   dropin_common.cmxs    Zarith_shim, Float_shim (+ C stubs), the four extracted
#                         domain cores and the shared glue; linked once, so that
#                         several verified domains can be loaded together
#   verified_<d>.cmxs     one adapter per verified domain
#
# Load order: -load-module <out>/dropin_common.cmxs,<out>/verified_<d>.cmxs
set -euo pipefail

ROOT="$(cd "${1:?repo root}" && pwd)"
OUT="${2:?output dir}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"
B="$(mktemp -d /tmp/dropin-build.XXXXXX)"
PKGS="frama-c.kernel,frama-c-eva.core,zarith"
# Warnings for the hand-written adapters: everything except the noisy ones
# also disabled by Frama-C's own build (fragile matches, label omissions).
WARN="+a-4-9-40-41-42-44-45-70"

CORES="inout-sign:inout_sign_core_rocq equality:equality_core_rocq \
taint:taint_core_rocq symbolic-locs:symbolic_locs_core_rocq \
octagons:octagons_core_rocq gauges:gauges_core_rocq \
bitwise-offsm:bitwise_offsm_rocq multidim-glue:multidim_glue_rocq"

cp "${ROOT}/inout-sign-verified/rocq/zarith_shim.ml" "${B}/"
cp "${ROOT}/fval-verified/rocq/float_shim.ml" "${ROOT}/fval-verified/rocq/float_shim_stubs.c" "${B}/"
for core in ${CORES}; do
  d="${core%%:*}"; m="${core##*:}"
  cp "${ROOT}/${d}-verified/rocq/extracted/${m}.ml" "${ROOT}/${d}-verified/rocq/extracted/${m}.mli" "${B}/"
done
cp "${HERE}"/common/*.ml "${B}/"
for p in "${HERE}"/verified_*/; do cp "${p}"*.ml "${B}/"; done
cd "${B}"

# The shims of all four domain cores are byte-identical (checked by the host
# tests): one copy is linked, in dropin_common.cmxs.
ocamlfind ocamlopt -package zarith -c zarith_shim.ml
ocamlfind ocamlopt -package zarith -c float_shim.ml
ocamlfind ocamlopt -ccopt "-O2 -frounding-math -fPIC" -c float_shim_stubs.c
core_cmx=()
for core in ${CORES}; do
  m="${core##*:}"
  ocamlfind ocamlopt -package zarith -w -a -c "${m}.mli" "${m}.ml"
  core_cmx+=("${m}.cmx")
done
ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c dropin_glue.ml
ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c dropin_bridge.ml
ocamlfind ocamlopt -shared -o "${OUT}/dropin_common.cmxs" \
  zarith_shim.cmx float_shim.cmx "${core_cmx[@]}" dropin_glue.cmx dropin_bridge.cmx float_shim_stubs.o

ocamlfind ocamlopt -package "${PKGS}" -c dropin_profile.ml
ocamlfind ocamlopt -shared -o "${OUT}/dropin_profile.cmxs" dropin_profile.cmx

for adapter in ${DROPIN_ADAPTERS:-verified_sign verified_equality verified_taint verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim}; do
  if [ -f "${adapter}.ml" ]; then
    ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c "${adapter}.ml"
    ocamlfind ocamlopt -shared -o "${OUT}/${adapter}.cmxs" "${adapter}.cmx"
    echo "[build] ${adapter}.cmxs"
  fi
done
rm -rf "${B}"
