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
#   dropin_common.cmxs    Zarith_shim, Float_shim (+ C stubs) and the shared glue
#   verified_<d>.cmxs     one per verified domain
set -euo pipefail

ROOT="$(cd "${1:?repo root}" && pwd)"
OUT="${2:?output dir}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"
B="$(mktemp -d /tmp/dropin-build.XXXXXX)"
PKGS="frama-c.kernel,frama-c-eva.core,zarith"
# Warnings for the hand-written adapters: everything except the noisy ones
# also disabled by Frama-C's own build (fragile matches, unused opens/values).
WARN="+a-4-9-40-41-42-44-45-70"

cp "${ROOT}/inout-sign-verified/rocq/zarith_shim.ml" "${B}/"
cp "${ROOT}/fval-verified/rocq/float_shim.ml" "${ROOT}/fval-verified/rocq/float_shim_stubs.c" "${B}/"
for core in inout-sign:inout_sign_core_rocq equality:equality_core_rocq \
            taint:taint_core_rocq symbolic-locs:symbolic_locs_core_rocq; do
  d="${core%%:*}"; m="${core##*:}"
  cp "${ROOT}/${d}-verified/rocq/extracted/${m}.ml" "${ROOT}/${d}-verified/rocq/extracted/${m}.mli" "${B}/"
done
cp "${HERE}"/common/*.ml "${B}/"
for p in "${HERE}"/verified_*/; do cp "${p}"*.ml "${B}/"; done
cd "${B}"

# The shims of all four domain cores are byte-identical (checked by the host
# tests); one copy is linked once, in dropin_common.cmxs.
ocamlfind ocamlopt -package zarith -c zarith_shim.ml
ocamlfind ocamlopt -package zarith -c float_shim.ml
ocamlfind ocamlopt -ccopt "-O2 -frounding-math -fPIC" -c float_shim_stubs.c
ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c dropin_glue.ml
ocamlfind ocamlopt -shared -o "${OUT}/dropin_common.cmxs" \
  zarith_shim.cmx float_shim.cmx dropin_glue.cmx float_shim_stubs.o

ocamlfind ocamlopt -package "${PKGS}" -c dropin_profile.ml
ocamlfind ocamlopt -shared -o "${OUT}/dropin_profile.cmxs" dropin_profile.cmx

build_domain() { # <core module> <adapter module>
  local core="$1" adapter="$2"
  ocamlfind ocamlopt -package zarith -w -a -c "${core}.mli" "${core}.ml"
  ocamlfind ocamlopt -package "${PKGS}" -w "${WARN}" -c "${adapter}.ml"
  ocamlfind ocamlopt -shared -o "${OUT}/${adapter}.cmxs" "${core}.cmx" "${adapter}.cmx"
}

for spec in ${DROPIN_DOMAINS:-inout_sign_core_rocq:verified_sign equality_core_rocq:verified_equality taint_core_rocq:verified_taint symbolic_locs_core_rocq:verified_symbolic_locs}; do
  core="${spec%%:*}"; adapter="${spec##*:}"
  if [ -f "${adapter}.ml" ]; then
    build_domain "${core}" "${adapter}"
    echo "[build] ${adapter}.cmxs"
  fi
done
rm -rf "${B}"
