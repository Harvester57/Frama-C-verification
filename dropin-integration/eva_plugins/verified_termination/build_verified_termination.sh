#!/usr/bin/env bash
# Self-contained offline build script for vg_bundle.cmxs and
# verified_termination.cmxs inside framac-dropin-src:local or
# framac-realworld-corpus:local (--network=none).
#
# Usage (inside container):
#   bash build_verified_termination.sh <repo_root> <out_dir>
#
# Outputs in <out_dir>:
#   vg_bundle.cmxs            verified-gauges Eva domain (Gauges_core_rocq + adapter)
#   verified_termination.cmxs GaugesTerm_core_rocq + verified_termination plugin
#
# Invocation:
#   frama-c -load-module <out_dir>/vg_bundle.cmxs,<out_dir>/verified_termination.cmxs \
#     -eva -eva-domains verified-gauges -eva-verified-termination \
#     [-eva-termination-emit-variants] [-eva-verified-termination-out report.json] <files.c>
set -euo pipefail

ROOT="$(cd "${1:?repo root}" && pwd)"
OUT="${2:?output dir}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "${OUT}"
OUT="$(cd "${OUT}" && pwd)"

B="$(mktemp -d /tmp/verified-termination-build.XXXXXX)"
trap 'rm -rf "${B}"' EXIT

OCAMLFIND=(ocamlfind)
if ! command -v ocamlfind >/dev/null 2>&1; then
  OCAMLFIND=(opam exec -- ocamlfind)
fi

PKGS_VG="frama-c.kernel,frama-c-eva.core,zarith"
PKGS_TERM="frama-c.kernel,frama-c-eva.core,frama-c-callgraph.core,zarith"
WARN="+a-4-9-40-41-42-44-45-70"

# Sanity-check identical Zarith shim across Gauges_core and GaugesTerm_core
cmp -s "${ROOT}/gauges-term-verified/rocq/zarith_shim.ml" \
       "${ROOT}/gauges-verified/rocq/zarith_shim.ml"

cp "${ROOT}/gauges-term-verified/rocq/zarith_shim.ml" "${B}/"
cp "${ROOT}/gauges-verified/rocq/extracted/gauges_core_rocq.mli" "${B}/"
cp "${ROOT}/gauges-verified/rocq/extracted/gauges_core_rocq.ml" "${B}/"
cp "${ROOT}/gauges-term-verified/rocq/extracted/gauges_term_core_rocq.mli" "${B}/"
cp "${ROOT}/gauges-term-verified/rocq/extracted/gauges_term_core_rocq.ml" "${B}/"
cp "${ROOT}/dropin-integration/eva_plugins/common/dropin_glue.ml" "${B}/"
cp "${ROOT}/dropin-integration/eva_plugins/common/dropin_bridge.ml" "${B}/"
cp "${ROOT}/dropin-integration/eva_plugins/verified_gauges/verified_gauges.ml" "${B}/"
cp "${HERE}/verified_termination.ml" "${B}/"

cd "${B}"

# Build vg_bundle.cmxs (shared Zarith_shim + Gauges_core_rocq + verified-gauges)
"${OCAMLFIND[@]}" ocamlopt -package zarith -c zarith_shim.ml
"${OCAMLFIND[@]}" ocamlopt -package zarith -w -a -c gauges_core_rocq.mli gauges_core_rocq.ml
"${OCAMLFIND[@]}" ocamlopt -package "${PKGS_VG}" -w "${WARN}" -c dropin_glue.ml
"${OCAMLFIND[@]}" ocamlopt -package "${PKGS_VG}" -w "${WARN}" -c dropin_bridge.ml
"${OCAMLFIND[@]}" ocamlopt -package "${PKGS_VG}" -w "${WARN}" -c verified_gauges.ml

"${OCAMLFIND[@]}" ocamlopt -shared -o "${OUT}/vg_bundle.cmxs" \
  zarith_shim.cmx gauges_core_rocq.cmx dropin_glue.cmx dropin_bridge.cmx verified_gauges.cmx

# Build verified_termination.cmxs (Gauges_term_core_rocq + verified_termination)
# Zarith_shim is provided once by vg_bundle.cmxs (or dropin_common.cmxs).
"${OCAMLFIND[@]}" ocamlopt -package zarith -I "${B}" -w -a -c \
  gauges_term_core_rocq.mli gauges_term_core_rocq.ml
"${OCAMLFIND[@]}" ocamlopt -package "${PKGS_TERM}" -I "${B}" \
  -w "${WARN}" -warn-error "${WARN}" -c verified_termination.ml
"${OCAMLFIND[@]}" ocamlopt -shared -o "${OUT}/verified_termination.cmxs" \
  gauges_term_core_rocq.cmx verified_termination.cmx

echo "[build_verified_termination] built ${OUT}/vg_bundle.cmxs and ${OUT}/verified_termination.cmxs"
