#!/usr/bin/env bash
# Five-part differential validation and C99 oracle suite for EvaGlue_core
# (eva-glue-verified, Stage 36):
#   Part A: C99 oracle (c99_eva_glue_oracle.c): dereferencing variants of the
#           #198 reproducers, path chosen on the command line; gcc/clang x
#           -O0/-O2 (-std=c99 -Wall -Wextra -Werror) byte-identical on the
#           defined paths; gcc ASan+UBSan flags every UB variant and no
#           control (clang's sanitizer runtimes are not installed in the image).
#   Part B: live Frama-C reproducers and controls (live/*.c, live/*.sh) of
#           #198, #216, #217, #218, header-driven expectations.
#   Part C: seeded corpus (seeded_programs.py): C99 ground truth vs native Eva
#           (cvalue, cvalue+equality, -eva-precision 0..4) vs the extracted
#           model (partc_model.ml: api_read_alarms vs api_read_alarms_upstream)
#           [vs the patched verified-equality drop-in plug-in when the
#           drop-in sources are staged next to eva-glue-verified/].
#   Part D: OCaml probe loaded into live Frama-C (diff_probe_upstream.ml)
#           exercising the real Eva__Alarmset vs the extracted model
#           (diff_probe_extracted.ml partd); live -eva-precision table and
#           kernel -warn-* defaults vs the model; structural source signatures.
#   Part E: replay of every api_* of the .mli (diff_probe_extracted.ml
#           replay) and intentional mutants of the extracted code.
#
# Runs offline (--network=none) inside framac-dropin-src:local (Frama-C
# 35.0~~dev, sources at /home/opam/frama-c), from a writable copy of the tree
# (see run_diff.ps1). Writes diff_report.json. Exit code: 0 passed,
# 1 failed, 2 harness failure.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${ROOT_DIR}/.." && pwd)"
ROCQ_DIR="${EVA_GLUE_ROCQ_DIR:-${ROOT_DIR}/rocq}"
OUT_FILE="${DIFF_OUT:-${SCRIPT_DIR}/diff_report.json}"
BUILD_DIR="${DIFF_BUILD_DIR:-$(mktemp -d /tmp/eva-glue-diff.XXXXXX)}"
JOBS="${DIFF_JOBS:-$(nproc 2>/dev/null || echo 4)}"
SEED="${DIFF_SEED:-42}"
PROGRAMS="${DIFF_PROGRAMS:-48}"
IMAGE="${DIFF_IMAGE:-framac-dropin-src:local}"
FRAMAC_SRC="${FRAMAC_SRC:-/home/opam/frama-c}"
DROPIN="${DIFF_DROPIN:-1}"
OCAML_WARN="+a-4-9-26-27-32..42-44-45-69-70"

harness_failure() {
  echo "[diff] HARNESS FAILURE: $*" >&2
  exit 2
}

eval "$(opam env 2>/dev/null)" || true
for tool in gcc clang ocamlfind frama-c python3; do
  command -v "${tool}" > /dev/null || harness_failure "${tool} not found"
done
mkdir -p "${BUILD_DIR}"
cd "${BUILD_DIR}"

# ---------------------------------------------------------------------------
# Extracted model: compile once; Part D model side and Part E harness
# ---------------------------------------------------------------------------
cp "${ROCQ_DIR}/zarith_shim.ml" \
   "${ROCQ_DIR}/extracted/eva_glue_core_rocq.ml" \
   "${ROCQ_DIR}/extracted/eva_glue_core_rocq.mli" \
   "${SCRIPT_DIR}/diff_probe_extracted.ml" \
   "${SCRIPT_DIR}/diff_probe_upstream.ml" \
   "${SCRIPT_DIR}/partc_model.ml" \
   "${BUILD_DIR}/"
ocamlfind ocamlopt -package zarith -c zarith_shim.ml || harness_failure "zarith_shim.ml failed to compile"
ocamlfind ocamlopt -package zarith -w -a -c eva_glue_core_rocq.mli eva_glue_core_rocq.ml \
  || harness_failure "eva_glue_core_rocq failed to compile"
ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
  zarith_shim.cmx eva_glue_core_rocq.cmx diff_probe_extracted.ml -o diff_probe_extracted \
  || harness_failure "diff_probe_extracted failed to build"
./diff_probe_extracted partd "${BUILD_DIR}/probe_d_model.txt" || harness_failure "Part D model side failed"

# ---------------------------------------------------------------------------
# Part D: live probe of Eva__Alarmset
# ---------------------------------------------------------------------------
ocamlfind ocamlopt -package frama-c.kernel,frama-c-eva.core -w "${OCAML_WARN}" \
  -shared diff_probe_upstream.ml -o diff_probe_upstream.cmxs || harness_failure "diff_probe_upstream.cmxs failed to build"
DIFF_UPSTREAM_OUT="${BUILD_DIR}/probe_d_upstream.txt" \
  frama-c -load-module ./diff_probe_upstream.cmxs > probe_d.log 2>&1 \
  || { tail -n 30 probe_d.log >&2; harness_failure "Part D probe execution failed"; }
grep '^\[diff-D\]' probe_d.log || true
[[ -s "${BUILD_DIR}/probe_d_upstream.txt" ]] || harness_failure "Part D wrote no probe_d_upstream.txt"

# ---------------------------------------------------------------------------
# Part C: corpus and model side
# ---------------------------------------------------------------------------
python3 -I "${SCRIPT_DIR}/seeded_programs.py" "${BUILD_DIR}/corpus" --count "${PROGRAMS}" --seed "${SEED}" \
  || harness_failure "Part C generation failed"
cp "${BUILD_DIR}/corpus/partc_corpus.ml" "${BUILD_DIR}/"
ocamlfind ocamlopt -package zarith -w -a -c partc_corpus.ml || harness_failure "partc_corpus.ml failed to compile"
ocamlfind ocamlopt -package zarith -w "${OCAML_WARN}" -linkpkg \
  zarith_shim.cmx eva_glue_core_rocq.cmx partc_corpus.cmx partc_model.ml -o partc_model \
  || harness_failure "partc_model failed to build"
./partc_model > "${BUILD_DIR}/partc_model.jsonl" || harness_failure "partc_model failed"

# Optional (v): the drop-in verified-equality plug-in with the fix of
# eva-glue-verified/patches/fix_198_and_adapters.patch: applied to a copy, or already in the sources.
PLUGINS=""
if [[ "${DROPIN}" = "1" && -f "${REPO_ROOT}/dropin-integration/eva_plugins/build.sh" ]]; then
  DT="${BUILD_DIR}/dropin_tree"
  rm -rf "${DT}"
  mkdir -p "${DT}"
  # Every directory dropin-integration/eva_plugins/build.sh reads: it links the cores of all eight
  # drop-in domains into dropin_common.cmxs, whichever adapter is asked for.
  for d in dropin-integration inout-sign-verified equality-verified taint-verified symbolic-locs-verified fval-verified \
           octagons-verified gauges-verified bitwise-offsm-verified multidim-glue-verified; do
    [[ -d "${REPO_ROOT}/${d}" ]] && cp -r "${REPO_ROOT}/${d}" "${DT}/${d}"
  done
  PATCH="${ROOT_DIR}/patches/fix_198_and_adapters.patch"
  # The fix of the patch was later merged into the drop-in sources, where the patch no longer
  # applies. Either way the plug-in is built only from sources that carry the fix (checked next).
  (cd "${DT}" && git apply --check "${PATCH}" && git apply "${PATCH}") > dropin_apply.log 2>&1 \
    || echo "[diff-C] fix patch not applied to the staged drop-in sources (see dropin_apply.log)"
  if grep -q "v, Alarmset.all" "${DT}/dropin-integration/eva_plugins/verified_equality/verified_equality.ml" \
     && DROPIN_ADAPTERS=verified_equality bash "${DT}/dropin-integration/eva_plugins/build.sh" "${DT}" "${BUILD_DIR}/plugins" \
        > dropin_build.log 2>&1 \
     && frama-c -load-module "${BUILD_DIR}/plugins/dropin_common.cmxs,${BUILD_DIR}/plugins/verified_equality.cmxs" \
        -eva-domains help 2>&1 | grep -q "verified-equality"; then
    PLUGINS="${BUILD_DIR}/plugins"
    echo "[diff-C] verified-equality drop-in plug-in built from sources that carry the fix"
  else
    echo "[diff-C] drop-in plug-in not built (see ${BUILD_DIR}/dropin_apply.log, dropin_build.log); Part C (v) skipped"
    tail -n 5 dropin_apply.log dropin_build.log 2>/dev/null || true
  fi
else
  echo "[diff-C] drop-in sources not staged; Part C (v) skipped"
fi

# ---------------------------------------------------------------------------
# Parts A-E and diff_report.json
# ---------------------------------------------------------------------------
rm -f "${OUT_FILE}"
rc=0
python3 -I "${SCRIPT_DIR}/diff_driver.py" run \
  --build "${BUILD_DIR}" --diff-dir "${SCRIPT_DIR}" --rocq-dir "${ROCQ_DIR}" --framac-src "${FRAMAC_SRC}" \
  --seed "${SEED}" --jobs "${JOBS}" --plugins "${PLUGINS}" --image "${IMAGE}" --out "${OUT_FILE}" || rc=$?
[[ -s "${OUT_FILE}" ]] || harness_failure "diff_driver.py wrote no report (rc=${rc})"
echo "[diff] Report written to ${OUT_FILE} (exit code ${rc})"
# The defect rows once more, in the names of the defect ledger (ledger_defects.py).
python3 "${SCRIPT_DIR}/ledger_defects.py" "${OUT_FILE}" || exit 2
if [[ "${rc}" -ne 0 && "${rc}" -ne 1 ]]; then exit 2; fi
exit "${rc}"
