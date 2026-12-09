# syntax=docker/dockerfile:1
# Unified offline toolchain image (framac-certc:local):
#   - Frama-C 35.0~~dev patched with Unified Drop-In v4 (25 Rocq-verified cores)
#     and all 8 Track 1 verified Eva domain plugins (/opt/framac-verified-plugins)
#   - Track B Rocq 9.2.0 + rocq-stdlib 9.2.0 + Flocq 4.2.2 + coq-compcert 3.18
#   - Stock CompCert 3.18 compiler (ccomp + clightgen + runtime headers/lib)
#   - Why3 1.8.2 + Alt-Ergo 2.6.4 + Z3 4.13.3 + CVC5 1.1.2
#   - GCC 14 (with ASan/UBSan) + Clang 19 + Python 3
#
# Built strictly offline from local framac-dropin-src:local and cil-rocq:local.
ARG ROCQ_STAGE=cil-rocq:local
ARG FRAMAC_STAGE=framac-dropin-src:local

FROM ${ROCQ_STAGE} AS rocq_compcert
FROM ${FRAMAC_STAGE}

# Layer Track B Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 (ccomp, clightgen, libs)
# from the identical Debian 13 / OCaml 5.5.2 Track B opam switch.
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/ccomp /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/clightgen /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/rocq /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/rocq.byte /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/rocqchk /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/coqc /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/coqchk /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/coqdep /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/coqtop /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/coqnative /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/coqpp /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/csdpcert /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/bin/votour /home/opam/.opam/5.5/bin/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/lib/compcert /home/opam/.opam/5.5/lib/compcert
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/lib/coq /home/opam/.opam/5.5/lib/coq
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/lib/coq-core /home/opam/.opam/5.5/lib/coq-core
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/lib/rocq-core /home/opam/.opam/5.5/lib/rocq-core
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/lib/rocq-runtime /home/opam/.opam/5.5/lib/rocq-runtime
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/lib/stublibs/dllcoqperf_stubs.so /home/opam/.opam/5.5/lib/stublibs/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/lib/stublibs/dllcoqrun_stubs.so /home/opam/.opam/5.5/lib/stublibs/
COPY --from=rocq_compcert --chown=opam:opam /home/opam/.opam/5.5/share/compcert.ini /home/opam/.opam/5.5/share/compcert.ini

# Copy read-only verified cores and Unified Drop-In v4 patches into a staging tree,
# build and install Unified Drop-In v4 (frama-c-verified) + all 8 Track 1 plugins.
COPY --chown=opam:opam . /tmp/fc-verify-repo

RUN set -euo pipefail \
    && ROOT=/tmp/fc-verify-repo \
    && SRC=/home/opam/frama-c \
    && bash "${ROOT}/dropin-integration/kernel_patch/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/engine_patch/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/non_eva_patch/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/v4_patch/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
    && (cd "${SRC}" && opam exec -- dune build @install) \
    && (cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
    && ln -sf /home/opam/.opam/5.5/bin/frama-c /home/opam/.opam/5.5/bin/frama-c-verified \
    && sudo mkdir -p /opt/framac-verified-plugins \
    && sudo chown -R opam:opam /opt/framac-verified-plugins \
    && DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim" \
       bash "${ROOT}/dropin-integration/eva_plugins/build.sh" "${ROOT}" /opt/framac-verified-plugins \
    && bash "${ROOT}/dropin-integration/engine_patch/build_overlay_plugin.sh" "${ROOT}" /opt/framac-verified-plugins \
    && rm -rf /tmp/fc-verify-repo /tmp/verified-kernel.patch /tmp/verified-non-eva.patch

ENV OPAM_SWITCH_PREFIX="/home/opam/.opam/5.5" \
    PATH="/home/opam/.opam/5.5/bin:${PATH}" \
    FRAMAC_VERIFIED_PLUGINS="/opt/framac-verified-plugins"

LABEL description="Unified offline fc-certc toolchain: Frama-C 35.0~~dev Unified Drop-In v4 + Track B Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 (ccomp) + Why3/Alt-Ergo + GCC/Clang"

WORKDIR /work
