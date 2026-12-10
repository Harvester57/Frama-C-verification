# syntax=docker/dockerfile:1
# Unified offline toolchain image (framac-certc:local, v2):
#   - Frama-C 35.0~~dev patched with the full 38-core verified stack on main
#     (kernel_patch + engine_patch + non_eva_patch + v4_patch + v5_patch +
#      hptmap_kernel_patch + v6_patch + eva_ext_patch + all 8 Track 1 plugins)
#   - Track B Rocq 9.2.0 + rocq-stdlib 9.2.0 + Flocq 4.2.2 + coq-compcert 3.18
#   - Stock CompCert 3.18 compilers (zero forks):
#       * x86_64-linux  (ccomp, native opam coq-compcert.3.18)
#       * aarch64-linux (ccomp-aarch64, /opt/compcert-aarch64)
#       * riscv64-linux (ccomp-riscv64, /opt/compcert-riscv64)
#   - Debian cross-toolchains (gcc-aarch64-linux-gnu, gcc-riscv64-linux-gnu)
#     + QEMU user-mode (qemu-aarch64, qemu-riscv64) for offline cross parity
#   - Frama-C unsigned-char LP64 machdeps (aarch64, riscv64)
#   - Why3 1.8.2 + Alt-Ergo 2.6.4 + Z3 4.13.3 + CVC5 1.1.2
#   - GCC 14 (with ASan/UBSan) + Clang 19 + Python 3
ARG ROCQ_STAGE=cil-rocq:local
ARG FRAMAC_STAGE=framac-dropin-src:local

# Stage 1: Build stock CompCert 3.18 cross-compilers (aarch64-linux, riscv64-linux)
# from the exact upstream v3.18 source tarball (SHA-256 verified, zero forks).
FROM ${ROCQ_STAGE} AS compcert_cross

USER root
RUN set -euo pipefail \
    && apt-get update \
    && apt-get install -y --no-install-recommends \
       ca-certificates \
       gcc-aarch64-linux-gnu \
       binutils-aarch64-linux-gnu \
       gcc-riscv64-linux-gnu \
       binutils-riscv64-linux-gnu \
    && rm -rf /var/lib/apt/lists/* \
    && mkdir -p /opt/compcert-aarch64 /opt/compcert-riscv64 \
    && chown -R opam:opam /opt/compcert-aarch64 /opt/compcert-riscv64

USER opam
RUN set -euo pipefail \
    && curl -fsSL https://github.com/AbsInt/CompCert/archive/v3.18.tar.gz -o /tmp/compcert-3.18.tar.gz \
    && echo "564b312b3ed3162f02605f0108feb555bd28fe7a80b97ea269c546bcc60c1cf0  /tmp/compcert-3.18.tar.gz" | sha256sum -c - \
    && mkdir -p /tmp/cc-aarch64 /tmp/cc-riscv64 \
    && tar -xzf /tmp/compcert-3.18.tar.gz -C /tmp/cc-aarch64 --strip-components=1 \
    && tar -xzf /tmp/compcert-3.18.tar.gz -C /tmp/cc-riscv64 --strip-components=1 \
    && rm -f /tmp/compcert-3.18.tar.gz \
    && cd /tmp/cc-aarch64 \
    && opam exec -- ./configure aarch64-linux \
       -toolprefix aarch64-linux-gnu- \
       -prefix /opt/compcert-aarch64 \
       -use-external-Flocq \
       -use-external-MenhirLib \
       -ignore-coq-version \
    && opam exec -- make -j"$(nproc)" \
    && opam exec -- make install \
    && cd /tmp/cc-riscv64 \
    && opam exec -- ./configure rv64-linux \
       -toolprefix riscv64-linux-gnu- \
       -prefix /opt/compcert-riscv64 \
       -use-external-Flocq \
       -use-external-MenhirLib \
       -ignore-coq-version \
    && opam exec -- make -j"$(nproc)" \
    && opam exec -- make install \
    && rm -rf /tmp/cc-aarch64 /tmp/cc-riscv64

FROM ${ROCQ_STAGE} AS rocq_compcert
FROM ${FRAMAC_STAGE}

# Install cross-compilation toolchains, QEMU user-mode emulators, and ELF inspection tools
USER root
RUN set -euo pipefail \
    && apt-get update \
    && apt-get install -y --no-install-recommends \
       file \
       gcc-aarch64-linux-gnu \
       binutils-aarch64-linux-gnu \
       libc6-dev-arm64-cross \
       gcc-riscv64-linux-gnu \
       binutils-riscv64-linux-gnu \
       libc6-dev-riscv64-cross \
       qemu-user \
    && rm -rf /var/lib/apt/lists/*
USER opam

# Layer Track B Rocq 9.2 + Flocq 4.2.2 + native CompCert 3.18 (x86_64-linux)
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

# Layer stock CompCert 3.18 cross-compilers (aarch64-linux and riscv64-linux)
COPY --from=compcert_cross --chown=opam:opam /opt/compcert-aarch64 /opt/compcert-aarch64
COPY --from=compcert_cross --chown=opam:opam /opt/compcert-riscv64 /opt/compcert-riscv64

RUN set -euo pipefail \
    && ln -sf /opt/compcert-aarch64/bin/ccomp /home/opam/.opam/5.5/bin/ccomp-aarch64 \
    && ln -sf /opt/compcert-riscv64/bin/ccomp /home/opam/.opam/5.5/bin/ccomp-riscv64

# Copy read-only verified cores and all 8 38-core dropin-integration layers,
# build and install the full 38-core frama-c-verified + all 8 Track 1 plugins,
# and install LP64 unsigned-char Frama-C machdeps (aarch64, riscv64).
COPY --chown=opam:opam . /tmp/fc-verify-repo

RUN set -euo pipefail \
    && ROOT=/tmp/fc-verify-repo \
    && SRC=/home/opam/frama-c \
    && bash "${ROOT}/dropin-integration/kernel_patch/apply_kernel_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/engine_patch/apply_engine_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/non_eva_patch/apply_non_eva_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/v4_patch/apply_v4_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/v5_patch/apply_v5_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/hptmap_kernel_patch/apply_hptmap_kernel_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/v6_patch/apply_v6_patch.sh" "${ROOT}" "${SRC}" \
    && bash "${ROOT}/dropin-integration/eva_ext_patch/apply_eva_ext_patch.sh" "${ROOT}" "${SRC}" \
    && (cd "${SRC}" && opam exec -- dune build @install) \
    && (cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
    && ln -sf /home/opam/.opam/5.5/bin/frama-c /home/opam/.opam/5.5/bin/frama-c-verified \
    && sudo mkdir -p /opt/framac-verified-plugins \
    && sudo chown -R opam:opam /opt/framac-verified-plugins \
    && DROPIN_ADAPTERS="verified_sign verified_equality verified_symbolic_locs verified_octagon verified_gauges verified_bitwise verified_multidim" \
       bash "${ROOT}/dropin-integration/eva_plugins/build.sh" "${ROOT}" /opt/framac-verified-plugins \
    && bash "${ROOT}/dropin-integration/engine_patch/build_overlay_plugin.sh" "${ROOT}" /opt/framac-verified-plugins \
    && SH="$(/home/opam/.opam/5.5/bin/frama-c -print-share-path)" \
    && python3 -c 'import pathlib, re, sys; md_dir = pathlib.Path(sys.argv[1]); base = (md_dir / "machdep_gcc_x86_64.yaml").read_text(encoding="utf-8"); mk = lambda name, defs: "\n".join(line + ("" if line.strip() != "custom_defs:" else "\n    __CHAR_UNSIGNED__: \x271\x27" + "".join("\n    " + d for d in defs)) for line in base.replace("char_is_unsigned: false", "char_is_unsigned: true", 1).replace("machdep_name: machdep_gcc_x86_64", "machdep_name: machdep_" + name, 1).replace("- -m64", "- -funsigned-char", 1).splitlines() if not re.match(r"^\s+__(x86_64|x86_64__|amd64|amd64__|SSE|MMX|FXSR)", line)) + "\n"; (md_dir / "machdep_aarch64.yaml").write_text(mk("aarch64", ["__aarch64__: \x271\x27"]), encoding="utf-8", newline="\n"); (md_dir / "machdep_riscv64.yaml").write_text(mk("riscv64", ["__riscv: \x271\x27", "__riscv_xlen: \x2764\x27"]), encoding="utf-8", newline="\n")' "${SH}/machdeps" \
    && /home/opam/.opam/5.5/bin/ccomp-aarch64 -version \
    && /home/opam/.opam/5.5/bin/ccomp-riscv64 -version \
    && qemu-aarch64 --version \
    && qemu-riscv64 --version \
    && /home/opam/.opam/5.5/bin/frama-c-verified -machdep help | grep -q aarch64 \
    && /home/opam/.opam/5.5/bin/frama-c-verified -machdep help | grep -q riscv64 \
    && rm -rf /tmp/fc-verify-repo /tmp/verified-kernel.patch /tmp/verified-engine.patch /tmp/verified-non-eva.patch

ENV OPAM_SWITCH_PREFIX="/home/opam/.opam/5.5" \
    PATH="/home/opam/.opam/5.5/bin:${PATH}" \
    FRAMAC_VERIFIED_PLUGINS="/opt/framac-verified-plugins"

LABEL description="Unified offline fc-certc v2 toolchain: Frama-C 35.0~~dev 38-core verified stack + Track B Rocq 9.2 + Flocq 4.2.2 + Stock CompCert 3.18 (x86_64/aarch64/riscv64) + QEMU user-mode + Why3/Alt-Ergo + GCC/Clang"

WORKDIR /work
