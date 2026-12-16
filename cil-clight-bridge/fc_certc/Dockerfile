# syntax=docker/dockerfile:1
# Unified offline toolchain image (framac-certc:local, v3 / 50-core):
#   - Frama-C 35.0~~dev built directly from the 50-core frama-c-verified fork
#     (Drop-In v11: Hptmap_core, all 8 built-in verified-* Eva domains, and
#      the built-in verified-heuristic plugin)
#   - Track B Rocq 9.2.1 + rocq-stdlib 9.2.0 + Flocq 4.2.2 + coq-compcert 3.18
#   - Stock CompCert 3.18 compilers (zero forks):
#       * x86_64-linux  (ccomp, native opam coq-compcert.3.18)
#       * aarch64-linux (ccomp-aarch64, /opt/compcert-aarch64)
#       * riscv64-linux (ccomp-riscv64, /opt/compcert-riscv64)
#   - Debian cross-toolchains (gcc-aarch64-linux-gnu, gcc-riscv64-linux-gnu)
#     + QEMU user-mode (qemu-aarch64, qemu-riscv64) for offline cross parity
#   - Frama-C unsigned-char LP64 machdeps (aarch64, riscv64)
#   - Why3 1.8.2 + Alt-Ergo 2.6.4 + Z3 4.13.3 + CVC5 1.1.2
#   - GCC 14 (with ASan/UBSan) + Clang 19 + Python 3
#   - Pre-built fc-certc OCaml bridge tools layered AFTER Frama-C install so
#     rebuilding fc_certc tools reuses the cached 50-core Frama-C layer.
#
# Build (fresh from framac-dropin-src:local + frama-c-verified checkout):
#   docker build -f cil-clight-bridge/fc_certc/Dockerfile \
#     --build-context framac-verified=../frama-c-verified \
#     -t framac-certc:local .
#
# Build (strictly offline --network=none reusing local cross-toolchain base):
#   docker build --network=none -f cil-clight-bridge/fc_certc/Dockerfile \
#     --build-arg BASE_MODE=prebuilt \
#     --build-arg PREBUILT_BASE=framac-certc:v2-38core-base \
#     --build-context framac-verified=../frama-c-verified \
#     -t framac-certc:local .

ARG ROCQ_STAGE=frama-c-verification-track-b:local
ARG FRAMAC_STAGE=framac-dropin-src:local
ARG PREBUILT_BASE=framac-certc:v2-38core-base
ARG BASE_MODE=fresh

# Stage 1: Build stock CompCert 3.18 cross-compilers (aarch64-linux, riscv64-linux)
# from the exact upstream v3.18 source tarball (SHA-256 verified, zero forks).
# Only executed when BASE_MODE=fresh.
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

# Base path A: Fresh build from framac-dropin-src:local + apt cross-toolchains + CompCert cross.
FROM ${FRAMAC_STAGE} AS base_fresh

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

COPY --from=compcert_cross --chown=opam:opam /opt/compcert-aarch64 /opt/compcert-aarch64
COPY --from=compcert_cross --chown=opam:opam /opt/compcert-riscv64 /opt/compcert-riscv64

RUN set -euo pipefail \
    && ln -sf /opt/compcert-aarch64/bin/ccomp /home/opam/.opam/5.5/bin/ccomp-aarch64 \
    && ln -sf /opt/compcert-riscv64/bin/ccomp /home/opam/.opam/5.5/bin/ccomp-riscv64

# Base path B: Strictly offline rebuild reusing preinstalled cross-toolchains/QEMU
# while refreshing Track B Rocq 9.2.1 + native CompCert 3.18 from ROCQ_STAGE.
FROM ${PREBUILT_BASE} AS base_prebuilt

USER opam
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

# Stage 2: Build and install the 50-core frama-c-verified fork (Drop-In v11),
# preserving /home/opam/frama-c/tests (626 upstream ptests C files) intact.
FROM base_${BASE_MODE} AS framac_50core

USER opam
COPY --from=framac-verified --chown=opam:opam \
    dune dune-project opam VERSION VERSION_CODENAME \
    configurator.ml tests_configurator.ml \
    LICENSE Changelog Changelog_detailed.md ACKNOWLEDGEMENTS.md README.md \
    /tmp/frama-c-verified-src/
COPY --from=framac-verified --chown=opam:opam bin /tmp/frama-c-verified-src/bin
COPY --from=framac-verified --chown=opam:opam dev /tmp/frama-c-verified-src/dev
COPY --from=framac-verified --chown=opam:opam doc /tmp/frama-c-verified-src/doc
COPY --from=framac-verified --chown=opam:opam headers /tmp/frama-c-verified-src/headers
COPY --from=framac-verified --chown=opam:opam LICENSES /tmp/frama-c-verified-src/LICENSES
COPY --from=framac-verified --chown=opam:opam man /tmp/frama-c-verified-src/man
COPY --from=framac-verified --chown=opam:opam plugins /tmp/frama-c-verified-src/plugins
COPY --from=framac-verified --chown=opam:opam share /tmp/frama-c-verified-src/share
COPY --from=framac-verified --chown=opam:opam src /tmp/frama-c-verified-src/src
COPY --from=framac-verified --chown=opam:opam tests /tmp/frama-c-verified-src/tests
COPY --from=framac-verified --chown=opam:opam tools /tmp/frama-c-verified-src/tools
COPY --from=framac-verified --chown=opam:opam verified/VERIFIED_MANIFEST.json /tmp/frama-c-verified-src/verified/VERIFIED_MANIFEST.json

RUN set -euo pipefail \
    && SRC=/tmp/frama-c-verified-src \
    && (cd "${SRC}" && opam exec -- dune build --release @install) \
    && rm -rf /home/opam/.opam/5.5/lib/frama-c* /home/opam/.opam/5.5/share/frama-c* \
    && sudo rm -rf /opt/framac-verified-plugins \
    && (cd "${SRC}" && opam exec -- dune install --release --prefix /home/opam/.opam/5.5) \
    && ln -sf /home/opam/.opam/5.5/bin/frama-c /home/opam/.opam/5.5/bin/frama-c-verified \
    && sudo mkdir -p /opt/framac-verified \
    && sudo chown -R opam:opam /opt/framac-verified \
    && cp "${SRC}/verified/VERIFIED_MANIFEST.json" /opt/framac-verified/VERIFIED_MANIFEST.json \
    && SH="$(/home/opam/.opam/5.5/bin/frama-c -print-share-path)" \
    && python3 -c 'import pathlib, re, sys; md_dir = pathlib.Path(sys.argv[1]); base = (md_dir / "machdep_gcc_x86_64.yaml").read_text(encoding="utf-8"); mk = lambda name, defs: "\n".join(line + ("" if line.strip() != "custom_defs:" else "\n    __CHAR_UNSIGNED__: \x271\x27" + "".join("\n    " + d for d in defs)) for line in base.replace("char_is_unsigned: false", "char_is_unsigned: true", 1).replace("machdep_name: machdep_gcc_x86_64", "machdep_name: machdep_" + name, 1).replace("- -m64", "- -funsigned-char", 1).splitlines() if not re.match(r"^\s+__(x86_64|x86_64__|amd64|amd64__|SSE|MMX|FXSR)", line)) + "\n"; (md_dir / "machdep_aarch64.yaml").write_text(mk("aarch64", ["__aarch64__: \x271\x27"]), encoding="utf-8", newline="\n"); (md_dir / "machdep_riscv64.yaml").write_text(mk("riscv64", ["__riscv: \x271\x27", "__riscv_xlen: \x2764\x27"]), encoding="utf-8", newline="\n")' "${SH}/machdeps" \
    && /home/opam/.opam/5.5/bin/rocq -v \
    && /home/opam/.opam/5.5/bin/ccomp -version \
    && /home/opam/.opam/5.5/bin/ccomp-aarch64 -version \
    && /home/opam/.opam/5.5/bin/ccomp-riscv64 -version \
    && qemu-aarch64 --version \
    && qemu-riscv64 --version \
    && /home/opam/.opam/5.5/bin/frama-c-verified -version \
    && /home/opam/.opam/5.5/bin/frama-c-verified -machdep help | grep -q aarch64 \
    && /home/opam/.opam/5.5/bin/frama-c-verified -machdep help | grep -q riscv64 \
    && /home/opam/.opam/5.5/bin/frama-c-verified -no-unicode -eva-domains help > /tmp/domains.txt \
    && for d in verified-sign verified-equality verified-taint verified-symbolic-locs verified-octagon verified-gauges verified-bitwise verified-multidim; do \
         grep -q "${d}" /tmp/domains.txt || { echo "Missing built-in domain: ${d}" >&2; exit 1; }; \
       done \
    && /home/opam/.opam/5.5/bin/frama-c-verified -no-unicode -verified-heuristic-help | grep -q -- "-verified-heuristic-mode" \
    && rm -rf /tmp/domains.txt /tmp/frama-c-verified-src

# Stage 3: Layer fc-certc OCaml bridge tools AFTER Frama-C install so Wave 2/3
# tool rebuilds reuse the cached 50-core Frama-C layer cleanly and quickly.
FROM framac_50core AS final

ENV OPAM_SWITCH_PREFIX="/home/opam/.opam/5.5" \
    PATH="/home/opam/.opam/5.5/bin:${PATH}"

USER opam
RUN sudo mkdir -p /opt/fc-certc/rocq/extracted /opt/fc-certc/fc_certc \
    && sudo chown -R opam:opam /opt/fc-certc

COPY --chown=opam:opam cil-clight-bridge/rocq/zarith_shim.ml /opt/fc-certc/rocq/zarith_shim.ml
COPY --chown=opam:opam cil-clight-bridge/rocq/extracted/cil_clight_bridge_core_rocq.ml /opt/fc-certc/rocq/extracted/cil_clight_bridge_core_rocq.ml
COPY --chown=opam:opam cil-clight-bridge/rocq/extracted/cil_clight_bridge_core_rocq.mli /opt/fc-certc/rocq/extracted/cil_clight_bridge_core_rocq.mli
COPY --chown=opam:opam cil-clight-bridge/rocq/rocq_report.json /opt/fc-certc/rocq/rocq_report.json
COPY --chown=opam:opam cil-clight-bridge/fc_certc/build_tools.sh \
    cil-clight-bridge/fc_certc/export_cil_sexp.ml \
    cil-clight-bridge/fc_certc/parse_clight.ml \
    cil-clight-bridge/fc_certc/cil_clight_validator.ml \
    cil-clight-bridge/fc_certc/fc_certc.py \
    cil-clight-bridge/fc_certc/fc-certc \
    /opt/fc-certc/fc_certc/

RUN set -euo pipefail \
    && chmod +x /opt/fc-certc/fc_certc/build_tools.sh /opt/fc-certc/fc_certc/fc-certc \
    && opam exec -- /opt/fc-certc/fc_certc/build_tools.sh /opt/fc-certc/rocq /opt/fc-certc/fc_certc/_bin \
    && printf '#!/usr/bin/env bash\nset -euo pipefail\nexec /opt/fc-certc/fc_certc/fc-certc "$@"\n' > /home/opam/.opam/5.5/bin/fc-certc \
    && chmod +x /home/opam/.opam/5.5/bin/fc-certc

LABEL description="Unified offline fc-certc v3 toolchain: Frama-C 35.0~~dev 50-core verified fork (Drop-In v11 + verified-heuristic) + Track B Rocq 9.2.1 + Flocq 4.2.2 + Stock CompCert 3.18 (x86_64/aarch64/riscv64) + QEMU user-mode + Why3/Alt-Ergo + GCC/Clang"

WORKDIR /work
