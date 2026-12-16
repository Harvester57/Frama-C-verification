# syntax=docker/dockerfile:1
# Unified Track B base image: Rocq 9.2.1 + rocq-stdlib 9.2.0 + Flocq 4.2.2 + CompCert 3.18 + OCaml 5.5 + Zarith 1.14.
#
# Published to GHCR as ghcr.io/harvester57/frama-c-verification-track-b:latest by
# .github/workflows/track-b-base.yml. All 52 */docker/Dockerfile.rocq files layer
# thinly on top of this base image.
ARG OPAM_BASE=ocaml/opam:debian-13-ocaml-5.5@sha256:2f2870cc00eb7f66d39715193466107a3f1abd71fed09f078505b02bb21488dd
FROM ${OPAM_BASE}

RUN sudo apt-get update \
    && sudo apt-get install -y --no-install-recommends \
        libgmp-dev \
        pkg-config \
        python3 \
        g++ \
        autoconf \
        automake \
        gcc \
    && sudo rm -rf /var/lib/apt/lists/*

ARG OPAM_REPO_COMMIT=09c2a52c9d3a0e893ae8e4f50c68a41f6cb1896c
RUN git -C /home/opam/opam-repository fetch --depth=1 origin "${OPAM_REPO_COMMIT}" \
    && git -C /home/opam/opam-repository checkout -B master "${OPAM_REPO_COMMIT}" \
    && opam repo add rocq-released https://rocq-prover.org/opam/released \
    && opam update \
    && opam install -y --confirm-level=unsafe-yes -j "$(nproc)" \
        rocq-core.9.2.1 \
        coq-core.9.2.1 \
        rocq-stdlib.9.2.0 \
        coq-flocq.4.2.2 \
        coq-compcert.3.18 \
        zarith.1.14 \
        dune \
        ocamlfind \
    && opam clean -a -c -s --logs

ENV OPAM_SWITCH_PREFIX="/home/opam/.opam/5.5" \
    PATH="/home/opam/.opam/5.5/bin:${PATH}"

LABEL org.opencontainers.image.source="https://github.com/Harvester57/Frama-C-verification" \
      org.opencontainers.image.description="Unified Track B Rocq 9.2.1 + Flocq 4.2.2 + CompCert 3.18 + OCaml 5.5 + Zarith 1.14 base image"

WORKDIR /work
