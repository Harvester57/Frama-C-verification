# Frama-C-Verification Workspace Rules

## 1. Upstream Frama-C Bug Reporting

- Whenever formal verification or differential testing in this repository uncovers an upstream Frama-C defect (soundness bug, crash, or precision defect), do **not** create ad-hoc upstream bug reports inside `Frama-C-Verification`.
- Package, validate, and report all upstream Frama-C bugs in `c:/Users/Florian/OneDrive/Documents/Dev/frama-c/docs/upstream/frama-c/` following the `/upstream-bug-report` skill at `c:/Users/Florian/OneDrive/Documents/Dev/frama-c/skills/upstream-bug-report/SKILL.md`.
- Run all mandatory validation gates (`python tools/upstream_audit/file_upstream.py check NN`, `python tools/check_generated_text.py`, and the upstream filing/docs pytest suites) in the `frama-c` repo before handoff.
- Never file, comment, edit, or push upstream to GitLab without explicit owner go-ahead.

## 2. Offline Docker Execution Under Docker VMM on OneDrive

- Under Docker Desktop's Docker VMM hypervisor on Windows OneDrive paths, `-v` host bind mounts can hang indefinitely under heavy I/O (`dune build`, `why3`, `ocamlopt`).
- Always execute offline (`--network=none`) verification and differential containers using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`.
- Copy inputs into a writable container path (for example, `cp -r /tmp/src /tmp/work`) when running inside non-root `opam` images so extraction and report writes do not hit root-ownership permission errors.

## 3. Unified Formal Verification Stack & Hygiene

- Standardize all verified domains on Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) with identical Dockerfile `RUN` layers before `LABEL` for Docker layer-cache sharing.
- Link C99 semantics bridges directly to upstream `coq-compcert.3.18` modules (`compcert.lib.*`, `compcert.common.*`) with zero manual CompCert mirrors.
- Enforce across every verified domain: zero `Admitted`, zero custom axioms (`Print Assumptions` audited in `verify.sh`), zero `Obj.magic` / `assert false` / `==` / mutable references in extracted OCaml, zero `.lia.cache`/`.nia.cache`/`.nra.cache` files in the repo, LF line endings, explicit `./` or `../` Markdown relative links, and zero emojis.
