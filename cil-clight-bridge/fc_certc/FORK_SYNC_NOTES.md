# Fork Synchronization Notes: Bundling `fc-certc` (Tier B) into `../frama-c-verified`

This document specifies the exact source-of-truth files under [cil-clight-bridge](../README.md) needed to bundle `fc-certc` (50-core verified Frama-C + Rocq 9.2 Tier B `CilClightBridge_core` validator + stock CompCert 3.18 `x86_64`/`aarch64`/`riscv64` toolchain) into `../frama-c-verified` (`Harvester57/Frama-C-verified-fork`) while preserving strict one-way provenance from `Frama-C-Verification`.

On feature branch `feat/fc-certc-tier-b`, zero edits are made to `../frama-c-verified`. All Tier B changes live exclusively under `cil-clight-bridge/` and are synchronized into `../frama-c-verified` only after merging to `main`.

## 1. Authoritative Files to Sync (Read-Only from `Frama-C-Verification`)

Never hand-edit extracted OCaml files inside `../frama-c-verified`. Always sync verbatim from `cil-clight-bridge/`:

| Source File (in `Frama-C-Verification`) | Role in `frama-c-verified` |
|---|---|
| [zarith_shim.ml](../rocq/zarith_shim.ml) | Stateless GMP/Zarith shim (byte-identical to [fval-verified/rocq/zarith_shim.ml](../../fval-verified/rocq/zarith_shim.ml)) |
| [cil_clight_bridge_core_rocq.ml](../rocq/extracted/cil_clight_bridge_core_rocq.ml) | Rocq 9.2 extracted `CilClightBridge_core` (`50` exported `api_*` ops, `0` `Obj.magic`/`assert false`/`==`/mutable refs) |
| [cil_clight_bridge_core_rocq.mli](../rocq/extracted/cil_clight_bridge_core_rocq.mli) | Extracted OCaml interface (`50` `api_*` signatures) |
| [rocq_report.json](../rocq/rocq_report.json) | Audited proof/assumption/extraction SHA-256 report embedded into Assurance Certificates |
| [export_cil_sexp.ml](./export_cil_sexp.ml) | Frama-C 35.0 plugin exporting post-CIL AST (including indirect calls, struct pass/return by value, user labels & gotos, wide string literals, and trailing flexible array members), machdep, composites, exports/imports, properties, and Eva invariants |
| [parse_clight.ml](./parse_clight.ml) | Strict fail-closed CompCert 3.18 `-dclight` (`.light.c`) lexer/parser supporting indirect function-pointer calls, `-fstruct-passing` struct pass/return lowering, labels & gotos, hoisted wide string literals, flexible array members, Multi-TU `extern`s, packed-struct detection, and unsigned-`char` cross targets |
| [cil_clight_validator.ml](./cil_clight_validator.ml) | Native CLI wrapper around `Cil_clight_bridge_core_rocq` supporting Tier B constructs (indirect calls, struct pass/return, labels/gotos, wide strings), single-TU, `--multi-tu` (`api_validate_multi_tu_checked`), `--symbol-table`, and `--cert-eva` (`api_lower_clight_function`, `api_check_cfg_fixpoint_rel`, `api_check_cfg_module_rel`) |
| [fc_certc.py](./fc_certc.py) | `fc-certc` orchestrator supporting automatic and explicit `--struct-passing` (`-fstruct-passing`), `x86_64-linux`/`aarch64-linux`/`riscv64-linux`, Multi-TU linking, ELF verification, QEMU digests, and JSON/HTML Assurance Certificates |
| [fc-certc](./fc-certc) | Executable shell entrypoint invoking `fc_certc.py` |
| [build_tools.sh](./build_tools.sh) | Offline builder producing `export_cil_sexp.cmxs` and `cil_clight_validator.exe` |

## 2. Tier B Changes in `cil-clight-bridge/`

- **Rocq bridge core (`../rocq/`)**: Added Tier B soundness module [ValidatorTierBSoundness.v](../rocq/ValidatorTierBSoundness.v), label/goto AST constructors (`CSLabel`/`KSLabel`) and validation, indirect function-pointer call validation, struct pass-by-value and `-fstruct-passing` return lowering validation, wide string literal validation, flexible array member support for `>= 2`-field structs, and Tier B negative witnesses in [NegativeWitnesses.v](../rocq/NegativeWitnesses.v).
- **OCaml exporter/parser/validator (`./`)**: Updated [export_cil_sexp.ml](./export_cil_sexp.ml), [parse_clight.ml](./parse_clight.ml), [cil_clight_validator.ml](./cil_clight_validator.ml), and [fc_certc.py](./fc_certc.py) to export, parse, and validate all Tier B C99 constructs fail-closed while preserving all Tier A hygiene invariants.

## 3. Frama-C Fork Toolchain & Machdep Prerequisites

When integrating into `../frama-c-verified` (and its Docker image):

1. **50-Core Verified Frama-C Base**: Ensure `frama-c-verified` is built with the 50-core verified Frama-C stack.
2. **Unsigned-`char` LP64 Frama-C Machdeps**: Install `machdep_aarch64.yaml` and `machdep_riscv64.yaml` inside `$(frama-c -print-share-path)/machdeps/` (generated from `machdep_gcc_x86_64.yaml` with `char_is_unsigned: true`, `-funsigned-char`, and `__CHAR_UNSIGNED__` / `__aarch64__` / `__riscv` macros as in [Dockerfile](./Dockerfile)).
3. **Stock CompCert 3.18 Cross-Compilers & QEMU User-Mode**:
   - Native `x86_64-linux`: `ccomp` from `coq-compcert.3.18`.
   - `aarch64-linux`: stock CompCert 3.18 tarball (SHA-256 `564b312b3ed3162f02605f0108feb555bd28fe7a80b97ea269c546bcc60c1cf0`) configured with `./configure aarch64-linux -toolprefix aarch64-linux-gnu- -prefix /opt/compcert-aarch64` symlinked to `ccomp-aarch64`, plus `gcc-aarch64-linux-gnu`, `libc6-dev-arm64-cross`, and `qemu-user` (`qemu-aarch64 -L /usr/aarch64-linux-gnu`).
   - `riscv64-linux`: stock CompCert 3.18 tarball configured with `./configure rv64-linux -toolprefix riscv64-linux-gnu- -prefix /opt/compcert-riscv64` symlinked to `ccomp-riscv64`, plus `gcc-riscv64-linux-gnu`, `libc6-dev-riscv64-cross`, and `qemu-user` (`qemu-riscv64 -L /usr/riscv64-linux-gnu`).

## 4. Merge-Time Synchronization Procedure

After merging `feat/fc-certc-tier-b` into `main`:

1. In `../frama-c-verified`, run `python verified/scripts/sync_from_verification.py --verification-repo ../Frama-C-Verification` to copy the 10 authoritative files listed in Section 1 into `verified/fc_certc/` and refresh SHA-256 checksums in `VERIFIED_MANIFEST.json`.
2. Run `python verified/scripts/audit_manifest.py` to confirm SHA-256 integrity, extraction hygiene (`0` `Obj.magic`/`assert false`/`==`/mutable refs), and LF line endings.
3. Build `export_cil_sexp.cmxs` and `cil_clight_validator.exe` offline inside the fork image (`--network=none` + `docker cp`, never `-v` bind mounts) via [build_tools.sh](./build_tools.sh) and run a smoke certification on single-TU, Tier B indirect-call/struct-passing, Multi-TU, `aarch64-linux`, and `riscv64-linux` targets.
4. Refresh `frama-c-verified/README.md` with `python3 verified/scripts/render_readme.py` and refresh `Frama-C-Verification` public snapshots with `python tools/ledger/snapshot_surfaces.py`.
