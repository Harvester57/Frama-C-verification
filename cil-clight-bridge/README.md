# cil-clight-bridge and fc-certc v2

Machine-checked CIL <-> CompCert 3.18 `Clight` translation validator, verified AST normalizers, cross-architecture ABI/`machdep` lockstep checker (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`), Multi-TU / Multi-File linking validator proved directly against upstream CompCert 3.18 `Linking`, widened post-fixpoint Eva invariant verifier, and turnkey full-stack C99 verification-and-compilation driver (`fc-certc` v2).

`fc-certc` v2 connects the full **38-core verified Frama-C 35.0~~dev stack** (`frama-c-verified`) directly to stock CompCert 3.18 (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`; zero CompCert forks) through the Rocq 9.2 extracted `CilClightBridge_core` validator so that a target ELF binary is emitted **only** when:

1. All C99 undefined-behavior (RTE/Eva) alarms and required ACSL/WP specifications across all translation units are consolidated `Valid` by `frama-c-verified`.
2. Frama-C's `machdep`, composite (`struct`/`union`) layout table, globals, initializers, post-CIL AST, and cross-TU `extern` interfaces match stock CompCert 3.18's `-dclight` `Clight` ASTs under the Rocq-extracted `CilClightBridge_core` validator (`api_validate_program` / `api_validate_multi_tu`), with zero duplicate strong definitions, zero unwhitelisted unresolved `extern`s, and zero silently dropped CompCert symbols.
3. Every certified binary passes target ELF header verification (`EM_X86_64`, `EM_AARCH64`, `EM_RISCV`) and is accompanied by a machine-readable JSON Assurance Certificate and a self-contained offline HTML traceability report linking per-TU source SHA-256 to compiled binary SHA-256 (and offline QEMU execution digest for cross-compiled embedded targets).

## 1. Rocq 9.2 Verification Summary (`CilClightBridge_core`)

Verified offline on Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) via [verify.sh](./rocq/verify.sh) and recorded in [rocq_report.json](./rocq/rocq_report.json).

| Module | LoC | Theorems | Lemmas | Max Assumption Class | Role |
|---|---:|---:|---:|---|---|
| [CilBridgeTypes.v](./rocq/CilBridgeTypes.v) | 718 | 11 | 1 | `closed` | Extractable CIL/Clight AST, machdep/composite descriptors, 14 `bridge_error` diagnostics |
| [MachdepLockstep.v](./rocq/MachdepLockstep.v) | 1042 | 25 | 11 | `reals` | Multi-architecture (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`) ABI/machdep and bijective composite-env checker proved against upstream CompCert `Ctypes.{sizeof,alignof,field_offset}` |
| [ClightEmbedding.v](./rocq/ClightEmbedding.v) | 181 | 2 | 0 | `reals` | Direct structural embedding into upstream `compcert.cfrontend.Clight` |
| [CilClightShortCircuit.v](./rocq/CilClightShortCircuit.v) | 1445 | 2 | 35 | `reals_compcert` | Verified Clight short-circuit (`&&`/`||`), ternary-assign, and negated-temp-if normalizer proved against `ClightBigstep` |
| [CilClightPostInc.v](./rocq/CilClightPostInc.v) | 215 | 1 | 4 | `reals_compcert` | Verified post-increment/decrement (`$t = x; x = $t +- c`) normalizer proved against `ClightBigstep` |
| [CilClightNormalize.v](./rocq/CilClightNormalize.v) | 1431 | 8 | 40 | `reals_compcert` | Verified CIL & Clight AST normalizers (`reassoc`, `void return`, `__retres`, negated `break`, `stmt_has_continue`-guarded loop folding) |
| [CilClightValidator.v](./rocq/CilClightValidator.v) | 476 | 7 | 1 | `closed` | Decidable translation validator with bijective temp alpha-renaming, `CSIf` branch temp-map join, and `SimplExpr` flattening |
| [ValidatorSoundness.v](./rocq/ValidatorSoundness.v) | 1430 | 10 | 26 | `reals_compcert` | Direct `Clight.eval_expr` / `ClightBigstep.exec_stmt` preservation and Full-Stack UB-Freedom Handoff Theorem |
| [MultiTuLink.v](./rocq/MultiTuLink.v) | 1201 | 6 | 25 | `reals_compcert` | Decidable Multi-TU linking validator (`validate_multi_tu`) proved directly against upstream CompCert 3.18 `Linking.link_list`, `Ctypes.link_composite_defs`, and whole-program `ClightBigstep` UB-freedom |
| [CertifiedEvaDomain.v](./rocq/CertifiedEvaDomain.v) | 1395 | 2 | 23 | `reals` | Multi-width (`i8`/`u8`..`i64`/`u64`, `_Bool`) interval + pointer-bounds abstract domain and widening/join lattice |
| [CertifiedEvaBinopSound.v](./rocq/CertifiedEvaBinopSound.v) | 1027 | 4 | 14 | `reals` | Direct CompCert `Cop` soundness for arithmetic, bitwise, shift, wrap-around, signed-overflow UB guards, and casts |
| [CertifiedEvaExprSound.v](./rocq/CertifiedEvaExprSound.v) | 754 | 1 | 27 | `reals` | Soundness of abstract expression evaluation over `Clight.eval_expr` |
| [CertifiedEvaMemSound.v](./rocq/CertifiedEvaMemSound.v) | 954 | 3 | 14 | `reals` | Direct CompCert `Memory.Mem.load` / `Memory.Mem.store` validity and slot-preservation soundness for arrays and pointer offsets |
| [CertifiedEvaChecker.v](./rocq/CertifiedEvaChecker.v) | 805 | 7 | 3 | `reals_compcert` | Decidable post-fixpoint CFG and acyclic call-DAG module verifier proved inductive and alarm-free against `ClightBigstep` |
| [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | 591 | 28 | 0 | `closed` | 14 adversarial divergence refutations (`refute_naive_*` + `validator_rejects_*`), covering single-TU, cross-arch machdep drift, and 4 Multi-TU linker defects |
| [CilClightBridgeApi.v](./rocq/CilClightBridgeApi.v) | 146 | 6 | 0 | `closed` | 27 extracted `api_*` entrypoints (including `api_aarch64_compcert_cfg`, `api_riscv64_compcert_cfg`, `api_validate_multi_tu`) and faithfulness theorems |
| [Extract.v](./rocq/Extract.v) | 296 | 0 | 0 | N/A | Exhaustive `Print Assumptions` audit (123/123 theorems) and OCaml 5.5 extraction |
| **Total** | **14107** | **123** | **224** | **0 custom axioms** | **347 proved statements; 0 `Admitted`; 6/6 gates passed** |

- **Print Assumptions Audit (123/123 theorems)**: `85` Closed under the global context, `15` `Stdlib.Reals`-only, `23` `Stdlib.Reals` + CompCert's 2 upstream `Events` parameters (`Events.external_functions_sem`, `Events.inline_assembly_sem`); `0` unexpected axioms.
- **Extraction Hygiene**: [cil_clight_bridge_core_rocq.ml](./rocq/extracted/cil_clight_bridge_core_rocq.ml) (`7182` LoC) and [cil_clight_bridge_core_rocq.mli](./rocq/extracted/cil_clight_bridge_core_rocq.mli) (`982` LoC) contain `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, `0` `Rdefinitions`, `0` `Classical`; [zarith_shim.ml](./rocq/zarith_shim.ml) is byte-identical to [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).

## 2. Live `fc-certc` v2 Pipeline Architecture

All driver components live under [fc_certc/](./fc_certc/):

- [export_cil_sexp.ml](./fc_certc/export_cil_sexp.ml): Audited Frama-C 35.0 plugin exporting post-CIL AST, `Machine` machdep parameters, `GCompTag` layout tables, Multi-TU `exports`/`imports`, consolidated `Property_status.Feedback` verdicts, and converged `Eva.Results` post-fixpoint intervals and pointer bounds to JSON.
- [parse_clight.ml](./fc_certc/parse_clight.ml): Pure OCaml lexer and parser for stock CompCert 3.18 `-dclight` (`.light.c`) output across `x86_64`, `aarch64`, and `riscv64` targets, including Multi-TU `extern` declarations (zero CompCert modifications).
- [cil_clight_validator.ml](./fc_certc/cil_clight_validator.ml): Native OCaml executable linking `zarith_shim.ml`, the Rocq-extracted `Cil_clight_bridge_core_rocq`, and `parse_clight.ml` to execute single-TU (`api_validate_program`) and Multi-TU (`--multi-tu` -> `api_validate_multi_tu`) validation, `api_check_machdep` (`x86_64`/`aarch64`/`riscv64`), `api_check_composite_env`, and `CertifiedEvaChecker` (`api_check_cfg_fixpoint_ext`, `api_check_cfg_module`).
- [fc_certc.py](./fc_certc/fc_certc.py) and [fc-certc](./fc_certc/fc-certc): End-to-end Multi-TU & cross-architecture CLI orchestrator, ELF header verifier, offline QEMU user-mode execution digest runner, and offline HTML/JSON Assurance Certificate generator.
- [Dockerfile](./fc_certc/Dockerfile) and [FORK_SYNC_NOTES.md](./fc_certc/FORK_SYNC_NOTES.md): Offline `framac-certc:local` v2 toolchain (38-core verified Frama-C + stock CompCert 3.18 `ccomp`/`ccomp-aarch64`/`ccomp-riscv64` + QEMU user-mode + `aarch64`/`riscv64` machdeps) and fork synchronization guide for `../frama-c-verified`.

Usage inside `framac-certc:local`:

```bash
fc-certc --target {x86_64-linux,aarch64-linux,riscv64-linux} [--wp] [--cert-eva] \
  file1.c [file2.c ...] -o output.bin --cert output.cert.json --html output.cert.html
```

## 3. Flagship Single-TU Showcase Results (5/5 Certified, 20/30 `CertifiedEvaChecker`, 100% 4-Way Oracle Parity)

Executed strictly offline inside `framac-certc:local` (38-core verified Frama-C stack) via [run_showcase.sh](./showcase/run_showcase.sh) and recorded in [certc_report.json](./reports/certc_report.json).

| Module | Source | WP | RTE/Eva Alarms | ACSL/WP Valid | Bridge (`VOk`) | `CertifiedEvaChecker` | Digest | `ccomp -O2` (ms) | `gcc -O2` (ms) | `clang -O2` (ms) | 4-Way Oracle Parity | Certificate |
|---|---|---|---:|---:|---|---|---|---|---:|---:|---:|---|
| `01_chacha20_crypto` | [chacha20.c](./showcase/01_chacha20_crypto/chacha20.c) | No | 0 unproved | 2/2 | 6/6 fns `ok` | `6/6` (100% DAG-verified) | `2cc21f6c` | 3.214 | 1.691 | 0.938 | 4/4 bit-exact | [JSON](./reports/certs/01_chacha20_crypto.cert.json) / [HTML](./reports/certs/01_chacha20_crypto.cert.html) |
| `02_tlv_packet_parser` | [tlv_parser.c](./showcase/02_tlv_packet_parser/tlv_parser.c) | No | 0 unproved | 2/2 | 6/6 fns `ok` | `4/6` | `8c0bac32` | 1.261 | 0.975 | 0.599 | 4/4 bit-exact | [JSON](./reports/certs/02_tlv_packet_parser.cert.json) / [HTML](./reports/certs/02_tlv_packet_parser.cert.html) |
| `03_flight_pid_controller` | [flight_pid.c](./showcase/03_flight_pid_controller/flight_pid.c) | No | 0 unproved | 2/2 | 5/5 fns `ok` | `2/5` | `113c2d40` | 1.208 | 1.086 | 1.163 | 4/4 bit-exact | [JSON](./reports/certs/03_flight_pid_controller.cert.json) / [HTML](./reports/certs/03_flight_pid_controller.cert.html) |
| `04_ring_buffer_pool` | [ring_buffer.c](./showcase/04_ring_buffer_pool/ring_buffer.c) | Yes | 0 unproved | 62/62 | 6/6 fns `ok` | `3/6` | `c34c2ae0` | 0.729 | 0.567 | 0.654 | 4/4 bit-exact | [JSON](./reports/certs/04_ring_buffer_pool.cert.json) / [HTML](./reports/certs/04_ring_buffer_pool.cert.html) |
| `05_c99_mem_primitives` | [mem_primitives.c](./showcase/05_c99_mem_primitives/mem_primitives.c) | Yes | 0 unproved | 83/83 | 7/7 fns `ok` | `5/7` | `a99b1880` | 1.994 | 0.978 | 0.682 | 4/4 bit-exact | [JSON](./reports/certs/05_c99_mem_primitives.cert.json) / [HTML](./reports/certs/05_c99_mem_primitives.cert.html) |

- **`CertifiedEvaChecker` TCB Reduction**: `20/30` (66.7%) validated showcase functions are independently certified by Rocq-extracted `api_check_cfg_fixpoint_ext` / `api_check_cfg_module`.

## 4. Real-World Open-Source C Modules (3/3 Certified, 29/29 Functions, 100% 4-Way Oracle Parity)

Verbatim upstream open-source C modules pinned by commit/release and SHA-256 in [SOURCES.json](./showcase/realworld/SOURCES.json):

| Module | Upstream Source | Harness | RTE/Eva Alarms | ACSL Valid | Bridge (`VOk`) | `CertifiedEvaChecker` | Digest | `ccomp -O2` (ms) | `gcc -O2` (ms) | `clang -O2` (ms) | 4-Way Oracle Parity | Certificate |
|---|---|---|---:|---:|---|---|---|---|---:|---:|---:|---|
| `06_tweetnacl_core` | TweetNaCl `20140427` ([tweetnacl_salsa20_core.c](./showcase/realworld/06_tweetnacl_core/tweetnacl_salsa20_core.c)) | [tweetnacl_harness.c](./showcase/realworld/06_tweetnacl_core/tweetnacl_harness.c) | 0 unproved | 2/2 | 17/17 fns `ok` | `1/17` | `cb48b9fc` | 0.551 | 0.530 | 0.668 | 4/4 bit-exact | [JSON](./reports/certs/06_tweetnacl_core.cert.json) / [HTML](./reports/certs/06_tweetnacl_core.cert.html) |
| `07_musl_string` | musl libc `1.2.5` ([memcmp.c](./showcase/realworld/07_musl_string/memcmp.c), [strcmp.c](./showcase/realworld/07_musl_string/strcmp.c), [strncmp.c](./showcase/realworld/07_musl_string/strncmp.c)) | [musl_string_harness.c](./showcase/realworld/07_musl_string/musl_string_harness.c) | 0 unproved | 2/2 | 5/5 fns `ok` | `1/5` | `9cbb87f0` | 0.632 | 0.557 | 0.592 | 4/4 bit-exact | [JSON](./reports/certs/07_musl_string.cert.json) / [HTML](./reports/certs/07_musl_string.cert.html) |
| `08_oscs_powerwindow` | OSCS `774c7f6f9cb6` ([powerwindow_debounce.c](./showcase/realworld/08_oscs_powerwindow/powerwindow_debounce.c), [wcclib.c](./showcase/realworld/08_oscs_powerwindow/wcclib.c)) | [powerwindow_harness.c](./showcase/realworld/08_oscs_powerwindow/powerwindow_harness.c) | 0 unproved | 2/2 | 7/7 fns `ok` | `3/7` | `11fa930a` | 0.546 | 0.600 | 0.562 | 4/4 bit-exact | [JSON](./reports/certs/08_oscs_powerwindow.cert.json) / [HTML](./reports/certs/08_oscs_powerwindow.cert.html) |

## 5. Multi-TU / Multi-File Certified C99 Projects (2/2 Certified, 6 TUs, 25/25 Functions)

Each project compiles separate `.c` translation units with stock CompCert 3.18 (`ccomp -dclight -c`), validates cross-TU `struct` layouts, symbol uniqueness, and `extern` signatures via Rocq-extracted `api_validate_multi_tu`, verifies whole-program UB-freedom via 38-core `frama-c-verified`, and links the validated object files:

| Project | Translation Units & Header | RTE/Eva Alarms | Multi-TU Link (`VOk`) | `CertifiedEvaChecker` | Digest | 4-Way Oracle Parity | Certificate |
|---|---|---:|---|---|---|---|---|
| `09_multitu_freertos_queue` | [freertos_queue.h](./showcase/09_multitu_freertos_queue/freertos_queue.h), [list.c](./showcase/09_multitu_freertos_queue/list.c), [queue.c](./showcase/09_multitu_freertos_queue/queue.c), [main.c](./showcase/09_multitu_freertos_queue/main.c) (3 TUs) | 0 unproved | 15/15 fns `ok` | `3/15` | `c78155f4` | 4/4 bit-exact | [JSON](./reports/certs/09_multitu_freertos_queue.cert.json) / [HTML](./reports/certs/09_multitu_freertos_queue.cert.html) |
| `10_multitu_crypto_pipeline` | [crypto_pipeline.h](./showcase/10_multitu_crypto_pipeline/crypto_pipeline.h), [chacha20_core.c](./showcase/10_multitu_crypto_pipeline/chacha20_core.c), [tlv_framing.c](./showcase/10_multitu_crypto_pipeline/tlv_framing.c), [main.c](./showcase/10_multitu_crypto_pipeline/main.c) (3 TUs) | 0 unproved | 10/10 fns `ok` | `4/10` | `f4abb5b4` | 4/4 bit-exact | [JSON](./reports/certs/10_multitu_crypto_pipeline.cert.json) / [HTML](./reports/certs/10_multitu_crypto_pipeline.cert.html) |

## 6. Three-Architecture Embedded Certification Matrix (12/12 Certified, 100% Cross-Arch Bit-Exact Parity)

Four modules (including single-TU cryptographic, IEEE-754 floating-point, verbatim real-world TweetNaCl, and Multi-TU `10_multitu_crypto_pipeline`) certified end-to-end across **`x86_64-linux`**, **`aarch64-linux`**, and **`riscv64-linux`** using stock CompCert 3.18 compilers (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) and verified offline under `qemu-aarch64` / `qemu-riscv64` against native 4-way and cross-GCC (`aarch64-linux-gnu-gcc`, `riscv64-linux-gnu-gcc`) oracles:

| Module | `x86_64-linux` (`EM_X86_64`) | `aarch64-linux` (`EM_AARCH64`) | `riscv64-linux` (`EM_RISCV`) | Bit-Exact Digest (All 3 Arches + Cross-GCC) | Cross-Arch Certificates |
|---|---|---|---|---|---|
| `01_chacha20_crypto` | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `51.788ms`) | `riscv64` / `ccomp-riscv64` (QEMU `48.321ms`) | `2cc21f6c` | [ARM64 JSON](./reports/certs/01_chacha20_crypto.aarch64-linux.cert.json) / [HTML](./reports/certs/01_chacha20_crypto.aarch64-linux.cert.html) | [RV64 JSON](./reports/certs/01_chacha20_crypto.riscv64-linux.cert.json) / [HTML](./reports/certs/01_chacha20_crypto.riscv64-linux.cert.html) |
| `03_flight_pid_controller` | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `22.852ms`) | `riscv64` / `ccomp-riscv64` (QEMU `20.352ms`) | `113c2d40` | [ARM64 JSON](./reports/certs/03_flight_pid_controller.aarch64-linux.cert.json) / [HTML](./reports/certs/03_flight_pid_controller.aarch64-linux.cert.html) | [RV64 JSON](./reports/certs/03_flight_pid_controller.riscv64-linux.cert.json) / [HTML](./reports/certs/03_flight_pid_controller.riscv64-linux.cert.html) |
| `06_tweetnacl_core` | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `16.204ms`) | `riscv64` / `ccomp-riscv64` (QEMU `12.837ms`) | `cb48b9fc` | [ARM64 JSON](./reports/certs/06_tweetnacl_core.aarch64-linux.cert.json) / [HTML](./reports/certs/06_tweetnacl_core.aarch64-linux.cert.html) | [RV64 JSON](./reports/certs/06_tweetnacl_core.riscv64-linux.cert.json) / [HTML](./reports/certs/06_tweetnacl_core.riscv64-linux.cert.html) |
| `10_multitu_crypto_pipeline` (3 TUs) | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `15.529ms`) | `riscv64` / `ccomp-riscv64` (QEMU `12.181ms`) | `f4abb5b4` | [ARM64 JSON](./reports/certs/10_multitu_crypto_pipeline.aarch64-linux.cert.json) / [HTML](./reports/certs/10_multitu_crypto_pipeline.aarch64-linux.cert.html) | [RV64 JSON](./reports/certs/10_multitu_crypto_pipeline.riscv64-linux.cert.json) / [HTML](./reports/certs/10_multitu_crypto_pipeline.riscv64-linux.cert.html) |

## 7. Adversarial Rejection Suite (22/22 Rejected, 0 Binaries Emitted)

Every negative test aborted at the exact expected gate and emitted **no** binary:

- **UB & Spec Gate (6/6 rejected at `ub_and_spec_gate`)**:
  1. [ub_01_signed_overflow.c](./showcase/adversarial/ub_01_signed_overflow.c): signed 32-bit overflow (`INT32_MAX + 1`).
  2. [ub_02_shift_oob.c](./showcase/adversarial/ub_02_shift_oob.c): shift amount `>= 32`.
  3. [ub_03_array_oob.c](./showcase/adversarial/ub_03_array_oob.c): out-of-bounds array write.
  4. [ub_04_uninit_read.c](./showcase/adversarial/ub_04_uninit_read.c): uninitialized local read.
  5. [ub_05_typedef_float_to_int_192.c](./showcase/adversarial/ub_05_typedef_float_to_int_192.c): typedef'd `float_to_int` overflow (`#192`).
  6. [ub_06_invalid_acsl_contract.c](./showcase/adversarial/ub_06_invalid_acsl_contract.c): invalid ACSL postcondition consolidation.
- **Single-TU Rocq Bridge Gate (10/10 rejected at `bridge_gate`)**:
  7. [bridge_01_machdep_char_signedness.c](./showcase/adversarial/bridge_01_machdep_char_signedness.c) -> `MachdepMismatch`.
  8. [bridge_02_packed_bitfield.c](./showcase/adversarial/bridge_02_packed_bitfield.c) -> `BitfieldUnsupported`.
  9. [bridge_03_dropped_volatile.c](./showcase/adversarial/bridge_03_dropped_volatile.c) -> `VolatileMismatch`.
  10. [bridge_04_eval_order_side_effect.c](./showcase/adversarial/bridge_04_eval_order_side_effect.c) -> `EvalOrderSideEffectHazard`.
  11. [bridge_05_inline_asm.c](./showcase/adversarial/bridge_05_inline_asm.c) -> `UnsupportedAsmOrGnuExt`.
  12. [bridge_06_float_literal_mismatch.c](./showcase/adversarial/bridge_06_float_literal_mismatch.c) -> `FloatLiteralMismatch`.
  13. [bridge_07_signed_unsigned_mismatch.c](./showcase/adversarial/bridge_07_signed_unsigned_mismatch.c) -> `TypeOrSignednessMismatch`.
  14. [bridge_08_extra_compcert_global.c](./showcase/adversarial/bridge_08_extra_compcert_global.c) -> `GlobalInitMismatch`.
  15. [bridge_09_extra_compcert_func.c](./showcase/adversarial/bridge_09_extra_compcert_func.c) -> `ControlFlowMismatch`.
  16. [bridge_10_extra_compcert_struct.c](./showcase/adversarial/bridge_10_extra_compcert_struct.c) -> `MachdepMismatch`.
- **Multi-TU Rocq Linking Gate (4/4 rejected at `bridge_gate`)**:
  17. [multitu_01_extern_signedness/tu_def.c](./showcase/adversarial/multitu_01_extern_signedness/tu_def.c) + [tu_use.c](./showcase/adversarial/multitu_01_extern_signedness/tu_use.c) -> `CrossTuInterfaceMismatch` (`int32_t` vs `uint32_t` cross-TU parameter).
  18. [multitu_02_struct_layout/tu_a.c](./showcase/adversarial/multitu_02_struct_layout/tu_a.c) + [tu_b.c](./showcase/adversarial/multitu_02_struct_layout/tu_b.c) -> `CrossTuCompositeMismatch` (divergent cross-TU `struct Packet` field order/padding).
  19. [multitu_03_dup_strong_symbol/tu_a.c](./showcase/adversarial/multitu_03_dup_strong_symbol/tu_a.c) + [tu_b.c](./showcase/adversarial/multitu_03_dup_strong_symbol/tu_b.c) -> `DuplicateStrongSymbol`.
  20. [multitu_04_unresolved_extern/tu_a.c](./showcase/adversarial/multitu_04_unresolved_extern/tu_a.c) + [tu_b.c](./showcase/adversarial/multitu_04_unresolved_extern/tu_b.c) -> `UnresolvedExtern` (unwhitelisted `unverified_hw_read`).
- **Cross-Architecture Machdep Gate (2/2 rejected at `bridge_gate`)**:
  21. [cross_01_aarch64_wrong_machdep.c](./showcase/adversarial/cross_01_aarch64_wrong_machdep.c) (`--target aarch64-linux --machdep gcc_x86_64`) -> `MachdepMismatch`.
  22. [cross_02_riscv64_wrong_machdep.c](./showcase/adversarial/cross_02_riscv64_wrong_machdep.c) (`--target riscv64-linux --machdep gcc_x86_64`) -> `MachdepMismatch`.

## 8. Honest Trusted Computing Base (TCB) Accounting

See [TCB_AUDIT.md](./TCB_AUDIT.md) for a complete, explicit boundary between what is machine-checked in Rocq 9.2 and what remains in the TCB.

## 9. Reproducing Verification and Host QA Tests

```bash
# 1. Verify Rocq proofs and extraction (inside framac-certc:local, --network=none)
bash cil-clight-bridge/rocq/verify.sh

# 2. Run flagship showcase, 3 real-world modules, 2 Multi-TU projects, 3-arch matrix, and 22 adversarial cases (--network=none)
bash cil-clight-bridge/showcase/run_showcase.sh

# 3. Host QA checks
python -m pytest cil-clight-bridge/tests
python -m ruff check cil-clight-bridge
python -m ruff format --check cil-clight-bridge
python -m mypy cil-clight-bridge
```
