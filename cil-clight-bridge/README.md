# cil-clight-bridge and fc-certc

Machine-checked CIL <-> CompCert 3.18 `Clight` translation validator, verified AST normalizers, ABI/`machdep` lockstep checker, widened post-fixpoint Eva invariant verifier, and turnkey full-stack C99 verification-and-compilation driver (`fc-certc`).

`fc-certc` connects Unified Drop-In v4 (`frama-c-verified`, 25 Rocq-verified cores) directly to stock CompCert 3.18 (`ccomp`, zero forks) through the Rocq 9.2 extracted `CilClightBridge_core` validator so that a native binary is emitted **only** when:

1. All C99 undefined-behavior (RTE/Eva) alarms and required ACSL/WP specifications are consolidated `Valid` by `frama-c-verified`.
2. Frama-C's `machdep`, composite (`struct`/`union`) layout table, globals, initializers, and post-CIL AST match stock CompCert 3.18's `-dclight` `Clight` AST under the Rocq-extracted `CilClightBridge_core` validator (`VOk`), with zero silently dropped CompCert functions, globals, or composites.
3. Every certified binary is accompanied by a machine-readable JSON Assurance Certificate and a self-contained offline HTML traceability report linking source SHA-256 to compiled binary SHA-256.

## 1. Rocq 9.2 Verification Summary (`CilClightBridge_core`)

Verified offline on Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) via [verify.sh](./rocq/verify.sh) and recorded in [rocq_report.json](./rocq/rocq_report.json).

| Module | LoC | Theorems | Lemmas | Max Assumption Class | Role |
|---|---:|---:|---:|---|---|
| [CilBridgeTypes.v](./rocq/CilBridgeTypes.v) | 642 | 9 | 1 | `closed` | Extractable CIL/Clight AST, machdep/composite descriptors, 10 `bridge_error` diagnostics |
| [MachdepLockstep.v](./rocq/MachdepLockstep.v) | 689 | 12 | 6 | `reals` | ABI/machdep and bijective composite-env completeness checker proved against upstream CompCert `Ctypes.{sizeof,alignof,field_offset}` |
| [ClightEmbedding.v](./rocq/ClightEmbedding.v) | 181 | 2 | 0 | `reals` | Direct structural embedding into upstream `compcert.cfrontend.Clight` |
| [CilClightShortCircuit.v](./rocq/CilClightShortCircuit.v) | 1445 | 2 | 35 | `reals_compcert` | Verified Clight short-circuit (`&&`/`||`), ternary-assign, and negated-temp-if normalizer proved against `ClightBigstep` |
| [CilClightPostInc.v](./rocq/CilClightPostInc.v) | 215 | 1 | 4 | `reals_compcert` | Verified post-increment/decrement (`$t = x; x = $t +- c`) normalizer proved against `ClightBigstep` |
| [CilClightNormalize.v](./rocq/CilClightNormalize.v) | 1431 | 8 | 40 | `reals_compcert` | Verified CIL & Clight AST normalizers (`reassoc`, `void return`, `__retres`, negated `break`, `stmt_has_continue`-guarded loop folding) |
| [CilClightValidator.v](./rocq/CilClightValidator.v) | 476 | 7 | 1 | `closed` | Decidable translation validator with bijective temp alpha-renaming, `CSIf` branch temp-map join, and `SimplExpr` flattening |
| [ValidatorSoundness.v](./rocq/ValidatorSoundness.v) | 1430 | 10 | 26 | `reals_compcert` | Direct `Clight.eval_expr` / `ClightBigstep.exec_stmt` preservation and Full-Stack UB-Freedom Handoff Theorem |
| [CertifiedEvaDomain.v](./rocq/CertifiedEvaDomain.v) | 1395 | 2 | 23 | `reals` | Multi-width (`i8`/`u8`..`i64`/`u64`, `_Bool`) interval + pointer-bounds abstract domain and widening/join lattice |
| [CertifiedEvaBinopSound.v](./rocq/CertifiedEvaBinopSound.v) | 1027 | 4 | 14 | `reals` | Direct CompCert `Cop` soundness for arithmetic, bitwise, shift, wrap-around, signed-overflow UB guards, and casts |
| [CertifiedEvaExprSound.v](./rocq/CertifiedEvaExprSound.v) | 754 | 1 | 27 | `reals` | Soundness of abstract expression evaluation over `Clight.eval_expr` |
| [CertifiedEvaMemSound.v](./rocq/CertifiedEvaMemSound.v) | 954 | 3 | 14 | `reals` | Direct CompCert `Memory.Mem.load` / `Memory.Mem.store` validity and slot-preservation soundness for arrays and pointer offsets |
| [CertifiedEvaChecker.v](./rocq/CertifiedEvaChecker.v) | 805 | 7 | 3 | `reals_compcert` | Decidable post-fixpoint CFG and acyclic call-DAG module verifier proved inductive and alarm-free against `ClightBigstep` |
| [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | 381 | 18 | 0 | `closed` | 9 adversarial divergence refutations (`refute_naive_*` + `validator_rejects_*`), including unguarded `Sloop` folding |
| [CilClightBridgeApi.v](./rocq/CilClightBridgeApi.v) | 110 | 3 | 0 | `closed` | 22 extracted `api_*` entrypoints and faithfulness theorems |
| [Extract.v](./rocq/Extract.v) | 255 | 0 | 0 | N/A | Exhaustive `Print Assumptions` audit (89/89 theorems) and OCaml 5.5 extraction |
| **Total** | **12190** | **89** | **194** | **0 custom axioms** | **283 proved statements; 0 `Admitted`; 6/6 gates passed** |

- **Print Assumptions Audit (89/89 theorems)**: `52` Closed under the global context, `15` `Stdlib.Reals`-only, `22` `Stdlib.Reals` + CompCert's 2 upstream `Events` parameters (`Events.external_functions_sem`, `Events.inline_assembly_sem`); `0` unexpected axioms.
- **Extraction Hygiene**: [cil_clight_bridge_core_rocq.ml](./rocq/extracted/cil_clight_bridge_core_rocq.ml) (`6762` LoC) and [cil_clight_bridge_core_rocq.mli](./rocq/extracted/cil_clight_bridge_core_rocq.mli) (`883` LoC) contain `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, `0` `Rdefinitions`, `0` `Classical`; [zarith_shim.ml](./rocq/zarith_shim.ml) is byte-identical to [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- **OCaml Normalizer TCB Reduction**: Moving all AST normalizers into Rocq deleted **`-130` LoC** of unverified OCaml rewriting glue (`-122` LoC in [cil_clight_validator.ml](./fc_certc/cil_clight_validator.ml), `-8` LoC in [parse_clight.ml](./fc_certc/parse_clight.ml)).

## 2. Live `fc-certc` Pipeline Architecture

All driver components live under [fc_certc/](./fc_certc/):

- [export_cil_sexp.ml](./fc_certc/export_cil_sexp.ml): Audited Frama-C 35.0 plugin exporting post-CIL AST, `Machine` machdep parameters, `GCompTag` layout tables, consolidated `Property_status.Feedback` verdicts, and converged `Eva.Results` post-fixpoint intervals and pointer bounds to JSON.
- [parse_clight.ml](./fc_certc/parse_clight.ml): Pure OCaml lexer and parser for stock CompCert 3.18 `-dclight` (`.light.c`) output (zero CompCert modifications).
- [cil_clight_validator.ml](./fc_certc/cil_clight_validator.ml): Native OCaml executable linking `zarith_shim.ml`, the Rocq-extracted `Cil_clight_bridge_core_rocq`, and `parse_clight.ml` to execute `api_check_machdep`, `api_check_composite_env`, `api_validate_program`, `api_check_cfg_fixpoint_ext`, and `api_check_cfg_module` with fail-closed symbol alignment.
- [fc_certc.py](./fc_certc/fc_certc.py) and [fc-certc](./fc_certc/fc-certc): End-to-end 6-step CLI orchestrator and offline HTML/JSON Assurance Certificate generator.
- [Dockerfile](./fc_certc/Dockerfile) and [Dockerfile.rocq](./docker/Dockerfile.rocq): Offline Docker toolchain definitions (`framac-certc:local`).

Usage inside `framac-certc:local`:

```bash
fc-certc --target x86_64-linux [--wp] [--cert-eva] input.c \
  -o output.bin --cert output.cert.json --html output.cert.html
```

## 3. Flagship Showcase Results (5/5 Certified, 20/30 `CertifiedEvaChecker`, 100% 4-Way Oracle Parity)

Executed strictly offline inside `framac-certc:local` via [run_showcase.sh](./showcase/run_showcase.sh) and recorded in [certc_report.json](./reports/certc_report.json).

| Module | Source | WP | RTE/Eva Alarms | ACSL/WP Valid | Bridge (`VOk`) | `CertifiedEvaChecker` | Digest | `ccomp -O2` (ms) | `gcc -O2` (ms) | `clang -O2` (ms) | 4-Way Oracle Parity | Certificate |
|---|---|---|---:|---:|---|---|---|---|---:|---:|---:|---|
| `01_chacha20_crypto` | [chacha20.c](./showcase/01_chacha20_crypto/chacha20.c) | No | 0 unproved | 2/2 | 6/6 fns `ok` | `6/6` (100% DAG-verified) | `2cc21f6c` | 3.791 | 1.756 | 1.118 | 4/4 bit-exact | [JSON](./reports/certs/01_chacha20_crypto.cert.json) / [HTML](./reports/certs/01_chacha20_crypto.cert.html) |
| `02_tlv_packet_parser` | [tlv_parser.c](./showcase/02_tlv_packet_parser/tlv_parser.c) | No | 0 unproved | 2/2 | 6/6 fns `ok` | `4/6` | `8c0bac32` | 1.324 | 0.841 | 0.662 | 4/4 bit-exact | [JSON](./reports/certs/02_tlv_packet_parser.cert.json) / [HTML](./reports/certs/02_tlv_packet_parser.cert.html) |
| `03_flight_pid_controller` | [flight_pid.c](./showcase/03_flight_pid_controller/flight_pid.c) | No | 0 unproved | 2/2 | 5/5 fns `ok` | `2/5` | `113c2d40` | 1.324 | 1.073 | 1.237 | 4/4 bit-exact | [JSON](./reports/certs/03_flight_pid_controller.cert.json) / [HTML](./reports/certs/03_flight_pid_controller.cert.html) |
| `04_ring_buffer_pool` | [ring_buffer.c](./showcase/04_ring_buffer_pool/ring_buffer.c) | Yes | 0 unproved | 62/62 | 6/6 fns `ok` | `3/6` | `c34c2ae0` | 0.719 | 0.691 | 0.816 | 4/4 bit-exact | [JSON](./reports/certs/04_ring_buffer_pool.cert.json) / [HTML](./reports/certs/04_ring_buffer_pool.cert.html) |
| `05_c99_mem_primitives` | [mem_primitives.c](./showcase/05_c99_mem_primitives/mem_primitives.c) | Yes | 0 unproved | 83/83 | 7/7 fns `ok` | `5/7` | `a99b1880` | 1.911 | 0.853 | 0.799 | 4/4 bit-exact | [JSON](./reports/certs/05_c99_mem_primitives.cert.json) / [HTML](./reports/certs/05_c99_mem_primitives.cert.html) |

- **4-Way Oracle Parity**: Every certified CompCert 3.18 binary produced exit code `0` and bit-exact stdout parity against `gcc -O0`, `gcc -O2`, `gcc -O1 -fsanitize=address,undefined`, and `clang -O2`.
- **`CertifiedEvaChecker` TCB Reduction**: `20/30` (66.7%) validated showcase functions (up from `5/30`) are independently certified by the Rocq-extracted `api_check_cfg_fixpoint_ext` / `api_check_cfg_module` post-fixpoint verifier over `Clight`, removing Frama-C's OCaml Eva fixpoint engine and widening heuristics from the TCB for those functions.

## 4. Real-World Open-Source C Modules (3/3 Certified, 29/29 Functions, 100% 4-Way Oracle Parity)

Verbatim upstream open-source C modules pinned by commit/release and SHA-256 in [SOURCES.json](./showcase/realworld/SOURCES.json) and executed strictly offline:

| Module | Upstream Source | Harness | RTE/Eva Alarms | ACSL Valid | Bridge (`VOk`) | `CertifiedEvaChecker` | Digest | `ccomp -O2` (ms) | `gcc -O2` (ms) | `clang -O2` (ms) | 4-Way Oracle Parity | Certificate |
|---|---|---|---:|---:|---|---|---|---|---:|---:|---:|---|
| `06_tweetnacl_core` | TweetNaCl `20140427` ([tweetnacl_salsa20_core.c](./showcase/realworld/06_tweetnacl_core/tweetnacl_salsa20_core.c)) | [tweetnacl_harness.c](./showcase/realworld/06_tweetnacl_core/tweetnacl_harness.c) | 0 unproved | 2/2 | 17/17 fns `ok` | `1/17` | `cb48b9fc` | 0.648 | 0.670 | 0.547 | 4/4 bit-exact | [JSON](./reports/certs/06_tweetnacl_core.cert.json) / [HTML](./reports/certs/06_tweetnacl_core.cert.html) |
| `07_musl_string` | musl libc `1.2.5` ([memcmp.c](./showcase/realworld/07_musl_string/memcmp.c), [strcmp.c](./showcase/realworld/07_musl_string/strcmp.c), [strncmp.c](./showcase/realworld/07_musl_string/strncmp.c)) | [musl_string_harness.c](./showcase/realworld/07_musl_string/musl_string_harness.c) | 0 unproved | 2/2 | 5/5 fns `ok` | `1/5` | `9cbb87f0` | 0.763 | 0.586 | 0.678 | 4/4 bit-exact | [JSON](./reports/certs/07_musl_string.cert.json) / [HTML](./reports/certs/07_musl_string.cert.html) |
| `08_oscs_powerwindow` | OSCS `774c7f6f9cb6` ([powerwindow_debounce.c](./showcase/realworld/08_oscs_powerwindow/powerwindow_debounce.c), [wcclib.c](./showcase/realworld/08_oscs_powerwindow/wcclib.c)) | [powerwindow_harness.c](./showcase/realworld/08_oscs_powerwindow/powerwindow_harness.c) | 0 unproved | 2/2 | 7/7 fns `ok` | `3/7` | `11fa930a` | 0.571 | 0.637 | 0.532 | 4/4 bit-exact | [JSON](./reports/certs/08_oscs_powerwindow.cert.json) / [HTML](./reports/certs/08_oscs_powerwindow.cert.html) |

## 5. Adversarial Rejection Suite (16/16 Rejected, 0 Binaries Emitted)

Every negative test aborted at the exact expected gate and emitted **no** binary:

- **UB & Spec Gate (6/6 rejected at `ub_and_spec_gate`)**:
  1. [ub_01_signed_overflow.c](./showcase/adversarial/ub_01_signed_overflow.c): signed 32-bit overflow (`INT32_MAX + 1`).
  2. [ub_02_shift_oob.c](./showcase/adversarial/ub_02_shift_oob.c): shift amount `>= 32`.
  3. [ub_03_array_oob.c](./showcase/adversarial/ub_03_array_oob.c): out-of-bounds array write.
  4. [ub_04_uninit_read.c](./showcase/adversarial/ub_04_uninit_read.c): uninitialized local read.
  5. [ub_05_typedef_float_to_int_192.c](./showcase/adversarial/ub_05_typedef_float_to_int_192.c): typedef'd `float_to_int` overflow (`#192`, silently missed by vanilla Frama-C `rtegen`, caught by Unified Drop-In v4 `Rte_core`).
  6. [ub_06_invalid_acsl_contract.c](./showcase/adversarial/ub_06_invalid_acsl_contract.c): invalid ACSL postcondition consolidation.
- **Rocq Bridge Gate (10/10 rejected at `bridge_gate` with exact `bridge_error` diagnostic)**:
  7. [bridge_01_machdep_char_signedness.c](./showcase/adversarial/bridge_01_machdep_char_signedness.c) (`--target aarch64-linux --machdep gcc_x86_64`) -> `MachdepMismatch`.
  8. [bridge_02_packed_bitfield.c](./showcase/adversarial/bridge_02_packed_bitfield.c) -> `BitfieldUnsupported`.
  9. [bridge_03_dropped_volatile.c](./showcase/adversarial/bridge_03_dropped_volatile.c) -> `VolatileMismatch`.
  10. [bridge_04_eval_order_side_effect.c](./showcase/adversarial/bridge_04_eval_order_side_effect.c) -> `EvalOrderSideEffectHazard`.
  11. [bridge_05_inline_asm.c](./showcase/adversarial/bridge_05_inline_asm.c) -> `UnsupportedAsmOrGnuExt`.
  12. [bridge_06_float_literal_mismatch.c](./showcase/adversarial/bridge_06_float_literal_mismatch.c) -> `FloatLiteralMismatch`.
  13. [bridge_07_signed_unsigned_mismatch.c](./showcase/adversarial/bridge_07_signed_unsigned_mismatch.c) -> `TypeOrSignednessMismatch`.
  14. [bridge_08_extra_compcert_global.c](./showcase/adversarial/bridge_08_extra_compcert_global.c) -> `GlobalInitMismatch` (fail-closed extra CompCert global guard).
  15. [bridge_09_extra_compcert_func.c](./showcase/adversarial/bridge_09_extra_compcert_func.c) -> `ControlFlowMismatch` (fail-closed extra CompCert function guard).
  16. [bridge_10_extra_compcert_struct.c](./showcase/adversarial/bridge_10_extra_compcert_struct.c) -> `MachdepMismatch` (fail-closed extra CompCert composite-env guard).

## 6. Honest Trusted Computing Base (TCB) Accounting

See [TCB_AUDIT.md](./TCB_AUDIT.md) for a complete, explicit boundary between what is machine-checked in Rocq 9.2 and what remains in the TCB (OCaml extraction/`ocamlopt`, `export_cil_sexp.ml`, `parse_clight.ml`, symbol-table/witness glue in `cil_clight_validator.ml`, CompCert's unverified OCaml parser/assembler/linker, Frama-C's Eva engine outside `CertifiedEvaChecker`, and Why3/Alt-Ergo when `--wp` is enabled).

## 7. Reproducing Verification and Host QA Tests

```bash
# 1. Verify Rocq proofs and extraction (inside framac-certc:local, --network=none)
bash cil-clight-bridge/rocq/verify.sh

# 2. Run flagship showcase, 3 real-world C modules, and 16 adversarial cases (inside framac-certc:local, --network=none)
bash cil-clight-bridge/showcase/run_showcase.sh

# 3. Host QA checks
python -m pytest cil-clight-bridge/tests
python -m ruff check cil-clight-bridge
python -m ruff format --check cil-clight-bridge
python -m mypy cil-clight-bridge
```
