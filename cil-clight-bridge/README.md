# cil-clight-bridge and fc-certc v4

Machine-checked CIL <-> CompCert 3.18 `Clight` translation validator, verified AST/expression/statement normalizers, Tier A C99 validator soundness (`TStrLit`, pointer-offset & `union` initializers, incomplete `extern` arrays), cross-architecture ABI/`machdep` lockstep checker (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`), Multi-TU / Multi-File linking validator with verified cross-TU symbol/composite ID bijection and a 54-entry Stage 48 audited typed extern-spec catalogue proved directly against upstream CompCert 3.18 `Linking`, unified relational + flow-sensitive + doubly-linked-list + floating-point-cast post-fixpoint Eva invariant verifier (`CertifiedEvaChecker` + `CertifiedEvaFlowChecker` + `CertifiedEvaRelChecker`) wired live to Rocq-verified `Clight -> CFG` lowering (`CertifiedEvaLower`), and turnkey full-stack C99 verification-and-compilation driver (`fc-certc` v4).

`fc-certc` v4 connects the 50-core verified Frama-C 35.0~~dev stack (`frama-c-verified`, Drop-In v11 with `Hptmap_core`, all 8 built-in `verified-*` Eva domains, and `verified-heuristic`, layered into `framac-certc:local`) directly to stock CompCert 3.18 (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`; zero CompCert forks) through the Rocq 9.2 extracted `CilClightBridge_core` validator so that a target ELF binary is emitted **only** when:

1. All C99 undefined-behavior (RTE/Eva) alarms and required ACSL/WP specifications across all translation units are consolidated `Valid` by `frama-c-verified` (in full executable mode).
2. Frama-C's `machdep`, composite (`struct`/`union`) layout table, globals, initializers (including read-only string literals, pointer-offset initializers, `union` initializers, and incomplete `extern` array declarations), post-CIL AST, bijective cross-TU symbol/composite ID tables, audited typed `extern` specifications, and cross-TU `extern` interfaces match stock CompCert 3.18's `-dclight` `Clight` ASTs under the Rocq-extracted `CilClightBridge_core` validator (`api_validate_program` / `api_validate_multi_tu_checked`) and strict fail-closed `parse_clight.ml`, with zero duplicate strong definitions, zero forged ID collisions/drift, zero unlisted or mismatched `extern`s, and zero silently dropped CompCert statements, attributes, or symbols.
3. Every certified binary passes target ELF header verification (`EM_X86_64`, `EM_AARCH64`, `EM_RISCV`; `ET_EXEC`/`ET_DYN` for executables or `ET_REL` for `--compile-only` objects) and is accompanied by a machine-readable JSON Assurance Certificate and a self-contained offline HTML traceability report linking per-TU source SHA-256 to compiled binary SHA-256 (and offline QEMU execution digest for cross-compiled embedded targets).

## 1. Rocq 9.2 Verification Summary (`CilClightBridge_core`)

Verified offline on Track B (`rocq-core.9.2.1`, `coq-core.9.2.1`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) via [verify.sh](./rocq/verify.sh) and recorded in [rocq_report.json](./rocq/rocq_report.json).

| Module | LoC | Theorems | Lemmas | Max Assumption Class | Role |
|---|---:|---:|---:|---|---|
| [CilBridgeTypes.v](./rocq/CilBridgeTypes.v) | 951 | 19 | 1 | `closed` | Extractable CIL/Clight AST, Tier A `strlit_desc`, machdep/composite descriptors, 14 `bridge_error` diagnostics |
| [MachdepLockstep.v](./rocq/MachdepLockstep.v) | 1042 | 25 | 11 | `reals` | Multi-architecture (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`) ABI/machdep and bijective composite-env checker proved against upstream CompCert `Ctypes.{sizeof,alignof,field_offset}` |
| [ClightEmbedding.v](./rocq/ClightEmbedding.v) | 239 | 6 | 0 | `reals` | Direct structural embedding into upstream `compcert.cfrontend.Clight` (including Tier A pointer-offset, string-literal, and union initializers) |
| [CilClightShortCircuit.v](./rocq/CilClightShortCircuit.v) | 1445 | 2 | 35 | `reals_compcert` | Verified Clight short-circuit (`&&`/`||`), ternary-assign, and negated-temp-if normalizer proved against `ClightBigstep` |
| [CilClightPostInc.v](./rocq/CilClightPostInc.v) | 215 | 1 | 4 | `reals_compcert` | Verified post-increment/decrement (`$t = x; x = $t +- c`) normalizer proved against `ClightBigstep` |
| [CilClightNormalize.v](./rocq/CilClightNormalize.v) | 1431 | 8 | 40 | `reals_compcert` | Verified CIL & Clight AST normalizers (`reassoc`, `void return`, `__retres`, negated `break`, `stmt_has_continue`-guarded loop folding) |
| [CilClightValidator.v](./rocq/CilClightValidator.v) | 816 | 15 | 1 | `closed` | Decidable translation validator with bijective temp alpha-renaming, `CSIf` branch temp-map join, `SimplExpr` flattening, and Tier A global/strlit/union/extern-array validators |
| [ValidatorTierASoundness.v](./rocq/ValidatorTierASoundness.v) | 716 | 21 | 6 | `reals` | Soundness proofs for Tier A C99 extensions (read-only string literals, pointer-offset global initializers, union initializers with padding checks, incomplete `extern` array declarations) |
| [ValidatorSoundness.v](./rocq/ValidatorSoundness.v) | 1434 | 10 | 26 | `reals_compcert` | Direct `Clight.eval_expr` / `ClightBigstep.exec_stmt` preservation and Full-Stack UB-Freedom Handoff Theorem |
| [MultiTuIdExtern.v](./rocq/MultiTuIdExtern.v) | 950 | 11 | 19 | `closed` | Decidable cross-TU symbol/composite ID bijection (`check_id_bijection`, `check_tu_id_agreement`, `check_tu_ids_covered`) and 54-entry Stage 48 audited typed extern-spec table validator |
| [MultiTuLink.v](./rocq/MultiTuLink.v) | 1459 | 9 | 28 | `reals_compcert` | Decidable Multi-TU linking validators (`validate_multi_tu`, `validate_multi_tu_checked`) proved directly against upstream CompCert 3.18 `Linking.link_list`, `Ctypes.link_composite_defs`, and whole-program `ClightBigstep` UB-freedom |
| [CilClightExprNorm.v](./rocq/CilClightExprNorm.v) | 1360 | 12 | 64 | `reals_compcert` | Verified expression & implicit-cast normalizers (negative int/IEEE-754 float folding via pure bit arithmetic, NULL pointer retargeting, range-guarded constant casts, UAC operand cast stripping) proved against `Clight.eval_expr` / `ClightBigstep` |
| [CilClightStmtNorm.v](./rocq/CilClightStmtNorm.v) | 1281 | 14 | 68 | `reals_compcert` | Verified statement normalizers (identity/volatile-store cast stripping, dead code after exhaustive exit, liveness-guarded chained-assignment temp propagation, store-to-load constant forwarding, dead unused CIL temp elimination) proved against `ClightBigstep` |
| [CertifiedEvaArithAux.v](./rocq/CertifiedEvaArithAux.v) | 202 | 0 | 13 | `closed` | Reusable Z/Int/Int64/Ptrofs arithmetic helper lemmas shared across abstract domain soundness proofs |
| [CertifiedEvaFloat.v](./rocq/CertifiedEvaFloat.v) | 1260 | 22 | 20 | `reals` | Finite scaled-integer `AVFloat64Fin`/`AVFloat32Fin` IEEE-754 interval domain (`Floats.Float`/`Floats.Float32`) for arithmetic, comparisons, and negation |
| [CertifiedEvaDomain.v](./rocq/CertifiedEvaDomain.v) | 1495 | 2 | 3 | `reals` | Multi-width (`i8`/`u8`..`i64`/`u64`, `_Bool`), `AVFloat32Fin`/`AVFloat64Fin`, non-negative `BMod`, nullable `AVPtrOpt`, and pointer-bounds abstract domain |
| [CertifiedEvaFloatCast.v](./rocq/CertifiedEvaFloatCast.v) | 340 | 2 | 2 | `reals` | Direct CompCert `Cop.sem_cast` soundness for `float32`/`float64` <-> signed/unsigned `int32`/`int64` casts with finite in-range UB guards |
| [CertifiedEvaBinopSound.v](./rocq/CertifiedEvaBinopSound.v) | 1317 | 4 | 15 | `reals` | Direct CompCert `Cop` soundness for arithmetic, bitwise, wrap-around, non-negative signed modulo, signed-overflow UB guards, and casts |
| [CertifiedEvaShiftSound.v](./rocq/CertifiedEvaShiftSound.v) | 888 | 3 | 20 | `reals` | Direct CompCert `Cop.sem_shift` & `Cop.sem_binarith` soundness for mixed-width/signedness shifts, integer promotions, pointer equality, and float comparisons/arithmetic |
| [CertifiedEvaExprSound.v](./rocq/CertifiedEvaExprSound.v) | 872 | 1 | 31 | `reals` | Soundness of abstract expression evaluation over `Clight.eval_expr` |
| [CertifiedEvaMemSound.v](./rocq/CertifiedEvaMemSound.v) | 1279 | 3 | 19 | `reals` | Direct CompCert `Memory.Mem.load` / `Memory.Mem.store` validity and slot-preservation soundness for integer, pointer (`Mptr`), `float32` (`Mfloat32`), and `float64` (`Mfloat64`) accesses |
| [CertifiedEvaAllocSound.v](./rocq/CertifiedEvaAllocSound.v) | 559 | 0 | 29 | `reals` | Concrete CompCert `Memory.Mem.alloc` semantics helpers, `base_id` freshness predicates, `mem_ptrs_valid` (`Mem.inject_neutral`), and constructive axiom-free `mb_alloc_update` preservation lemmas |
| [CertifiedEvaChecker.v](./rocq/CertifiedEvaChecker.v) | 1371 | 8 | 7 | `reals_compcert` | Decidable post-fixpoint CFG (including `CIAlloc` via `CStep_alloc` and `CISwitch`) and acyclic call-DAG module verifier proved inductive and alarm-free against `ClightBigstep` (intraprocedural boundary: no `CStep_call`) |
| [CertifiedEvaFlowChecker.v](./rocq/CertifiedEvaFlowChecker.v) | 1404 | 3 | 17 | `reals_compcert` | Flow-sensitive scalarized memory-slot alias refinement & strong-update CFG/DAG verifier (`check_cfg_fixpoint_flow`, `check_cfg_module_flow`) proved sound across `CStep_alloc` against `ClightBigstep` |
| [CertifiedEvaRelState.v](./rocq/CertifiedEvaRelState.v) | 1495 | 2 | 25 | `reals` | Relational pointer-remaining (`PRRemGe`), difference (`PRDiffLe`), linear sub/add (`PRSubDef`/`PRAddDef`), decrement (`PRDecOf`), C-string NUL-termination (`cstr_byte_alias` with `cba_nz`), and byte-copy prefix state proved against `Memory` |
| [CertifiedEvaRelTransfer.v](./rocq/CertifiedEvaRelTransfer.v) | 1499 | 3 | 11 | `reals` | Sound relational `CISet`, `CIBranchCmp`, `CIBranchBool`, `CILoad`, `CIStore`, `CIAlloc`, `unwrap_byte_temp`, and entailment (`rel_bundle_le`) transfer functions |
| [CertifiedEvaRelTransferSound.v](./rocq/CertifiedEvaRelTransferSound.v) | 1497 | 4 | 14 | `reals` | Direct CompCert `Clight.eval_expr` / `Memory.Mem.{load,store,alloc}` soundness proofs for all relational transfer functions (including `unwrap_byte_temp_eval`) |
| [CertifiedEvaListPool.v](./rocq/CertifiedEvaListPool.v) | 1233 | 0 | 38 | `reals` | Disjoint circular doubly-linked-list pool invariant (`dlist_world`, `dlist_state`) for FreeRTOS-style `List`/`ListItem`/embedded-queue regions |
| [CertifiedEvaListTransfer.v](./rocq/CertifiedEvaListTransfer.v) | 929 | 0 | 0 | `closed` | Decidable phase-automaton transfer functions (`DPInit`, `DPInsert`, `DPRemove`) for circular doubly-linked-list initialization, insertion, traversal, and removal |
| [CertifiedEvaListSound.v](./rocq/CertifiedEvaListSound.v) | 1081 | 4 | 20 | `reals` | CompCert `Memory.Mem.valid_access` / `Mem.alloc` / `dlist_state_le` soundness for pointer-chasing list accesses and allocations |
| [CertifiedEvaListLoadSound.v](./rocq/CertifiedEvaListLoadSound.v) | 649 | 2 | 2 | `reals` | Soundness of `dlist_transfer_load` and branch-comparison refinement on list links, sentinels, and item counts |
| [CertifiedEvaListStoreSound.v](./rocq/CertifiedEvaListStoreSound.v) | 1023 | 1 | 17 | `reals` | Frame-disjointness and circular-link mutation helper lemmas for doubly-linked-list stores |
| [CertifiedEvaListStoreMain.v](./rocq/CertifiedEvaListStoreMain.v) | 1200 | 1 | 8 | `reals` | Main soundness theorem (`dlist_transfer_store_sound`) proving preservation of circular doubly-linked-list invariants across init, sorted/end insertion, and removal stores |
| [CertifiedEvaRelChecker.v](./rocq/CertifiedEvaRelChecker.v) | 1393 | 0 | 4 | `closed` | Unified relational + flow-slot + doubly-linked-list post-fixpoint CFG and module-DAG verifier (`check_cfg_fixpoint_rel`, `check_cfg_module_rel`) with `CIAlloc` `base_id` freshness guards |
| [CertifiedEvaRelCheckerSound.v](./rocq/CertifiedEvaRelCheckerSound.v) | 1444 | 3 | 24 | `reals_compcert` | Main inductive soundness (`check_cfg_fixpoint_rel_inductive`), unified memory/UB safety (`check_cfg_fixpoint_rel_sound`), and module-DAG soundness (`check_cfg_module_rel_sound`) theorems across `CStep_alloc` against `ClightBigstep` |
| [CertifiedEvaAllocWitness.v](./rocq/CertifiedEvaAllocWitness.v) | 250 | 2 | 1 | `reals_compcert` | Non-vacuous positive witness (`positive_witness_cialloc_checker_accepts`, `positive_witness_cialloc_body_reachable_and_safe`) stepping a concrete CFG past `CIAlloc` via `CStep_alloc` and instantiating `check_cfg_fixpoint_rel_sound` |
| [CertifiedEvaLower.v](./rocq/CertifiedEvaLower.v) | 1250 | 25 | 23 | `closed` | Pure extractable Clight -> CFG lowering (`lower_clight_function`, `collect_addr_taken_stmt`, `collect_mem_vars`, `var_cfg_id`, `tmp_cfg_id`, `fresh_tmp_base`), fail-closed guards, and structural monotonicity/freshness theorems |
| [CertifiedEvaLowerExprSound.v](./rocq/CertifiedEvaLowerExprSound.v) | 1412 | 6 | 43 | `reals_compcert` | Direct CompCert 3.18 `Clight.eval_expr`, `eval_lvalue`, `Cop`, `Ctypes`, and `emit_branch` lowering soundness proofs |
| [CertifiedEvaLowerWitnesses.v](./rocq/CertifiedEvaLowerWitnesses.v) | 664 | 15 | 0 | `closed` | Closed operational negative refutations (dropped branch, missed address-taken var, colliding hoisted temp) and executable positive/fail-closed lowering witnesses |
| [CertifiedEvaLowerStmtSound.v](./rocq/CertifiedEvaLowerStmtSound.v) | 1378 | 5 | 53 | `reals_compcert` | Direct `ClightBigstep.exec_stmt` -> `cfg_reachable` simulation (`lower_stmt_exec_sound`, `lower_stmt_exec_sound_defined`) and end-to-end safety handoff (`lower_and_check_clight_safety`, `lower_and_check_clight_safety_defined`) composed with `CertifiedEvaRelCheckerSound` |
| [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | 1207 | 56 | 0 | `closed` | 28 adversarial divergence & forged-invariant refutations (`refute_naive_*` + `validator_rejects_*`), covering single-TU, cross-arch machdep drift, Multi-TU linker/ID/extern defects, Tier A string-literal/pointer-offset/union/incomplete-array/variadic-extern tampering, float-to-int OOB/NaN casts, relational pointer OOB, non-NUL C-strings, and corrupted linked-list pools |
| [CilClightBridgeApi.v](./rocq/CilClightBridgeApi.v) | 330 | 15 | 0 | `closed` | 46 extracted `api_*` entrypoints (including Tier A validators, Stage 48 libc catalogue, `api_check_cfg_fixpoint_rel`, `api_check_cfg_module_rel`, `api_lower_clight_function`, `api_collect_addr_taken_stmt`) and faithfulness theorems |
| [Extract.v](./rocq/Extract.v) | 598 | 0 | 0 | N/A | Exhaustive `Print Assumptions` audit (345/345 theorems) and OCaml 5.5 extraction |
| **Total** | **44858** | **345** | **762** | **0 custom axioms** | **1107 proved statements; 0 `Admitted`; 6/6 gates passed** |

- **Print Assumptions Audit (345/345 theorems)**: `211` Closed under the global context, `82` `Stdlib.Reals`-only, `52` `Stdlib.Reals` + CompCert's 2 upstream `Events` parameters (`Events.external_functions_sem`, `Events.inline_assembly_sem`); `0` unexpected axioms.
- **Extraction Hygiene**: [cil_clight_bridge_core_rocq.ml](./rocq/extracted/cil_clight_bridge_core_rocq.ml) (`69204` LoC) and [cil_clight_bridge_core_rocq.mli](./rocq/extracted/cil_clight_bridge_core_rocq.mli) (`2607` LoC) contain `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, `0` `Rdefinitions`, `0` `Classical`; [zarith_shim.ml](./rocq/zarith_shim.ml) (`121` LoC) is byte-identical to [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).

## 2. Live `fc-certc` v4 Pipeline Architecture (Hardened Fail-Closed Glue: 7,808 LoC)

All driver components live under [fc_certc/](./fc_certc/):

- [export_cil_sexp.ml](./fc_certc/export_cil_sexp.ml) (`1,551` LoC): Fail-closed Frama-C 35.0 plugin exporting post-CIL AST, `Machine` machdep parameters, transitively reachable `GCompTag` layout tables, Tier A read-only string literals / pointer-offset & `union` initializers / incomplete `extern` array declarations, Multi-TU `exports`/`imports`, consolidated `Property_status.Feedback` verdicts, and converged `Eva.Results` post-fixpoint intervals, float bounds, and pointer/nullable-pointer bounds to JSON (rejects `__int128`, `long double`, variadics, `TBuiltin_va_list`, ABI-altering attributes such as `weak`/`packed`, and top-level `asm` with `export_cil:` -> `ExportCilError`; strict `is_cil_temp` avoids misclassifying user locals such as `tmp_user`).
- [parse_clight.ml](./fc_certc/parse_clight.ml) (`2,077` LoC): Strict fail-closed pure OCaml lexer and parser for stock CompCert 3.18 `-dclight` (`.light.c`) output across `x86_64`, `aarch64`, and `riscv64` targets (supports Tier A read-only narrow string literals, pointer-offset & `union` initializers, benign non-ABI attributes, and 12 non-variadic CompCert built-in intrinsics; rejects unclosed comments/strings, unbalanced delimiters, wide/unsupported string literal expressions, undeclared `$k` temporaries, out-of-range integer literals, unknown/ABI-altering attributes, unknown volatile builtins/dropped expression statements, excess global initializers, and unnamed/malformed declarations with `parse_clight:` -> `ParseClightError`; guards constant-cast retagging with `int_in_range_of_cl_type`; zero CompCert modifications).
- [cil_clight_validator.ml](./fc_certc/cil_clight_validator.ml) (`3,030` LoC): Native OCaml executable linking `zarith_shim.ml`, the Rocq-extracted `Cil_clight_bridge_core_rocq` (`46` `api_*` ops), and `parse_clight.ml` with fail-closed CIL JSON ingestion (`validate_glue:` -> `ValidateGlueError`), `z_in_btype_range` constant-cast guards, collision-free `alloc_cl_fresh_temp`, anonymous composite & shadowed-local structural alignment (validated in Rocq), **Phase 1 Rocq-verified `Clight -> CFG` body lowering and address-taken collection wired live** (`api_lower_clight_function` and `api_collect_addr_taken_stmt`, setting `rocq_lowered: true` across `84/84` validated showcase/real-world/Multi-TU functions; only the `CIAlloc` stack-local prologue prepender and entry-state `init_st` builder remain in OCaml per [TCB_AUDIT.md](./TCB_AUDIT.md)), and candidate fixpoint witness synthesis independently verified fail-closed by Rocq `CertifiedEvaRelChecker` (`api_check_cfg_fixpoint_rel`, `api_check_cfg_module_rel`).
- [fc_certc.py](./fc_certc/fc_certc.py) (`1,150` LoC) and [fc-certc](./fc_certc/fc-certc): End-to-end Multi-TU & cross-architecture CLI orchestrator supporting `--compile-only` (`ET_REL`), `--eva-domains`, `--use-heuristics`, `--main`, default `-enums int`, classifying `ExportCilError`, `ParseClightError`, `ValidateGlueError`, and Rocq `bridge_error` diagnostics with `0` emitted binaries on failure, ELF header verification, offline QEMU user-mode execution digest runner, and offline HTML/JSON Assurance Certificate generator.
- [Dockerfile](./fc_certc/Dockerfile) and [FORK_SYNC_NOTES.md](./fc_certc/FORK_SYNC_NOTES.md): Offline `framac-certc:local` toolchain built directly from the 50-core `../frama-c-verified` fork (Drop-In v11).

Usage inside `framac-certc:local`:

```bash
fc-certc --target {x86_64-linux,aarch64-linux,riscv64-linux} [--wp] [--cert-eva] [--compile-only] \
  file1.c [file2.c ...] -o output.bin --cert output.cert.json --html output.cert.html
```

## 3. Flagship Single-TU Showcase Results (5/5 Certified, 30/30 `CertifiedEvaRelChecker`, 100% 4-Way Oracle Parity)

Executed strictly offline inside `framac-certc:local` (50-Core Verified Frama-C Stack) via [run_showcase.sh](./showcase/run_showcase.sh) and recorded in [certc_report.json](./reports/certc_report.json).

| Module | Source | WP | RTE/Eva Alarms | ACSL/WP Valid | Bridge (`VOk`) | `CertifiedEvaRelChecker` (`rocq_lowered`) | Digest | `ccomp -O2` (ms) | `gcc -O2` (ms) | `clang -O2` (ms) | 4-Way Oracle Parity | Certificate |
|---|---|---|---:|---:|---|---|---|---|---:|---:|---:|---|
| `01_chacha20_crypto` | [chacha20.c](./showcase/01_chacha20_crypto/chacha20.c) | No | 0 unproved | 2/2 | 6/6 fns `ok` | `6/6` (100% DAG-verified) | `2cc21f6c` | 3.324 | 1.688 | 0.960 | 4/4 bit-exact | [JSON](./reports/certs/01_chacha20_crypto.cert.json) / [HTML](./reports/certs/01_chacha20_crypto.cert.html) |
| `02_tlv_packet_parser` | [tlv_parser.c](./showcase/02_tlv_packet_parser/tlv_parser.c) | No | 0 unproved | 2/2 | 6/6 fns `ok` | `6/6` (100% DAG-verified) | `8c0bac32` | 1.335 | 0.788 | 0.568 | 4/4 bit-exact | [JSON](./reports/certs/02_tlv_packet_parser.cert.json) / [HTML](./reports/certs/02_tlv_packet_parser.cert.html) |
| `03_flight_pid_controller` | [flight_pid.c](./showcase/03_flight_pid_controller/flight_pid.c) | No | 0 unproved | 2/2 | 5/5 fns `ok` | `5/5` (100% DAG-verified) | `113c2d40` | 1.216 | 1.058 | 1.010 | 4/4 bit-exact | [JSON](./reports/certs/03_flight_pid_controller.cert.json) / [HTML](./reports/certs/03_flight_pid_controller.cert.html) |
| `04_ring_buffer_pool` | [ring_buffer.c](./showcase/04_ring_buffer_pool/ring_buffer.c) | Yes | 0 unproved | 62/62 | 6/6 fns `ok` | `6/6` (100% DAG-verified) | `c34c2ae0` | 0.732 | 0.548 | 0.623 | 4/4 bit-exact | [JSON](./reports/certs/04_ring_buffer_pool.cert.json) / [HTML](./reports/certs/04_ring_buffer_pool.cert.html) |
| `05_c99_mem_primitives` | [mem_primitives.c](./showcase/05_c99_mem_primitives/mem_primitives.c) | Yes | 0 unproved | 83/83 | 7/7 fns `ok` | `7/7` (100% DAG-verified) | `a99b1880` | 1.817 | 0.997 | 0.706 | 4/4 bit-exact | [JSON](./reports/certs/05_c99_mem_primitives.cert.json) / [HTML](./reports/certs/05_c99_mem_primitives.cert.html) |

- **`CertifiedEvaRelChecker` + Rocq Lowering Flagship TCB Reduction**: `30/30` (100.0%, all `rocq_lowered: true`) validated showcase functions are lowered by Rocq-extracted `api_lower_clight_function` and independently certified by `api_check_cfg_fixpoint_rel` / `api_check_cfg_module_rel`.

## 4. Real-World Open-Source C Modules (3/3 Certified, 29/29 `CertifiedEvaRelChecker`, 100% 4-Way Oracle Parity)

Verbatim upstream open-source C modules pinned by commit/release and SHA-256 in [SOURCES.json](./showcase/realworld/SOURCES.json):

| Module | Upstream Source | Harness | RTE/Eva Alarms | ACSL Valid | Bridge (`VOk`) | `CertifiedEvaRelChecker` (`rocq_lowered`) | Digest | `ccomp -O2` (ms) | `gcc -O2` (ms) | `clang -O2` (ms) | 4-Way Oracle Parity | Certificate |
|---|---|---|---:|---:|---|---|---|---|---:|---:|---:|---|
| `06_tweetnacl_core` | TweetNaCl `20140427` ([tweetnacl_salsa20_core.c](./showcase/realworld/06_tweetnacl_core/tweetnacl_salsa20_core.c)) | [tweetnacl_harness.c](./showcase/realworld/06_tweetnacl_core/tweetnacl_harness.c) | 0 unproved | 2/2 | 17/17 fns `ok` | `17/17` (100%) | `cb48b9fc` | 0.530 | 0.568 | 0.569 | 4/4 bit-exact | [JSON](./reports/certs/06_tweetnacl_core.cert.json) / [HTML](./reports/certs/06_tweetnacl_core.cert.html) |
| `07_musl_string` | musl libc `1.2.5` ([memcmp.c](./showcase/realworld/07_musl_string/memcmp.c), [strcmp.c](./showcase/realworld/07_musl_string/strcmp.c), [strncmp.c](./showcase/realworld/07_musl_string/strncmp.c)) | [musl_string_harness.c](./showcase/realworld/07_musl_string/musl_string_harness.c) | 0 unproved | 2/2 | 5/5 fns `ok` | `5/5` (100%) | `9cbb87f0` | 1.848 | 0.563 | 0.576 | 4/4 bit-exact | [JSON](./reports/certs/07_musl_string.cert.json) / [HTML](./reports/certs/07_musl_string.cert.html) |
| `08_oscs_powerwindow` | OSCS `774c7f6f9cb6` ([powerwindow_debounce.c](./showcase/realworld/08_oscs_powerwindow/powerwindow_debounce.c), [wcclib.c](./showcase/realworld/08_oscs_powerwindow/wcclib.c)) | [powerwindow_harness.c](./showcase/realworld/08_oscs_powerwindow/powerwindow_harness.c) | 0 unproved | 2/2 | 7/7 fns `ok` | `7/7` (100%) | `11fa930a` | 0.539 | 1.663 | 0.523 | 4/4 bit-exact | [JSON](./reports/certs/08_oscs_powerwindow.cert.json) / [HTML](./reports/certs/08_oscs_powerwindow.cert.html) |

- **`CertifiedEvaRelChecker` Real-World TCB Reduction**: `29/29` (100.0%, all `rocq_lowered: true`), certifying verbatim TweetNaCl (`core`, `crypto_core_salsa20_tweet`, `crypto_core_hsalsa20_tweet`, `crypto_stream_salsa20_tweet_xor`, `crypto_stream_salsa20_tweet`, `crypto_stream_xsalsa20_tweet`, `crypto_stream_xsalsa20_tweet_xor`, `main`), musl 1.2.5 (`musl_memcmp`, `musl_strcmp`, `musl_strncmp`, `main`), and OSCS PowerWindow (`wcclib_memset`, `powerwindow_debounce_initialize`, `powerwindow_debounce_main`, `main`).

## 5. Multi-TU / Multi-File Certified C99 Projects (2/2 Certified, 6 TUs, 25/25 `CertifiedEvaRelChecker`)

Each project compiles separate `.c` translation units with stock CompCert 3.18 (`ccomp -dclight -c`), validates cross-TU `struct` layouts, bijective symbol/composite ID mappings, symbol uniqueness, and audited `extern` contracts via Rocq-extracted `api_validate_multi_tu_checked`, verifies whole-program UB-freedom via `frama-c-verified`, and links the validated object files:

| Project | Translation Units & Header | RTE/Eva Alarms | Multi-TU Link (`VOk`) | `CertifiedEvaRelChecker` (`rocq_lowered`) | Digest | 4-Way Oracle Parity | Certificate |
|---|---|---:|---|---|---|---|---|
| `09_multitu_freertos_queue` | [freertos_queue.h](./showcase/09_multitu_freertos_queue/freertos_queue.h), [list.c](./showcase/09_multitu_freertos_queue/list.c), [queue.c](./showcase/09_multitu_freertos_queue/queue.c), [main.c](./showcase/09_multitu_freertos_queue/main.c) (3 TUs) | 0 unproved | 15/15 fns `ok` | `15/15` (100%) | `c78155f4` | 4/4 bit-exact | [JSON](./reports/certs/09_multitu_freertos_queue.cert.json) / [HTML](./reports/certs/09_multitu_freertos_queue.cert.html) |
| `10_multitu_crypto_pipeline` | [crypto_pipeline.h](./showcase/10_multitu_crypto_pipeline/crypto_pipeline.h), [chacha20_core.c](./showcase/10_multitu_crypto_pipeline/chacha20_core.c), [tlv_framing.c](./showcase/10_multitu_crypto_pipeline/tlv_framing.c), [main.c](./showcase/10_multitu_crypto_pipeline/main.c) (3 TUs) | 0 unproved | 10/10 fns `ok` | `10/10` (100% DAG-verified) | `f4abb5b4` | 4/4 bit-exact | [JSON](./reports/certs/10_multitu_crypto_pipeline.cert.json) / [HTML](./reports/certs/10_multitu_crypto_pipeline.cert.html) |

- **Overall `CertifiedEvaRelChecker` + Rocq Lowering Coverage**: **`84/84`** (100.0%, all `rocq_lowered: true`) across all flagship (`30/30`), real-world (`29/29`), and Multi-TU (`25/25`) functions.

## 6. Three-Architecture Embedded Certification Matrix (12/12 Certified, 100% Cross-Arch Bit-Exact Parity)

Four modules (including single-TU cryptographic, IEEE-754 floating-point, verbatim real-world TweetNaCl, and Multi-TU `10_multitu_crypto_pipeline`) certified end-to-end across **`x86_64-linux`**, **`aarch64-linux`**, and **`riscv64-linux`** using stock CompCert 3.18 compilers (`ccomp`, `ccomp-aarch64`, `ccomp-riscv64`) and verified offline under `qemu-aarch64` / `qemu-riscv64` against native 4-way and cross-GCC (`aarch64-linux-gnu-gcc`, `riscv64-linux-gnu-gcc`) oracles:

| Module | `x86_64-linux` (`EM_X86_64`) | `aarch64-linux` (`EM_AARCH64`) | `riscv64-linux` (`EM_RISCV`) | Bit-Exact Digest (All 3 Arches + Cross-GCC) | Cross-Arch Certificates |
|---|---|---|---|---|---|
| `01_chacha20_crypto` | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `49.040ms`) | `riscv64` / `ccomp-riscv64` (QEMU `47.171ms`) | `2cc21f6c` | [ARM64 JSON](./reports/certs/01_chacha20_crypto.aarch64-linux.cert.json) / [HTML](./reports/certs/01_chacha20_crypto.aarch64-linux.cert.html) \| [RV64 JSON](./reports/certs/01_chacha20_crypto.riscv64-linux.cert.json) / [HTML](./reports/certs/01_chacha20_crypto.riscv64-linux.cert.html) |
| `03_flight_pid_controller` | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `23.134ms`) | `riscv64` / `ccomp-riscv64` (QEMU `19.873ms`) | `113c2d40` | [ARM64 JSON](./reports/certs/03_flight_pid_controller.aarch64-linux.cert.json) / [HTML](./reports/certs/03_flight_pid_controller.aarch64-linux.cert.html) \| [RV64 JSON](./reports/certs/03_flight_pid_controller.riscv64-linux.cert.json) / [HTML](./reports/certs/03_flight_pid_controller.riscv64-linux.cert.html) |
| `06_tweetnacl_core` | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `16.196ms`) | `riscv64` / `ccomp-riscv64` (QEMU `11.894ms`) | `cb48b9fc` | [ARM64 JSON](./reports/certs/06_tweetnacl_core.aarch64-linux.cert.json) / [HTML](./reports/certs/06_tweetnacl_core.aarch64-linux.cert.html) \| [RV64 JSON](./reports/certs/06_tweetnacl_core.riscv64-linux.cert.json) / [HTML](./reports/certs/06_tweetnacl_core.riscv64-linux.cert.html) |
| `10_multitu_crypto_pipeline` (3 TUs) | `gcc_x86_64` / `ccomp` | `aarch64` / `ccomp-aarch64` (QEMU `15.715ms`) | `riscv64` / `ccomp-riscv64` (QEMU `12.984ms`) | `f4abb5b4` | [ARM64 JSON](./reports/certs/10_multitu_crypto_pipeline.aarch64-linux.cert.json) / [HTML](./reports/certs/10_multitu_crypto_pipeline.aarch64-linux.cert.html) \| [RV64 JSON](./reports/certs/10_multitu_crypto_pipeline.riscv64-linux.cert.json) / [HTML](./reports/certs/10_multitu_crypto_pipeline.riscv64-linux.cert.html) |

## 7. Adversarial Rejection Suite (40/40 Rejected, 0 Binaries Emitted)

Every negative test aborted at the exact expected gate and emitted **no** binary:

- **UB & Spec Gate (10/10 rejected at `ub_and_spec_gate`)**:
  1. [ub_01_signed_overflow.c](./showcase/adversarial/ub_01_signed_overflow.c): signed 32-bit overflow (`INT32_MAX + 1`).
  2. [ub_02_shift_oob.c](./showcase/adversarial/ub_02_shift_oob.c): shift amount `>= 32`.
  3. [ub_03_array_oob.c](./showcase/adversarial/ub_03_array_oob.c): out-of-bounds array write.
  4. [ub_04_uninit_read.c](./showcase/adversarial/ub_04_uninit_read.c): uninitialized local read.
  5. [ub_05_typedef_float_to_int_192.c](./showcase/adversarial/ub_05_typedef_float_to_int_192.c): typedef'd `float_to_int` overflow (`#192`).
  6. [ub_06_invalid_acsl_contract.c](./showcase/adversarial/ub_06_invalid_acsl_contract.c): invalid ACSL postcondition consolidation.
  7. [ub_07_rel_buffer_oob.c](./showcase/adversarial/ub_07_rel_buffer_oob.c): off-by-one relational buffer-length loop write (`i <= n`).
  8. [ub_08_null_ptr_deref.c](./showcase/adversarial/ub_08_null_ptr_deref.c): unchecked nullable pointer dereference on a stream path.
  9. [ub_09_non_nul_cstr.c](./showcase/adversarial/ub_09_non_nul_cstr.c): non-NUL-terminated char buffer scanned as a C-string.
  10. [ub_10_dlist_null_deref.c](./showcase/adversarial/ub_10_dlist_null_deref.c): circular doubly-linked-list dereference through NULL `pxNext` link.
- **Single-TU Rocq Bridge, Exporter & Strict Parser Gate (22/22 rejected at `bridge_gate`)**:
  11. [bridge_01_machdep_char_signedness.c](./showcase/adversarial/bridge_01_machdep_char_signedness.c) -> `MachdepMismatch`.
  12. [bridge_02_packed_bitfield.c](./showcase/adversarial/bridge_02_packed_bitfield.c) -> `BitfieldUnsupported`.
  13. [bridge_03_dropped_volatile.c](./showcase/adversarial/bridge_03_dropped_volatile.c) -> `VolatileMismatch`.
  14. [bridge_04_eval_order_side_effect.c](./showcase/adversarial/bridge_04_eval_order_side_effect.c) -> `EvalOrderSideEffectHazard`.
  15. [bridge_05_inline_asm.c](./showcase/adversarial/bridge_05_inline_asm.c) -> `UnsupportedAsmOrGnuExt`.
  16. [bridge_06_float_literal_mismatch.c](./showcase/adversarial/bridge_06_float_literal_mismatch.c) -> `FloatLiteralMismatch`.
  17. [bridge_07_signed_unsigned_mismatch.c](./showcase/adversarial/bridge_07_signed_unsigned_mismatch.c) -> `TypeOrSignednessMismatch`.
  18. [bridge_08_extra_compcert_global.c](./showcase/adversarial/bridge_08_extra_compcert_global.c) -> `GlobalInitMismatch`.
  19. [bridge_09_extra_compcert_func.c](./showcase/adversarial/bridge_09_extra_compcert_func.c) -> `ControlFlowMismatch`.
  20. [bridge_10_extra_compcert_struct.c](./showcase/adversarial/bridge_10_extra_compcert_struct.c) -> `MachdepMismatch`.
  21. [bridge_11_malformed_clight/valid.c](./showcase/adversarial/bridge_11_malformed_clight/valid.c) + [malformed.light.c](./showcase/adversarial/bridge_11_malformed_clight/malformed.light.c) -> `ParseClightError` (strict fail-closed rejection of unknown volatile builtin and dropped expression statement).
  22. [bridge_12_int128.c](./showcase/adversarial/bridge_12_int128.c) -> `ExportCilError` (`export_cil:` fail-closed rejection of `__int128` / `IInt128`).
  23. [bridge_13_long_double.c](./showcase/adversarial/bridge_13_long_double.c) -> `ExportCilError` (`export_cil:` fail-closed rejection of `long double` / `FLongDouble`).
  24. [bridge_14_strlit_clight/valid.c](./showcase/adversarial/bridge_14_strlit_clight/valid.c) + [strlit.light.c](./showcase/adversarial/bridge_14_strlit_clight/strlit.light.c) -> `ParseClightError` (`parse_clight:` fail-closed rejection of unsupported wide string literal `L"hello"` in `.light.c`).
  25. [bridge_15_undeclared_temp_clight/valid.c](./showcase/adversarial/bridge_15_undeclared_temp_clight/valid.c) + [undeclared_temp.light.c](./showcase/adversarial/bridge_15_undeclared_temp_clight/undeclared_temp.light.c) -> `ParseClightError` (`parse_clight:` fail-closed rejection of undeclared temporary `$99`).
  26. [bridge_16_unknown_cil_json_kind/malformed_cil.json](./showcase/adversarial/bridge_16_unknown_cil_json_kind/malformed_cil.json) + [valid.light.c](./showcase/adversarial/bridge_16_unknown_cil_json_kind/valid.light.c) -> `ValidateGlueError` (`validate_glue:` fail-closed rejection of unknown CIL statement kind).
  27. [bridge_17_const_cast_truncation/valid.c](./showcase/adversarial/bridge_17_const_cast_truncation/valid.c) + [const_cast_truncation.light.c](./showcase/adversarial/bridge_17_const_cast_truncation/const_cast_truncation.light.c) -> `ImplicitCastMismatch` (out-of-range `(unsigned char) 300` cast preserved via `int_in_range_of_cl_type` / `z_in_btype_range` and rejected cleanly by Rocq instead of silently retagged).
  28. [bridge_18_strlit_payload_mismatch/valid.c](./showcase/adversarial/bridge_18_strlit_payload_mismatch/valid.c) + [strlit_mismatch.light.c](./showcase/adversarial/bridge_18_strlit_payload_mismatch/strlit_mismatch.light.c) -> `GlobalInitMismatch` (tampered hoisted string literal payload `"hellx"` vs CIL `"hello"`).
  29. [bridge_19_addrof_offset_mismatch/valid.c](./showcase/adversarial/bridge_19_addrof_offset_mismatch/valid.c) + [addrof_mismatch.light.c](./showcase/adversarial/bridge_19_addrof_offset_mismatch/addrof_mismatch.light.c) -> `GlobalInitMismatch` (tampered global pointer-offset initializer byte offset `4` vs `8`).
  30. [bridge_20_union_init_mismatch/valid.c](./showcase/adversarial/bridge_20_union_init_mismatch/valid.c) + [union_mismatch.light.c](./showcase/adversarial/bridge_20_union_init_mismatch/union_mismatch.light.c) -> `GlobalInitMismatch` (tampered static `union` initializer `43` vs `42`).
  31. [bridge_21_incomplete_array_def/valid.c](./showcase/adversarial/bridge_21_incomplete_array_def/valid.c) + [incomplete_array_def.light.c](./showcase/adversarial/bridge_21_incomplete_array_def/incomplete_array_def.light.c) -> `TypeOrSignednessMismatch` (non-extern incomplete array definition `int bad_arr[0];` vs complete `int32_t bad_arr[2]`).
  32. [bridge_22_abi_attr_weak.c](./showcase/adversarial/bridge_22_abi_attr_weak.c) -> `ExportCilError` (fail-closed rejection of ABI/linkage-altering `__attribute__((weak))`).
- **Multi-TU Rocq Linking & ID-Bijection Gate (6/6 rejected at `bridge_gate`)**:
  33. [multitu_01_extern_signedness/tu_def.c](./showcase/adversarial/multitu_01_extern_signedness/tu_def.c) + [tu_use.c](./showcase/adversarial/multitu_01_extern_signedness/tu_use.c) -> `CrossTuInterfaceMismatch` (`int32_t` vs `uint32_t` cross-TU parameter).
  34. [multitu_02_struct_layout/tu_a.c](./showcase/adversarial/multitu_02_struct_layout/tu_a.c) + [tu_b.c](./showcase/adversarial/multitu_02_struct_layout/tu_b.c) -> `CrossTuCompositeMismatch` (divergent cross-TU `struct Packet` field order/padding).
  35. [multitu_03_dup_strong_symbol/tu_a.c](./showcase/adversarial/multitu_03_dup_strong_symbol/tu_a.c) + [tu_b.c](./showcase/adversarial/multitu_03_dup_strong_symbol/tu_b.c) -> `DuplicateStrongSymbol`.
  36. [multitu_04_unresolved_extern/tu_a.c](./showcase/adversarial/multitu_04_unresolved_extern/tu_a.c) + [tu_b.c](./showcase/adversarial/multitu_04_unresolved_extern/tu_b.c) -> `UnresolvedExtern` (unlisted `unverified_hw_read`).
  37. [multitu_05_extern_contract_mismatch/tu_helper.c](./showcase/adversarial/multitu_05_extern_contract_mismatch/tu_helper.c) + [tu_main.c](./showcase/adversarial/multitu_05_extern_contract_mismatch/tu_main.c) -> `CrossTuInterfaceMismatch` (forged unsigned `putchar` contract).
  38. [multitu_06_forged_id_bijection/tu_a.c](./showcase/adversarial/multitu_06_forged_id_bijection/tu_a.c) + [tu_b.c](./showcase/adversarial/multitu_06_forged_id_bijection/tu_b.c) + [forged_id_collision.json](./showcase/adversarial/multitu_06_forged_id_bijection/forged_id_collision.json) -> `CrossTuInterfaceMismatch` (forged symbol ID collision rejected by Rocq `check_id_bijection`).
- **Cross-Architecture Machdep Gate (2/2 rejected at `bridge_gate`)**:
  39. [cross_01_aarch64_wrong_machdep.c](./showcase/adversarial/cross_01_aarch64_wrong_machdep.c) (`--target aarch64-linux --machdep gcc_x86_64`) -> `MachdepMismatch`.
  40. [cross_02_riscv64_wrong_machdep.c](./showcase/adversarial/cross_02_riscv64_wrong_machdep.c) (`--target riscv64-linux --machdep gcc_x86_64`) -> `MachdepMismatch`.
- **Positive Glue Regression Check (`tmp_user`)**:
  - [positive_tmp_user.c](./showcase/adversarial/positive_tmp_user.c): verifies `export_cil_sexp.cmxs` classifies user locals `tmp_user` and `tmp` as normal variables (`temp: false`, `kind: "var"`) and certifies end-to-end through `fc-certc`.

## 8. End-to-End `fc-certc` Corpus Certification Rate (`ptests` and `realworld-benchmark`)

Measured offline on `x86_64-linux` inside `framac-certc:local` (50-Core Verified Frama-C Stack) via [measure_corpus_rate.py](./scripts/measure_corpus_rate.py) and recorded in [certc_corpus_rate.json](./reports/certc_corpus_rate.json). Unfiltered denominators (`626` `ptests`, `19` `realworld-benchmark` Eva-harness targets, `645` combined) are preserved unchanged alongside transparent companion metrics (`preprocess_clean_rate_pct`, `compcert_suite`, and `compcert_eligible_tus`):

| Corpus | Selection | Total | Certified | Rejected | Errors | Timeouts | Certification Rate | `CertifiedEvaRelChecker` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Upstream `ptests` (`/home/opam/frama-c/tests`) | All `.c` files recursively (unfiltered, 15s timeout) | 626 | 37 | 588 | 0 | 1 | 5.9% | 28 |
| `realworld-benchmark` ([corpus_manifest.json](../realworld-benchmark/corpus_manifest.json)) | All 19 benchmark Eva-harness targets / 147 TUs (60s timeout) | 19 | 0 | 18 | 0 | 1 | 0.0% | 0 |
| **Combined (Unfiltered)** | Both corpora above | **645** | **37** | **606** | **0** | **2** | **5.7%** | **28** |

- **Preprocess-clean `ptests` companion rate**: `37/298` (`12.4%`, excluding `328` `framac_preprocess_or_include_error` files missing Frama-C test-runner `-I`/`-D` headers); unfiltered `ptests` rose from `25/626` (`4.0%`) to `37/626` (`5.9%`, `0` errors), with `parse_clight_error` dropping from `31` to `10`.
- **Companion `realworld_benchmark.compcert_suite`** ([manifest.json](./showcase/realworld_compcert/manifest.json), deterministic ISO C99 entry harnesses with zero `__fc_builtin.h` calls paired with verbatim upstream library TUs): **`5/13`** (`38.5%` of suite, `26.3%` of the 19 `realworld-benchmark` targets, `0` errors, `0` timeouts) certified end-to-end (`musl_string`, `musl_math`, `oscs_papabench`, `mbedtls_core`, `freertos_kernel`). The remaining `8` targets fail closed honestly: `tweetnacl_crypto` (`61/61` functions pass the Rocq bridge in `--compile-only`) and `oscs_chrony` (`8/8` functions pass the Rocq bridge) are rejected at `ub_and_spec_gate` due to genuine upstream UB/ACSL issues in `tweetnacl.c:281` and `md5.c:222`, while `oscs_jsmn`/`oscs_qlz`/`oscs_khash` (`TypeOrSignednessMismatch`), `oscs_2048` (`MachdepMismatch` on `struct termios`), `oscs_x509_parser` (`ControlFlowMismatch` on `goto`), and `oscs_microstrain` (`ImplicitCastMismatch`) are rejected fail-closed at `bridge_gate`.
- **Companion `realworld_benchmark.compcert_eligible_tus`** (per-TU `fc-certc --compile-only` bridge certification across all `147` TUs from [corpus_manifest.json](../realworld-benchmark/corpus_manifest.json)): **`10/98`** (`10.2%` of live CompCert-eligible TUs; `6.8%` of all `147` TUs) and **`9/81`** (`11.1%` of CompCert-eligible upstream library TUs; `0` errors, `0` timeouts), certifying `freertos/list.c`, `freertos/port.c`, `mbedtls/platform.c`, `musl/fabs.c`, `musl/frexp.c`, `musl/ldexp.c`, `musl/sqrt_data.c`, `chrony/hash_intmd5.c`, `papabench/pp_math.c`, and `tweetnacl/tweetnacl.c`.
- **`ptests` rejection breakdown (`588` rejected, `1` timeout)**: `framac_preprocess_or_include_error` (`328`), `ub_or_acsl_unproved` (`109`), `framac_parse_or_analysis_error` (`65`), `export_cil_error` (`27`), `compcert_ccomp_unsupported` (`23`), `bridge_validator_TypeOrSignednessMismatch` (`15`), `parse_clight_error` (`10`), `bridge_validator_MachdepMismatch` (`5`), `bridge_validator_ControlFlowMismatch` (`2`), `ub_and_spec_gate_other` (`2`), `bridge_validator_GlobalInitMismatch` (`1`), `compile_or_link_error` (`1`), `timeout` (`1`).
- **`realworld-benchmark` Eva-harness rejection breakdown (`18` rejected, `1` timeout)**: `compcert_ccomp_unsupported` (`11`), `ub_or_acsl_unproved` (`4`), `bridge_validator_TypeOrSignednessMismatch` (`1`), `export_cil_error` (`1`), `framac_preprocess_or_include_error` (`1`), `timeout` (`1`: `oscs_x509_parser`).

## 9. Honest Trusted Computing Base (TCB) Accounting

See [TCB_AUDIT.md](./TCB_AUDIT.md) for a complete, explicit boundary between what is machine-checked in Rocq 9.2 (including Phase 1 Rocq-verified `Clight -> CFG` body lowering via `api_lower_clight_function` and `api_collect_addr_taken_stmt` wired live into [cil_clight_validator.ml](./fc_certc/cil_clight_validator.ml), `CStep_alloc` concrete stack-allocation semantics, and [CertifiedEvaAllocWitness.v](./rocq/CertifiedEvaAllocWitness.v)) and what remains in the TCB or scope boundary (including `CIAlloc` stack-local prologue prepending and entry-state `init_st` construction in `cil_clight_validator.ml`, textual `.light.c` parsing in `parse_clight.ml`, `ValidatorSoundness.no_hoisted_set`, and the intraprocedural `CICall` boundary in `cfg_step`).

## 10. Reproducing Verification and Host QA Tests

```bash
# 1. Verify Rocq proofs and extraction (offline in Track B image, --network=none)
bash cil-clight-bridge/rocq/verify.sh

# 2. Run flagship showcase, 3 real-world modules, 2 Multi-TU projects, 3-arch matrix, 40 adversarial cases, and tmp_user positive check (--network=none)
bash cil-clight-bridge/showcase/run_showcase.sh

# 3. Host QA checks
python -m pytest cil-clight-bridge/tests
python -m ruff check cil-clight-bridge
python -m ruff format --check cil-clight-bridge
python -m mypy cil-clight-bridge/fc_certc/fc_certc.py cil-clight-bridge/scripts/measure_corpus_rate.py cil-clight-bridge/scripts/audit_corpus_blockers.py cil-clight-bridge/showcase/run_showcase.py cil-clight-bridge/tests/test_cil_clight_bridge.py
```
