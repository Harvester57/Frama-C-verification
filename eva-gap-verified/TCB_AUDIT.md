# Trusted Computing Base Audit: `EvaGap_core` (Stage 50)

Stage 50 (`EvaGap_core`) closes the remaining unmodeled Frama-C Eva regions and residual TCB gaps against vanilla upstream Frama-C `35.0~~dev (Bromine)` (`e9c3c961da`, offline image `framac-dropin-src:local`). This audit enumerates every trusted component, proof assumption, modeling boundary, extraction guarantee, and differential test assumption.

## 1. Proof Checker, Stack, and Upstream Bridges

- **Verification Stack (Track B):** Rocq 9.2.0 (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`), Flocq 4.2.2 (`coq-flocq.4.2.2`), CompCert 3.18 (`coq-compcert.3.18`), OCaml 5.5.2, Zarith 1.14. Built into `eva-gap-rocq:local` from [Dockerfile.rocq](./docker/Dockerfile.rocq), whose pre-`LABEL` `RUN` layers are byte-identical to all other Track B stages.
- **Sibling Composition:** [rocq/dune](./rocq/dune) composes `EvaGapVerified` read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified`.
- **Direct CompCert 3.18 Bridge:** [EvaGapCompCertBridge.v](./rocq/EvaGapCompCertBridge.v) imports upstream `compcert.lib.{Integers,Floats}` and `compcert.common.{Values,Memdata,Memory}` directly with zero manual CompCert mirrors.

## 2. Axiom and Assumption Audit

[rocq/verify.sh](./rocq/verify.sh) Gate 1 enforces zero `Admitted`, zero `Axiom`/`Parameter`/`Conjecture`/`Abort`/`admit`, zero top-level `Variable`/`Hypothesis`/`Context`, pure ASCII, LF line endings, zero tabs, and zero solver `.cache` files across all 12 `.v` files (10,227 LoC).

Gate 3 audits one `Print Assumptions` directive in [Extract.v](./rocq/Extract.v) for every `Theorem` across all modules (**295 theorems, 118 lemmas, 413 proved statements**, 0 build warnings):

- **Closed under the global context (291 / 295):** Every theorem in [EvaGapPointerMem.v](./rocq/EvaGapPointerMem.v) (43), [EvaGapOffsmValue.v](./rocq/EvaGapOffsmValue.v) (24), [EvaGapMthreadExt.v](./rocq/EvaGapMthreadExt.v) (26), [EvaGapEngineDomains.v](./rocq/EvaGapEngineDomains.v) (34), [EvaGapPartitionWto.v](./rocq/EvaGapPartitionWto.v) (33), [EvaGapGlueReplacements.v](./rocq/EvaGapGlueReplacements.v) (44), [EvaGapAdapterInvariants.v](./rocq/EvaGapAdapterInvariants.v) (16), [EvaGapFloatField.v](./rocq/EvaGapFloatField.v) (33), [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (22), and 16/20 theorems in [EvaGapCompCertBridge.v](./rocq/EvaGapCompCertBridge.v).
- **Stdlib Reals / FunctionalExtensionality only (4 / 295):** Confined strictly to the 4 `Memory.Mem.{load,store,free}` bridge theorems in [EvaGapCompCertBridge.v](./rocq/EvaGapCompCertBridge.v) (`Classical_Prop.classic` / `FunctionalExtensionality.functional_extensionality_dep` inherited from upstream `compcert.common.Memory`).
- **CompCert `Events` parameters (0 / 295):** None.
- **Custom or unexpected axioms (0 / 295):** None.

## 3. Scope and Modeling Boundaries

- **Area 1 (`EvaGapPointerMem.v`, `EvaGapOffsmValue.v`):** Models `Cvalue.V`-carrying memory cells (`pmem_cell`, `pmem_state`), garbled mixes (`garbled_mix`), absolute-address conversion/removal (`convert_abs_targets`, `bits_convert_absolute`, `bits_remove_absolute`), pointer byte alignment (`fixed_base_alignof_abs`, `ptr_is_aligned`), nested/union `final_empty_struct`, canonical small-set `Int_set` (`complement_under`, `scale`, `periodic`, `fuse`), `BitwiseOperator`, and `Offsm_value` + `Cvalue x Offsm_value` mutual reduction. Concrete hash-consing tables (`Hptmap`/`Hptset`) in OCaml are abstracted as canonical finite association/sorted lists; OCaml runtime hash-consing remains outside the proof.
- **Area 2 (`EvaGapMthreadExt.v`, `EvaGapEngineDomains.v`):** Models bounded/unbounded FIFO message queues (`abs_mqueue`), interrupt masking depth (`irq_state`), mutex lock/unlock/trylock (`EBUSY` vs `0`), `pthread_join` return-pointer preservation and multi-chunk interference propagation, `mt_analysis_fixpoint` monotonicity, `transfer_specification` assigns/call-status merging, `recursion.ml` unroll decision and `check_spec` unconditional `ReqUnknown`, `signal` async merge, `inout_domain` volatile-guarded `under_outputs` and `overwrite` read-zone widening, `simple_memory` top-guarded `remove`, `domain_mode` total `pretty`, `hcexprs` replacement, `builtins_split`, `builtins_watchpoint`, and `locals_scoping`. Thread preemption interleaving is modeled via sound interference over-approximation rather than a full weak-memory hardware model.
- **Area 3 (`EvaGapPartitionWto.v`):** Models `auto_loop_unroll`, `split_return`, `per_stmt_slevel` budgeted partitioning, `path_partitioning_heuristic`, `basic_analysis` points-to/access over-approximation, Bourdoncle WTO/SCC structural soundness (cycle-head and component post-fixpoint), and `widen_visitor` threshold monotonicity. Heuristics are proved trace-preserving (never dropping concrete executions).
- **Area 4 (`EvaGapGlueReplacements.v`, `EvaGapAdapterInvariants.v`, `EvaGapFloatField.v`):**
  - Provides pure, value-delegated Rocq replacements (`api_glue_fix_<N>`) and behavioral soundness theorems for all 24 Section 3B structural OCaml glue fixes cataloged in [../dropin-integration/eva_ext_patch/TCB_AUDIT.md](../dropin-integration/eva_ext_patch/TCB_AUDIT.md). Wiring these pure Rocq cores into the live Frama-C fork (`../frama-c-verified`) is a separate downstream integration step; the existing OCaml glue files in `../dropin-integration/` are untouched in this stage.
  - Verifies the residual Track 1 adapter invariants: `verified_symbolic_locs.ml` `Alarmset.none` substitution soundness and escape-path completeness (`sl_remove_bases` on `free` and scope exit), plus `verified_equality.ml` full prefix-free C-expression key injectivity across constants, lvals, unary/binary ops, casts, `AddrOf`/`StartOf`, and field/index offsets.
  - Verifies `Numerors` NaN/infinity/`Rational.of_string` guards (including C99 hex floats and `0e<huge>`), `long double`/`fma` outward enclosure fallback bridged to Flocq/`FvalVerified`, and `field_interval.ml` arithmetic soundness (`add`, `sub`, `mul`, `div` zero-crossing, `sqrt`, backward inequalities).

## 4. Extraction and OCaml Runtime Trust

- Extraction targets OCaml 5.5.2 + Zarith 1.14 via [zarith_shim.ml](./rocq/zarith_shim.ml) (121 LoC, byte-identical to `fval-verified/rocq/zarith_shim.ml`). No floats are extracted to OCaml `float`, so no `float_shim.ml` is linked.
- Gate 4 confirms fresh extraction is byte-identical to committed [extracted/eva_gap_core_rocq.ml](./rocq/extracted/eva_gap_core_rocq.ml) (6,202 LoC) and [extracted/eva_gap_core_rocq.mli](./rocq/extracted/eva_gap_core_rocq.mli) (1,540 LoC), with **0** `Obj.magic`, **0** `assert false`, **0** `==`, **0** mutable refs, **0** `Rdefinitions`, and **0** `Classical`.
- Gate 5 compiles the extracted module with `zarith_shim.ml` and confirms exact 1-to-1 interface parity for all **148** `api_*` exports (135 verified + 13 `_upstream`).

## 5. Differential Validation Assumptions

- All 5 parts of [diff/run_diff.sh](./diff/run_diff.sh) run strictly offline (`--network=none`) inside `framac-dropin-src:local` (Frama-C `35.0~~dev (Bromine)`, GCC 14.2.0, Clang 19.1.7, OCaml 5.5.2).
- Part A validates the UB-free C99 oracle ([c99_eva_gap_oracle.c](./diff/c99_eva_gap_oracle.c), 167 lines) 4 ways (`gcc`/`clang` x `-O0`/`-O2`, `-std=c99 -Wall -Wextra -Werror`) plus `gcc` ASan/UBSan (`clang` sanitizer runtimes are absent in the container image).
- Part B reproduces all **10/10** confirmed live defects (`#430`--`#439`) with paired controls and C99 execution witnesses, cross-checked by `verify.sh` Gate 6 against [NegativeWitnesses.v](./rocq/NegativeWitnesses.v).
- Part C validates 32 seeded C99 programs across 4 families (`ptr_bit`, `split_unroll`, `scope_inout`, `float_field`) 4-way + ASan/UBSan clean against live `frama-c -eva` (0 soundness disagreements).
- Part D directly probes Frama-C's live `Int_set`, `Ival`, `Base`, `Cvalue.V`, `Eva__Alarmset`, and `Rational` OCaml modules (31/31 checks).
- Part E exercises **148/148** extracted `api_*` exports, replays all 167 Part A oracle lines (0 disagreements), runs 3,588 randomized/algebraic property checks (0 failures), and kills **13/13** upstream defect mutants.
- Full upstream audit dossier and module specifications live in [../docs/PLAN_EVA_GAP_VERIFIED.md](../docs/PLAN_EVA_GAP_VERIFIED.md).
