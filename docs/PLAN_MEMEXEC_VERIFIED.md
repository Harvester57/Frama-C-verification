# Architecture & Verification Plan: Formally Verified `MemExec_core` (`memexec-verified/`)

> **Status: COMPLETED (Shipped in [`../memexec-verified/`](../memexec-verified/README.md))**
>
> Isolated on branch `feat/memexec-verified` in worktree `../Frama-C-Verification-memexec` with strict zero overlap against `main` and all sibling `*-verified/` directories.

---

## 0. Goal

`MemExec_core` is a Rocq `9.2.0` formal model and verified implementation of Frama-C `34.0~beta`'s Eva interprocedural call-caching (`mem_exec.ml`), input/output footprint restriction (`inout_access.ml`), call-dispatch (`function_calls.ml`), and recursion-unrolling (`recursion.ml`) engine, together with cross-domain `Domain_product` contracts (`relate` / `filter` / `reuse` and recursive scope lifecycle). It is built on the unified Track B stack ([`../AGENTS.md`](../AGENTS.md)), composed over five sibling verified theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`), bridged directly to upstream CompCert `3.18` (`Clight` / `ClightBigstep`), extracted to OCaml `5.5.2`, and differentially tested against live Frama-C `34.0~beta` (`-eva`, `-eva-no-memexec`, `-eva-unroll-recursive-calls`, and multi-domain configurations) and a four-way `gcc`/`clang` C99 oracle.

---

## 1. Architecture (`memexec-verified/`)

### 1.1 Frozen Design Decisions

1. **Stack and staging.** [`../memexec-verified/docker/Dockerfile.rocq`](../memexec-verified/docker/Dockerfile.rocq) shares identical `RUN` layers before `LABEL` with sibling Track B domains (`memexec-rocq:local`). [`../memexec-verified/rocq/zarith_shim.ml`](../memexec-verified/rocq/zarith_shim.ml) is a byte-identical copy of [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml).
2. **Minimal dependency set.** [`../memexec-verified/rocq/dune`](../memexec-verified/rocq/dune) composes only `(Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified)`, without `EngineVerified` or `RichEngineVerified`.
3. **Abstract domain MemExec contract (`MemExecContract.v`).** Formalizes `memexec_domain` records `(D, gamma, relate, filter, reuse, top)` and proves:
   - Frame separation of concrete call semantics (`sure_write_implies_frame_separated`),
   - Transitive `relate` closure soundness and `BSLTop` fallback lattice (`bsl_is_included_sound`, `bsl_join_included_iff`),
   - Preservation of the MemExec contract under `Domain_product` (`prod_filter_sound`, `prod_reuse_sound`, `product_relate_filter_closed_sound`, `product_memexec_contract_preserved`), and a formal proof that single-step componentwise `relate` is unsound (`product_one_step_relate_insufficient`).
4. **Verified cache, footprint exclusion, and replay (`MemExecCache.v`).** Formalizes `diff_base_full_zone` (`diff_base_full_zone_sorted`, `diff_base_full_zone_subset`, `diff_base_full_zone_keeps_variable`, `diff_base_full_zone_removes_only_full_known`), bounded transitive `expand_inputs` fixpoint with sound `BSLTop` fallback (`expand_inputs_wf`, `expand_inputs_sound_closed`, `expand_inputs_exceeded_returns_top`), partition key preservation (`reuse_preserves_partition_keys`), and end-to-end cache storage and replay soundness (`memexec_cache_replay_sound`, `store_computed_call_preserves_cache_sound`, `memexec_cache_replay_sound_sure_outputs`).
5. **Verified `Inout_access` and recursion unrolling (`InoutRecursion.v`).** Formalizes `Access.{read,write}` over `ModelVerified.MemoryZone` (`acc_wf_bottom`, `acc_wf_join`, `acc_is_bottom_sound`, `acc_is_included_refl`, `acc_is_included_sound`, `acc_join_lub_l`, `acc_join_lub_r`, `acc_mk_filter_wf`, `acc_mk_filter_sound`, `acc_keep_globals_only_sound`, `stmt_access_overapprox_sound`), call dispatch / specification fallback (`use_spec_consistent_with_target`, `recursion_depth_forces_spec`, `merge_status_partial_absorbs`), and recursive frame substitution `rec_make` / `rec_revert` (`rec_revert_involutive`, `rec_subst_revert_id`, `recursion_frame_push_pop_pointer_alias_sound`, `bounded_rec_unroll_sound`, `recursion_modified_zone_revert_sound`).
6. **Direct CompCert `3.18` bridge (`MemExecCompCertBridge.v`).** Imports upstream `compcert.lib.{Coqlib,Maps,Integers}`, `compcert.common.{AST,Values,Memdata,Memory,Globalenvs,Events}`, and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly with zero manual CompCert mirrors, proving block-level `mem_agree_on`, `Mem.store` frame separation, `eval_expr`/`eval_lvalue` agreement under identical `valid_pointer` support, `ClightBigstep.eval_funcall` `Sassign` frame separation (`eval_funcall_sassign_frame_separated`, `clight_memexec_eval_funcall_sound`), and end-to-end cached execution (`clight_worked_cached_call_sound`, `clight_worked_program_terminates_sound`).

### 1.2 Modular Proof Stack

1. [`../memexec-verified/rocq/MemExecContract.v`](../memexec-verified/rocq/MemExecContract.v) (`513` LoC): Domain contract, frame separation, and `Domain_product` preservation.
2. [`../memexec-verified/rocq/MemExecCache.v`](../memexec-verified/rocq/MemExecCache.v) (`821` LoC): `diff_base_full_zone`, bounded `expand_inputs`, cache store, and replay soundness.
3. [`../memexec-verified/rocq/InoutRecursion.v`](../memexec-verified/rocq/InoutRecursion.v) (`658` LoC): `Inout_access` lattice/soundness, call dispatch, and bounded recursive frame substitution.
4. [`../memexec-verified/rocq/MemExecApi.v`](../memexec-verified/rocq/MemExecApi.v) (`744` LoC): Concrete `ValueMap`/`RelState`/`ProdState`/`TaintState` instantiations, `34` exported `api_*` operations + `memexec_exported_ops`, and fixed vs upstream cross-domain recursion/memexec handlers.
5. [`../memexec-verified/rocq/MemExecCompCertBridge.v`](../memexec-verified/rocq/MemExecCompCertBridge.v) (`650` LoC): Upstream CompCert `3.18` `ClightBigstep` frame separation and cached call replay theorems.
6. [`../memexec-verified/rocq/NegativeWitnesses.v`](../memexec-verified/rocq/NegativeWitnesses.v) (`213` LoC): `6` catalogued negative witnesses (`3` confirmed live Frama-C defects `#32`, `#33`, `#34`; `3` formal contract design traps).
7. [`../memexec-verified/rocq/Extract.v`](../memexec-verified/rocq/Extract.v) (`300` LoC): `Print Assumptions` for all `76` theorems and OCaml extraction directives.

---

## 2. Deliverables

- Rocq proof stack and verification harness in [`../memexec-verified/rocq/`](../memexec-verified/rocq/verify.sh) (`7` `.v` files, `extracted/memexec_core_rocq.{ml,mli}`, `zarith_shim.ml`, `verify.sh`, `rocq_report.json`).
- Offline Track B container definition in [`../memexec-verified/docker/Dockerfile.rocq`](../memexec-verified/docker/Dockerfile.rocq).
- C99 interprocedural/recursion oracle and live differential suite in [`../memexec-verified/diff/`](../memexec-verified/diff/run_diff.sh) (`c99_memexec_oracle.c`, `diff_probe.ml`, `run_diff.sh`, `diff_report.json`).
- Documentation and automated checks in [`../memexec-verified/README.md`](../memexec-verified/README.md), [`../memexec-verified/TCB_AUDIT.md`](../memexec-verified/TCB_AUDIT.md), [`../memexec-verified/tests/test_memexec_verified.py`](../memexec-verified/tests/test_memexec_verified.py), and this plan.

---

## 3. Final Shipped Results

- **Rocq proof stack ([`../memexec-verified/rocq/rocq_report.json`](../memexec-verified/rocq/rocq_report.json)):** `3,899` lines across `7` `.v` files; `121` proved statements (`76` Theorems + `45` Lemmas), `0` `Admitted`, `0` custom axioms, `6/6` `verify.sh` gates passed (`27.894s` clean build).
- **Axiom audit:** `62` theorems `Closed under the global context` (100% of `MemExecContract`, `MemExecCache`, `InoutRecursion`, `MemExecApi`, and `NegativeWitnesses`), `10` `Stdlib.Reals`-only (`MemExecCompCertBridge`), `4` `Stdlib.Reals` + CompCert `Events` parameters (`MemExecCompCertBridge`), `0` unexpected axioms.
- **Extraction:** `34` `api_*` operations (plus `memexec_exported_ops`, `35` values in `MEMEXEC_CORE`) extracted to `memexec_core_rocq.ml` (`1,309` LoC) and `memexec_core_rocq.mli` (`474` LoC) with `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs, and `0` float primitives.
- **Negative witnesses (`6` entries, `13` closed theorems):** `bug_octagons_recursive_finalize_modified` (Issue `#32`), `bug_taint_recursive_unscope_drops_caller_taint` (Issue `#33`), `bug_taint_memexec_acsl_taint_dropped` (Issue `#34`), `design_omitting_relate_closure`, `design_omitting_output_invalidation_reuse`, `design_dropping_caller_frame_ptr_writes`.
- **Differential campaign ([`../memexec-verified/diff/diff_report.json`](../memexec-verified/diff/diff_report.json)):** `42` C99 oracle programs (`304` 4-way byte-identical output lines, `346` parsed records, ASan/UBSan clean), `13` live Frama-C oracle runs (`228` checks each across 12 runs and `192` checks on `oracle_equality` skipping recursive programs `19..27` due to tracked Issue `#22`; `0` misses), `100` seeded C99 snippets (`244` 4-way records, `0` dropped by ASan/UBSan, `0` misses across `snip_memexec`/`snip_nomemexec`/`snip_oct`/`snip_eq`), `2,127` direct extracted `Memexec_core_rocq` checks (`0` failures + all `3` upstream bug models reproduced), and all `3` live Frama-C `34.0~beta` defects (`live_oct_rec_finalize`, `live_taint_rec_unscope`, `live_taint_memexec_acsl`) reproduced with sound cvalue/no-memexec controls. Per [`../AGENTS.md`](../AGENTS.md) Section 1, confirmed defects are tracked as GitHub issues (`#32`, `#33`, `#34`) on `Harvester57/Frama-C-verification`, and no ad-hoc upstream bug report file is created in this repository.
