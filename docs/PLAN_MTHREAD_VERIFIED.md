# Plan: Formal Verification of Frama-C 34.0~beta Eva Mthread Core (`Mthread_core`)

Status: **COMPLETED**

## 1. Objective and Target Scope

Formally verify Frama-C `34.0~beta` Eva's concurrent thread-interference and Mthread abstract domain core in [`../mthread-verified/`](../mthread-verified/), targeting the upstream OCaml implementation inside `framac-analysis:latest` (`/home/opam/.opam/5.5/lib/frama-c-eva/core/`):

- `engine/concurrency/interferences.ml` (383 LoC) and `engine/concurrency/thread.ml` (262 LoC): concurrent write-interference maps, shared-zone tracking, lockset-filtered applicability, interference injection on reads/writes/unlocks, and thread identity/multiplicity.
- `domains/mthread/mt_domain.ml` (424 LoC), `domains/mthread/mt_register.ml` (266 LoC), and `domains/mthread/mt_utils.ml` (161 LoC): the `-eva-domains mthread` abstract domain (`join`, `widen`, `narrow`, `is_included`, must-lock mutex registers, thread registers, `BuiltinsResults`, and `Mem_exec` replay).
- Supporting concurrency fixpoint and race-protection logic in `mthread/mt_shared_vars.ml` (835 LoC), `mthread/mt_mutexes.ml` (172 LoC), `mthread/mt_memory.ml` (238 LoC), `mthread/mt_analysis_fixpoint.ml` (312 LoC), `mthread/mt_interferences.ml` (60 LoC), `mthread/mt_cfg.ml` (848 LoC), and `mthread/mt_analysis_hooks.ml` (872 LoC).

## 2. Unified Verification Stack (Track B)

- Docker image `mthread-rocq:local` defined by [`../mthread-verified/docker/Dockerfile.rocq`](../mthread-verified/docker/Dockerfile.rocq), sharing byte-identical `RUN` layers before `LABEL` with [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`).
- Rocq theory `MthreadVerified` composing read-only over `(Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified)` via [`../mthread-verified/rocq/dune`](../mthread-verified/rocq/dune).
- Extraction shim [`../mthread-verified/rocq/zarith_shim.ml`](../mthread-verified/rocq/zarith_shim.ml) byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml).

## 3. Rocq Module Architecture

- [`../mthread-verified/rocq/MthreadTypes.v`](../mthread-verified/rocq/MthreadTypes.v) (`1,066` LoC, `54` Theorems, `13` Lemmas): sorted sets, trilean lattice, thread multiplicity (`MUnique` / `MReplicated`), thread/mutex status lattices, abstract values/memory, and `ModelVerified.MemoryZone` access footprints.
- [`../mthread-verified/rocq/LocksetDomain.v`](../mthread-verified/rocq/LocksetDomain.v) (`997` LoC, `35` Theorems, `9` Lemmas): thread and must-lock mutex registers, `Mt_domain` lattice and `Mem_exec` replay, weak-update transfers, `Top` error fallback, mutual exclusion, and pre-state lockset protection.
- [`../mthread-verified/rocq/Interferences.v`](../mthread-verified/rocq/Interferences.v) (`698` LoC, `17` Theorems, `9` Lemmas): interference records, footprint-aware `interf_is_included`, `by_pos_add_and_widen`, multiplicity-aware `can_thread_interfere`, `applicable_interferences`, `inject_interferences`, `inject_after_change`, `inject_after_unlock`, and unconditional RW+WW shared-base discovery.
- [`../mthread-verified/rocq/MthreadFixpoint.v`](../mthread-verified/rocq/MthreadFixpoint.v) (`615` LoC, `8` Theorems, `9` Lemmas): concrete sequentially-consistent interleaving semantics (`conc_sys_state`, `conc_step`, `conc_steps`), global multi-thread fixpoint soundness (`mthread_fixpoint_sound`), monotone write-summary widening, and executable bounded fixpoint iteration.
- [`../mthread-verified/rocq/MthreadApi.v`](../mthread-verified/rocq/MthreadApi.v) (`368` LoC, `9` Theorems): non-dependent `api_*` extraction facade (`111` operations) plus faithful `api_*_upstream` models for all `9` confirmed live defects and `2` design witnesses.
- [`../mthread-verified/rocq/MthreadCompCertBridge.v`](../mthread-verified/rocq/MthreadCompCertBridge.v) (`855` LoC, `18` Theorems, `7` Lemmas): direct bridge to upstream `coq-compcert.3.18` (`Memory`, `Values`, `Integers`, `Clight`, `ClightBigstep`), proving soundness of CompCert Clight sequentially-consistent interleavings (`bridge_clight_interleaving_sound`) plus `3` concrete end-to-end worked examples.
- [`../mthread-verified/rocq/NegativeWitnesses.v`](../mthread-verified/rocq/NegativeWitnesses.v) (`514` LoC, `23` Theorems): formal refutations (`refute_*`) and verified-fix proofs (`fixed_*_satisfies_spec`) for all `9` confirmed live defects and `2` design witnesses.
- [`../mthread-verified/rocq/Extract.v`](../mthread-verified/rocq/Extract.v) (`391` LoC): `Print Assumptions` audit covering all `164` Theorems and Zarith extraction to [`../mthread-verified/rocq/extracted/mthread_core_rocq.ml`](../mthread-verified/rocq/extracted/mthread_core_rocq.ml) (`1,934` LoC) and [`../mthread-verified/rocq/extracted/mthread_core_rocq.mli`](../mthread-verified/rocq/extracted/mthread_core_rocq.mli) (`677` LoC).

## 4. Confirmed Live Frama-C 34.0~beta Soundness Defects (9)

All defects are tracked as GitHub issues on `Harvester57/Frama-C-verification` (`#95`-`#103`, labels `bug`, `soundness`, `upstream-drafted`), reproduced live in [`../mthread-verified/diff/diff_report.json`](../mthread-verified/diff/diff_report.json), confirmed on real POSIX `pthreads` in [`../mthread-verified/diff/c99_mthread_oracle.c`](../mthread-verified/diff/c99_mthread_oracle.c), and formally refuted/fixed in [`../mthread-verified/rocq/NegativeWitnesses.v`](../mthread-verified/rocq/NegativeWitnesses.v):

| Issue | Defect ID | Upstream Location | Root Cause |
| --- | --- | --- | --- |
| `#95` | `bug_weak_update_strong_lock_suspend` | `mt_register.ml:83-98,194-202,256` | `Make.update` folds strong updates across every candidate key in an imprecise mutex/thread set |
| `#96` | `bug_unlock_error_keeps_locked` | `mt_domain.ml:269-270`, `mt_analysis_hooks.ml:676-696` | Error/imprecise `mutex_unlock` returns `post` unchanged, preserving stale `Locked` mutexes |
| `#97` | `bug_self_replicated_thread_no_interference` | `interferences.ml:307-318`, `mt_shared_vars.ml:559-568` | Self-replicated threads sharing a `Thread.t` identity are unconditionally excluded from interference |
| `#98` | `bug_interference_is_included_ignores_access` | `interferences.ml:42-43,131-132,228-237` | `Interference.is_included` ignores `access`, dropping newly discovered shared bases on re-analysis |
| `#99` | `bug_write_only_shared_var_dropped` | `mt_shared_vars.ml:587-591`, `mt_analysis_fixpoint.ml:164-183` | Default `-mt-write-races=false` excludes write-only globals from `shared_bases` and interference injection |
| `#100` | `bug_local_stack_ptr_shared_ignored` | `interferences.ml:358`, `mt_shared_vars.ml:46,77` | `keep_globals_only` / `Base.is_global` drops escaped stack-local variables passed by pointer across threads |
| `#101` | `bug_unlock_missing_domain_interference_injection` | `interferences.ml:356-381`, `mt_analysis_hooks.ml:692` | `mutex_unlock` calls `sync_values` (Cvalue only) and skips `Interferences.inject`, leaving stale facts in other domains |
| `#102` | `bug_cfg_context_state_after_hides_call_arg_race` | `mt_cfg.ml:832-848` | `update_cfg_contexts` computes locked mutexes from `state_after`, hiding unprotected call-argument reads |
| `#103` | `bug_imprecise_thread_create_start_ignored` | `mt_analysis_hooks.ml:383,445` | Singleton-only `extract_fun`/`extract_int` drops multi-target `thread_create`/`thread_start` |

## 5. Final Verification and Differential Results

- **Rocq 6-gate offline build ([`../mthread-verified/rocq/verify.sh`](../mthread-verified/rocq/verify.sh), [`../mthread-verified/rocq/rocq_report.json`](../mthread-verified/rocq/rocq_report.json)):** `6/6` gates passed in `38.415` s; `5,504` LoC across `8` `.v` files; `164` Theorems + `47` Lemmas (`211` proved statements); `0` `Admitted`; `0` custom axioms (`147` strictly `Closed under the global context`, `11` `Stdlib.Reals`-only and `6` `Stdlib.Reals + CompCert` in `MthreadCompCertBridge.v`); `111/111` exported `api_*` ops; zero `Obj.magic`/`assert false`/`==`/mutable refs; byte-identical extraction.
- **5-part offline differential suite ([`../mthread-verified/diff/run_diff.sh`](../mthread-verified/diff/run_diff.sh), [`../mthread-verified/diff/diff_report.json`](../mthread-verified/diff/diff_report.json)):**
  - Part A: 4-way (`gcc`/`clang`, `-O2`/`-O0`, `-pthread`) + ASan/UBSan byte-identical (`69` lines), `9/9` real POSIX `pthreads` counterexamples confirmed, `60/60` SC interleaving scenarios.
  - Part B: `9/9` live Frama-C `34.0~beta` defects reproduced (`#95`-`#103`) with both sound controls verified.
  - Part C: `40` seeded multithreaded snippets x `2` configs (`default`, `-eva-slevel 8`), `0` timeouts, `0` unsoundness.
  - Part D: `10/10` direct `Eva__Mt_register.{Mutex,Thread}` OCaml checks passed.
  - Part E: `111/111` extracted `api_*` ops, `86/86` law checks (`0` failures), `240/240` concrete interleaving checks (`0` failures), `no_inject` mutant caught (`240/240` failures), `9/9` upstream-vs-verified replays passed.
- **Documentation & Test Suite:** [`../mthread-verified/README.md`](../mthread-verified/README.md), [`../mthread-verified/TCB_AUDIT.md`](../mthread-verified/TCB_AUDIT.md), and [`../mthread-verified/tests/test_mthread_verified.py`](../mthread-verified/tests/test_mthread_verified.py) passing `pytest`, `ruff check`, `ruff format --check`, and `mypy`.
