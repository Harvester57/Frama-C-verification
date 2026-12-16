# `Mthread_core`: Formally Verified Model of the Eva Mthread & Concurrency Core

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A domain state holding a thread register, a mutex register, a return value and a result map; an abstract memory that is top or a map from base identifiers to abstract values, where an abstract value is top or a finite set of integers. An interference table lists per-thread interferences, each made of an abstract memory, a lock set and a read and write access footprint, together with a set of shared identifiers.
>
> **Central types:** `mt_domain_state` (record, `4` fields, [`LocksetDomain.v`](./rocq/LocksetDomain.v)); `abs_mem` (inductive type, `2` constructors, [`MthreadTypes.v`](./rocq/MthreadTypes.v)); `aval` (inductive type, `2` constructors, [`MthreadTypes.v`](./rocq/MthreadTypes.v)); `interf_table` (record, `2` fields, [`Interferences.v`](./rocq/Interferences.v)).
>
> **Limits of the model:**
>
> - An abstract value is top or a finite set of integers; intervals, pointers and floating-point values are not cases of the value type. (`aval` in [`MthreadTypes.v`](./rocq/MthreadTypes.v))
> - Abstract and concrete memory are indexed by base identifier only; offsets inside a base are not part of the memory map. (`abs_mem` in [`MthreadTypes.v`](./rocq/MthreadTypes.v))
> - Thread code has no syntax tree: the step relation of a thread is a parameter over program positions, and an action is one of no-op, write, lock, unlock or spawn. (`step_spec` in [`MthreadFixpoint.v`](./rocq/MthreadFixpoint.v))
> - The result over all threads is a function from thread and position to abstract state constrained by a post-fixpoint predicate; no exported operation computes it, and the exported iteration injects interferences into one abstract memory under a fuel bound. (`is_mt_postfixpoint` in [`MthreadFixpoint.v`](./rocq/MthreadFixpoint.v))
>
> **Operations:** `98` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `13` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `5` class A1, `4` class B, `68` class C; `21` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`Mthread_core` is a Rocq `9.2.0` formalization of Frama-C `34.0~beta` Eva's concurrent thread-interference engine and Mthread abstract domain (`frama-c-eva/core/engine/concurrency/{interferences.ml,thread.ml}`, `domains/mthread/{mt_domain.ml,mt_register.ml,mt_utils.ml}`, and `mthread/{mt_shared_vars.ml,mt_mutexes.ml,mt_memory.ml,mt_analysis_fixpoint.ml,mt_interferences.ml,mt_cfg.ml,mt_analysis_hooks.ml}`, options `-eva -mthread`). It models thread and must-lock mutex registers with multiplicity (`MUnique` / `MReplicated`), weak-update transfers on imprecise key sets, `Top` error fallback on imprecise unlocks, `Mt_domain` lattice and `Mem_exec` replay, lockset-based mutual exclusion, footprint-aware interference inclusion (`interf_is_included`), per-position delayed widening (`by_pos_add_and_widen`), self-replicated interference applicability, unconditional RW+WW shared-base discovery (including escaped stack locals), unlock-time cross-domain interference injection, pre-state CFG lockset capture, and a global multi-thread fixpoint. It is proved sound with respect to a sequentially-consistent concrete interleaving operational semantics, extracted to OCaml `5.5.2`, bridged directly to upstream CompCert `3.18` `Clight` / `ClightBigstep` (zero manual CompCert mirrors), and tested differentially against live Frama-C `34.0~beta` and a 4-way C99 POSIX `pthreads` + interleaving oracle. It follows the unified Track B stack of [`../AGENTS.md`](../AGENTS.md).

The differential and oracle figures below come from [`./diff/diff_report.json`](./diff/diff_report.json) (written by [`./diff/run_diff.sh`](./diff/run_diff.sh)), and the Rocq proof gates are checked by [`./rocq/verify.sh`](./rocq/verify.sh) and [`./tests/test_mthread_verified.py`](./tests/test_mthread_verified.py).

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/MthreadTypes.v`](./rocq/MthreadTypes.v) | Sorted integer sets, trilean lattice, thread multiplicity (`MUnique` / `MReplicated`), thread/mutex status lattices, abstract values/memory, and `ModelVerified.MemoryZone` access footprints |
| [`./rocq/LocksetDomain.v`](./rocq/LocksetDomain.v) | Thread and must-lock mutex registers, weak-update transfers, `Top` unlock error fallback, `Mt_domain` lattice and `Mem_exec` `filter`/`reuse`, mutual exclusion, and pre-state lockset protection |
| [`./rocq/Interferences.v`](./rocq/Interferences.v) | Interference records, footprint-aware `interf_is_included`, `by_pos_add_and_widen`, multiplicity-aware `can_thread_interfere`, `applicable_interferences`, `inject_interferences`, `inject_after_change`, `inject_after_unlock`, and unconditional RW+WW shared-base discovery |
| [`./rocq/MthreadFixpoint.v`](./rocq/MthreadFixpoint.v) | Concrete sequentially-consistent interleaving operational semantics (`conc_sys_state`, `conc_step`, `conc_steps`), global multi-thread fixpoint soundness (`mthread_fixpoint_sound`), monotone write-summary widening, and bounded fixpoint iteration |
| [`./rocq/MthreadApi.v`](./rocq/MthreadApi.v) | Non-dependent OCaml extraction facade exporting `111` `api_*` operations, including faithful `api_*_upstream` models for all `9` confirmed live defects (`#95`-`#103`) and `2` design witnesses |
| [`./rocq/MthreadCompCertBridge.v`](./rocq/MthreadCompCertBridge.v) | Direct bridge over upstream CompCert `3.18` `Memory`, `Values`, `Integers`, `Clight`, and `ClightBigstep` (`bridge_clight_interleaving_sound`) plus `3` concrete worked examples |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | Closed refutation (`refute_*`) and fixed-spec (`fixed_*_satisfies_spec`) theorems for all `9` confirmed live Frama-C `34.0~beta` defects (`#95`-`#103`) and `2` design witnesses |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` audit for all `164` Theorems and Zarith OCaml extraction directives |
| [`./rocq/extracted/mthread_core_rocq.ml`](./rocq/extracted/mthread_core_rocq.ml), [`./rocq/extracted/mthread_core_rocq.mli`](./rocq/extracted/mthread_core_rocq.mli) | Committed OCaml extraction (`1,934` and `677` lines; zero `Obj.magic`, zero `assert false`, zero `==`, zero mutable references) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) | Zarith shim, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Six-gate offline Rocq verification script and machine-readable proof report (`211` proved statements, `0` `Admitted`, `0` custom axioms) |
| [`./diff/c99_mthread_oracle.c`](./diff/c99_mthread_oracle.c) | 4-way (`gcc`/`clang`, `-O2`/`-O0`, `-pthread`) + ASan/UBSan C99 oracle (`9` real POSIX `pthreads` counterexample witnesses + `60` deterministic SC interleaving scenarios) |
| [`./diff/diff_probe.ml`](./diff/diff_probe.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | 5-part (Parts A-E) differential test suite and machine-readable report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Image `mthread-rocq:local` (byte-identical `RUN` layers before `LABEL` to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) for Docker layer-cache sharing) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit |
| [`./tests/test_mthread_verified.py`](./tests/test_mthread_verified.py) | Host unit tests and offline Docker integration tests |
| [`../docs/PLAN_MTHREAD_VERIFIED.md`](../docs/PLAN_MTHREAD_VERIFIED.md) | Architecture and verification plan |

---

## Scope: 111 Exported Operations

[`./rocq/MthreadApi.v`](./rocq/MthreadApi.v) exports `111` `api_*` operations, all exercised by [`./diff/diff_probe.ml`](./diff/diff_probe.ml):

| Group | Count | Operations |
| :--- | ---: | :--- |
| Sorted sets, trilean, multiplicity, and statuses | 31 | `api_zset_{empty,singleton,add,remove,union,inter,memb,disjoint,subset,eqb}`, `api_tri_{true,false,unknown,eqb,leb,join,maybe_true,maybe_false}`, `api_mult_{unique,replicated,join,is_replicated}`, `api_ts_{default,top,make,join,leb}`, `api_ms_{locked,unlocked,join,leb}` |
| Abstract values, memory, and `MemoryZone` footprints | 24 | `api_aval_{top,bot,singleton,join,widen,is_included}`, `api_mem_{top,empty,get,set,join,widen,is_included,overwrite,project}`, `api_zone_{bottom,top,base,join,is_included}`, `api_access_{bottom,make,join,write_bases}` |
| `LocksetDomain` registers, domain state, and protection | 28 | `api_tr_{top,register,start,suspend,cancel,join,is_included,status}`, `api_mr_{top,register,lock,unlock,join,is_included,locked}`, `api_mt_{top,default,empty,make,join,widen,narrow,is_included,locked,filter_memexec,reuse_memexec}`, `api_locksets_protect`, `api_cfg_locks_pre` |
| Interferences, shared bases, and fixpoint | 15 | `api_interf_{make,is_included,join,widen}`, `api_by_pos_add_and_widen`, `api_itbl_make`, `api_can_thread_interfere`, `api_applicable`, `api_inject`, `api_inject_after_change`, `api_inject_after_unlock`, `api_tba_make`, `api_compute_shared_bases`, `api_write_summary_widen`, `api_fixpoint_inject_iter` |
| Faithful `_upstream` models (Part E) | 13 | `api_mr_lock_upstream`, `api_tr_suspend_upstream`, `api_mr_unlock_upstream`, `api_can_thread_interfere_upstream`, `api_interf_is_included_upstream`, `api_by_pos_add_upstream`, `api_compute_shared_bases_upstream`, `api_inject_after_change_upstream`, `api_inject_after_unlock_upstream`, `api_cfg_locks_upstream`, `api_tr_start_upstream`, `api_mr_narrow_upstream`, `api_mt_widen_upstream` |

---

## Summary of Verified & Differential Results

From [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (offline 6-gate `verify.sh` in `mthread-rocq:local`, `38.415` s) and [`./diff/diff_report.json`](./diff/diff_report.json) (offline run inside `framac-analysis:latest`, Frama-C `34.0~beta`, OCaml `5.5.2`, seed `42`):

| Stage / Part | Check | Result |
| :--- | :--- | :--- |
| **Rocq 6-gate verification** | `8` `.v` files (`5,504` LoC), `164` Theorems + `47` Lemmas (`211` proved statements) | `6/6` gates passed; `0` `Admitted`; `164/164` `Print Assumptions` audited (`147` closed -- 100% of all `6` core modules, `11` `Stdlib.Reals`-only and `6` `Stdlib.Reals + CompCert` in `MthreadCompCertBridge.v`, `0` unexpected axioms); `9/9` live defects + `2/2` design witnesses refuted and proved fixed |
| **Part A (C99 pthreads + SC oracle)** | `9` real POSIX `pthreads` deterministic-handshake counterexamples + `60` SC interleaving scenarios (`69` lines) | Byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` (`-std=c99 -Wall -Wextra -Werror -pthread`) and `clang -O1 -fsanitize=address,undefined` (`0` sanitizer errors); `9/9` pthreads witnesses confirmed |
| **Part B (Live Frama-C defects)** | Live `frama-c -eva -mthread` reproducers for all `9` confirmed defects (`#95`-`#103`) plus sound controls (`-mt-write-races` for `#99`, plain Cvalue for `#101`) | `9/9` live defects reproduced; both controls verified sound |
| **Part C (Generated snippets)** | `40` seeded multithreaded C99 snippets x `2` Eva configs (`default`, `-eva-slevel 8`), `80` runs total | `0` timeouts, `0` unsoundness |
| **Part D (Direct `Eva__Mt_register`)** | `10` direct OCaml checks on live `Eva__Mt_register.{Mutex,Thread}` (lattice order, join UB, narrow design witness, `#95` strong lock on cardinality-2 set) | `10/10` direct checks passed (`0` failures) |
| **Part E (Extracted `Mthread_core_rocq`)** | `111/111` exported `api_*` ops, `86` lattice/algebraic checks, `240` randomized concrete interleaving checks + `no_inject` mutant check, `9/9` upstream-vs-verified replays | `0` law failures, `0` interleaving failures, `no_inject` mutant caught (`240/240` failures), `9/9` upstream models reproduce and verified `Mthread_core` fixes |

---

## Confirmed Frama-C `34.0~beta` Mthread Soundness Defects (9)

All defects are tracked as GitHub issues on `Harvester57/Frama-C-verification` (zero ad-hoc upstream bug report files in this repository, per Section 1 of [`../AGENTS.md`](../AGENTS.md)):

| # | GitHub | Defect ID | Upstream Location | Summary |
| ---: | :--- | :--- | :--- | :--- |
| 1 | `#95` | `bug_weak_update_strong_lock_suspend` | `mt_register.ml:83-98,194-202,256` | `Make.update` folds strong updates across every candidate key in an imprecise mutex/thread set (`mutex_lock(c ? m1 : m2)` marks both locked; `thread_suspend(c ? t1 : t2)` marks both suspended) |
| 2 | `#96` | `bug_unlock_error_keeps_locked` | `mt_domain.ml:269-270`, `mt_analysis_hooks.ml:676-696` | Error/imprecise `mutex_unlock` returns `post` unchanged via `Result.log ~error:(post, top)`, retaining stale `Locked` mutexes |
| 3 | `#97` | `bug_self_replicated_thread_no_interference` | `interferences.ml:307-318`, `mt_shared_vars.ml:559-568`, `mt_mutexes.ml:105`, `mt_analysis_hooks.ml:260` | Self-replicated threads sharing a `Thread.t` identity are unconditionally excluded from concurrent interference and shared-variable detection |
| 4 | `#98` | `bug_interference_is_included_ignores_access` | `interferences.ml:42-43,131-132,228-237` | `Interference.is_included` checks only post-state memory and ignores `access`, permanently dropping newly discovered shared bases in later fixpoint iterations |
| 5 | `#99` | `bug_write_only_shared_var_dropped` | `mt_shared_vars.ml:587-591`, `mt_analysis_fixpoint.ml:164-183` | Default `-mt-write-races=false` excludes write-only globals from `shared_bases` and interference injection, unsoundly proving `//@ assert g == 1;` valid (while `-mt-write-races` reports `unknown`) |
| 6 | `#100` | `bug_local_stack_ptr_shared_ignored` | `interferences.ml:358`, `mt_shared_vars.ml:46,77`, `mt_interferences.ml:18`, `mt_analysis_hooks.ml:425` | `keep_globals_only` / `Base.is_global` filters out escaped stack-local variables passed by pointer across threads, missing concurrent writes and proving false assertions valid |
| 7 | `#101` | `bug_unlock_missing_domain_interference_injection` | `interferences.ml:356-381`, `mt_shared_vars.ml:72`, `mt_analysis_hooks.ml:692`, `transfer_stmt.ml:252-255` | `mutex_unlock` calls `sync_values` (Cvalue only) and skips `Interferences.inject`, leaving stale relational facts in `-eva-domains symbolic-locations` (plain Cvalue control is sound `unknown`) |
| 8 | `#102` | `bug_cfg_context_state_after_hides_call_arg_race` | `mt_cfg.ml:832-848` | `update_cfg_contexts` computes locked mutexes from `state_after` instead of `state_before`, hiding unprotected call-argument reads before a callee acquires the mutex |
| 9 | `#103` | `bug_imprecise_thread_create_start_ignored` | `mt_analysis_hooks.ml:383,445` | Singleton-only `extract_fun`/`extract_int` drops multi-target `Frama_C_thread_create`/`Frama_C_thread_start`, leaving candidate threads unanalyzed |

---

## Reproducing Locally (Offline Docker)

All Docker runs execute offline (`--network=none`) via `docker create` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` into a writable `/tmp/work` copy (never `-v` bind mounts on OneDrive).

```powershell
# Host unit tests (fast, no Docker required)
pytest mthread-verified/tests/test_mthread_verified.py

# Lint and typecheck
ruff check mthread-verified/tests/test_mthread_verified.py
ruff format --check mthread-verified/tests/test_mthread_verified.py
mypy mthread-verified/tests/test_mthread_verified.py

# Full offline Docker integration tests (verify.sh + run_diff.sh)
$env:FRAMAC_DOCKER_TESTS = "1"
pytest mthread-verified/tests/test_mthread_verified.py
```
