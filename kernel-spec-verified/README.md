# `KernelSpec_core`: Formally Verified Model of Frama-C Property Consolidation, Ghost Code, Generated Contracts and Reduc

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A property database of entries (identifier, kind, emissions) with a consolidation function returning a consolidated status and report categories; a ghost-tagged statement language over an integer memory with a ghost check, a termination-aware ghost check over ghost functions that records their loop-variant and decreases annotations, and an erasure function. Also inference of assigns location classes from a prototype or an inline-assembly operand list, and a translation of abstract values (small sets, intervals with congruence, float intervals) into predicates over one term.
>
> **Central types:** `cstatus` (inductive type, `11` constructors, [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v)); `gstmt` (inductive type, `7` constructors, [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v)); `aloc` (inductive type, `7` constructors, [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v)); `ival` (inductive type, `3` constructors, [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v)).
>
> **Limits of the model:**
>
> - A property is an integer identifier with a kind and a list of emissions; its predicate and program location are not represented. (`pentry` in [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v))
> - Ghost-language expressions are constants, variables, a dereference of a variable and addition, over a memory that maps each location to an integer. (`gexpr` in [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v))
> - The termination-aware ghost check records only that a loop variant or a decreases clause is present; its termination and erasure theorems take the proof obligations of those annotations (a variant non-negative and decreasing at each iteration, a decreases measure decreasing at each recursive call) as premises, which the model does not discharge. (`term_obligations` in [`GhostNonInterference.v`](./rocq/GhostNonInterference.v))
> - Prototype parameter types are int, char, void, pointer and struct, a struct being described only by whether it has a pointer field. (`cty` in [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v))
> - Abstract values are small integer sets, integer intervals with congruence and float intervals; pointer values are not constructors. (`ival` in [`KernelSpecTypes.v`](./rocq/KernelSpecTypes.v))
>
> **Operations:** `25` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `10` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `8` class B, `16` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `2` of the operations that analyses call received the same arguments in every counted call. Analyses also call `2` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-15`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 37 of the verification campaign. `KernelSpec_core` formalizes, in Rocq 9.2 against upstream CompCert 3.18 and Flocq 4.2.2, four kernel services that turn analysis results into trusted ACSL facts: the consolidation of property statuses and its reports, the ghost-code non-interference checks, the specifications Frama-C generates for undefined functions and inline assembly, and the Reduc plug-in that turns Eva values into ACSL assertions. It proves soundness of verified versions of each, extracts both the verified and the faithful upstream models to OCaml 5.5.2, and checks them differentially against live Frama-C.

Upstream under test: Frama-C `35.0~~dev (Bromine)`, source tree `VERSION 35~dev`, git `438c6df4c2`, from the local image `framac-dropin-src:local` (sources in `/home/opam/frama-c`). See [`../docs/PLAN_KERNEL_SPEC_VERIFIED.md`](../docs/PLAN_KERNEL_SPEC_VERIFIED.md) for the audit and the proof plan.

Modeled upstream code:

1. Property statuses: `src/kernel/services/ast_data/property_status.ml` (local statuses, `reduce`, `hconj`, `choose_best_emitter`, `merge`, the memoized consolidation driver and its cycle handling), `statuses_by_call.ml` (call-site proxies of `requires`), `property.ml` / `annotations.ml` (property kinds), and `plugins/report` (`dump`, `classify`).
2. Ghost code: `src/kernel/internals/typing/ghost_accesses.ml` (ghost writes, address-of, builtins, asm) and `ghost_cfg.ml` (ghost control flow, ghost calls).
3. Generated contracts: `populate_spec.ml` (`-generated-spec-mode` table, `allocates`), `infer_assigns.ml` (assigns from a prototype) and `asm_contracts.ml` (assigns of inline assembly).
4. Reduc: `plugins/reduc/src/value2acsl.ml` and `misc.ml` (Eva `Ival` / float intervals to ACSL, `%.12g` float printing) and the injection of the generated assertions as `True` statuses.

## Verification Summary

| Item | Result |
| --- | --- |
| Rocq gates ([`./rocq/verify.sh`](./rocq/verify.sh)) | 6/6 passed, offline, [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| Proved statements | 171 (79 Theorems + 92 Lemmas), 0 `Admitted` |
| Assumption audit (every Theorem) | 53 closed, 24 Stdlib.Reals only (Flocq `B2R`), 2 Stdlib.Reals + CompCert `Events` parameters (both in the bridge), 0 unexpected axioms |
| Rocq sources | 9 files, 3,114 lines (largest: [`./rocq/PropertyConsolidation.v`](./rocq/PropertyConsolidation.v), 772) |
| Extracted OCaml | [`./rocq/extracted/kernel_spec_core_rocq.ml`](./rocq/extracted/kernel_spec_core_rocq.ml) (2,226 lines) and `.mli` (625 lines); 35 `api_*` operations (25 verified + 10 `_upstream`) |
| Differential campaign ([`./diff/run_diff.sh`](./diff/run_diff.sh)) | 5/5 parts passed, offline, [`./diff/diff_report.json`](./diff/diff_report.json); 0 model-versus-live mismatches |
| Live defects | 9 confirmed, issues #212 to #215 and #222 to #226 |

Main theorems:

- Consolidation ([`./rocq/PropertyConsolidation.v`](./rocq/PropertyConsolidation.v)): `consolidation_sound`: for every interpretation under which the emitted statuses are sound, a property consolidated `Valid` or `Considered_valid` holds and one consolidated `Invalid` does not; a dependency cycle never yields `Valid`. `justified_consolidated_valid` excludes the vacuous model (every finitely justified property is consolidated `Valid`); `false_reachable_reported`: a reachable `False` emission is never hidden as dead; `merge_dead_requires_invalid_hyp` and `conflict_valid_not_dead`: verified `merge` never fabricates `CValidButDead` / `TDead` without an `HInvalid` hypothesis (covering the symmetrical `#215` branch `(vm = true, im = false)`); `classify_sound` and `dump_valid_exact` lift this to `-report` and `-report-classify`; `callsite_proxy_sound` and `proxy_empty_conservative`: a callee `requires` is consolidated `Valid` only if there is at least one call site (empty call-site lists return `CUnknown`) and it is valid or dead at every call site, indirect calls included.
- Ghost code ([`./rocq/GhostNonInterference.v`](./rocq/GhostNonInterference.v)): `ghost_erasure_sound` is a two-execution theorem: for a program accepted by the verified checker, every terminating instrumented execution is matched by the erased program from any state agreeing on non-ghost memory, with the same final non-ghost memory, and conversely; `ghost_check_sound` (accepted ghost code leaves non-ghost memory unchanged), `ghost_terminates` (accepted ghost code terminates within the static fuel bound `gdepth`), `ghost_check_refines_upstream`. The termination-aware checker `ghost_check_term` (used by the `ghost_cfg.ml` hook of #223) also accepts loops carrying a `loop variant` and recursion among functions carrying `decreases`: `ghost_term_frame` (accepted ghost code leaves non-ghost memory unchanged), and, under the premise that those annotations hold (`term_obligations`, which the model does not discharge), `ghost_term_terminates` and `ghost_erasure_term_sound`; `ghost_check_implies_term` (every program `ghost_check` accepts is accepted). The bridge theorem `bridge_ghost_erasure_sound` ([`./rocq/KernelSpecCompCertBridge.v`](./rocq/KernelSpecCompCertBridge.v)) states erasure over CompCert's `ClightBigstep.exec_stmt`.
- Generated contracts ([`./rocq/SpecPopulate.v`](./rocq/SpecPopulate.v)): `inferred_assigns_sound`: the verified `assigns` clause inferred from a prototype covers every location the function may write; `populate_assigns_sound`, `allocates_sound`, `asm_contract_sound`.
- Reduc ([`./rocq/ReducValue2Acsl.v`](./rocq/ReducValue2Acsl.v)): `value2acsl_sound`: every concrete value of the Eva abstraction satisfies the verified ACSL predicate, with floats compared by their exact rational value, which is Flocq's `B2R` (`b2q_exact`); `congruence_pred_sound`, `float_bound_exact`; `reduc_inject_sound` and `reduc_inject_acyclic`: injecting the predicate as a hypothesis-free `True` status preserves all four soundness premises of `PropertyConsolidation.consolidation_sound` and consolidates `Valid`.

Differential parts:

Oracle rule: live Frama-C must equal the `_upstream` models exactly; the verified models must never be contradicted by a concrete execution.

- Part A: C99 oracle [`./diff/c99_kernel_spec_oracle.c`](./diff/c99_kernel_spec_oracle.c), 1,071 output lines (549 double and 108 float `%.12g` records, 393 C `%` records, ghost erasure runs, 9 facts), byte-identical under gcc and clang at `-O0` and `-O2`, clean under gcc ASan+UBSan; legal ghost code gives the same output with and without ghost code, illegal ghost code (builtin write, asm) does not.
- Part B: 12 live reproducers and 11 controls in [`./diff/live/`](./diff/live/) (the 9 defects, `reduc_float_bound_inward` with an extra RTE variant, and the two warned design choices), each run through Frama-C with its `EXPECT` lines and compiled with gcc and clang as concrete ground truth; 12/12 reproduce, 11/11 controls hold. The one recorded divergence is by design: the induction cycle of the WP control consolidates `Valid` live and `Valid_under_hyp` in the verified model.
- Part C: 48 seeded programs ([`./diff/seeded_programs.py`](./diff/seeded_programs.py)) in four families: consolidation (72/72 live statuses equal `_upstream`, no verified `Valid` contradicted by execution), ghost (12/12 accept/reject decisions equal `_upstream`, 4/12 accepted by the verified checker with 0 non-ghost erasure disagreements against 1/8 upstream-accepted, executions equal the model), contracts (180/180 clauses equal `_upstream`; upstream misses 37 concrete writes and asm contracts 2, the verified clauses 0) and Reduc (225/225 predicates equal the `_upstream` model, with 0 unmatched, accounting for the 27 previously unmatched predicates: 9 `zz == 0.0` range predicates in the 3 `div` programs and 18 `z in [-DBL_MAX, +DBL_MAX]` predicates in the 6 `union` programs where Eva's default `-warn-special-float` reduces `z` to finite doubles; 298 runtime violations of the live predicates, 0 of the verified ones); 0 crashes, gcc and clang agree.
- Part D: a module loaded into live Frama-C ([`./diff/diff_probe_upstream.ml`](./diff/diff_probe_upstream.ml)) queries `Property_status` on 224 synthetic graphs (842/842 answers equal `cons_up`, 3 query-order-dependent), prints 481 float literals (481/481 equal `q12`), and sweeps 155 contract and 160 ghost cases (all equal `_upstream`); 13/13 structural signatures of the defects are present in the upstream sources.
- Part E: [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml) runs 6,788 checks over all 35 operations (1,062 oracle records replayed, sweeps over 400 graphs, 3,000 ghost programs, 1,500 prototypes, 1,500 asm statements and 14,318 concretization members, including 1,501 `api_ghost_eval`, 4,811 `api_dump`, and 1,948 `api_classify` calls: 0 verified unsound results against 101, 389, 6,580, 2,809 and 3,798 upstream ones); 10/10 intentional mutants caught.

## File Index

| File | Content |
| --- | --- |
| [`./rocq/KernelSpecTypes.v`](./rocq/KernelSpecTypes.v) | Status lattice, property databases, report categories, ghost language, prototypes and asm operands, Eva values and ACSL predicates |
| [`./rocq/PropertyConsolidation.v`](./rocq/PropertyConsolidation.v) | Shared consolidation rules, verified `cons_v` and faithful memoized `cons_up`, report, call-site proxy, soundness |
| [`./rocq/GhostNonInterference.v`](./rocq/GhostNonInterference.v) | Ghost semantics with fuel, erasure, verified and upstream checkers, non-interference and termination |
| [`./rocq/SpecPopulate.v`](./rocq/SpecPopulate.v) | Frame semantics of prototypes, `infer_assigns`, `-generated-spec-mode`, `allocates`, asm contracts |
| [`./rocq/ReducValue2Acsl.v`](./rocq/ReducValue2Acsl.v) | Doubles as exact rationals, `%.12g` rounding (`q12`), concretization, `value2acsl`, injection |
| [`./rocq/KernelSpecApi.v`](./rocq/KernelSpecApi.v) | 35 flat extractable operations |
| [`./rocq/KernelSpecCompCertBridge.v`](./rocq/KernelSpecCompCertBridge.v) | Bridges to CompCert `Integers`, `Floats`, `Memory`, `Clight`, `ClightBigstep` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `WITNESS` catalogue, `refute_buggy_*` / `fixed_*_satisfies_spec` pairs |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all 79 Theorems, extraction |
| [`./diff/`](./diff/) | Offline differential campaign (Parts A to E), live reproducers in [`./diff/live/`](./diff/live/) |
| [`./tests/test_kernel_spec_verified.py`](./tests/test_kernel_spec_verified.py) | Host QA suite |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base and modeling caveats |

## Confirmed Live Defects (Frama-C `35.0~~dev (Bromine)`)

Every defect has a live reproducer and a control in [`./diff/live/`](./diff/live/) and a `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` pair in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v). Labels: `bug`, `upstream-pending`, plus `soundness` where marked. Nothing was filed upstream.

| Issue | Stem | Class | Upstream location | Live symptom |
| --- | --- | --- | --- | --- |
| [#212](https://github.com/Harvester57/Frama-C-verification/issues/212) | `cycle_memo_order` | Soundness | `property_status.ml:1052-1059, 1125-1135` | a WP assertion that fails on iteration 2 is consolidated `Valid`; the status depends on query order |
| [#213](https://github.com/Harvester57/Frama-C-verification/issues/213) | `classify_invalid_under_hyp` | Soundness | `plugins/report/src/classify.ml:381-390, 446` | an assertion Eva proves invalid is absent from `-report-classify` |
| [#214](https://github.com/Harvester57/Frama-C-verification/issues/214) | `callsite_fptr_proxy` | Soundness | `statuses_by_call.ml:106-124` | a callee `requires` is `Valid` under WP although the call `fp(-1)` violates it |
| [#215](https://github.com/Harvester57/Frama-C-verification/issues/215) | `false_reachable_dead` | Soundness (API level) | `property_status.ml:1002-1024` | a hypothesis-free `False_and_reachable` is consolidated `Invalid_but_dead` |
| [#222](https://github.com/Harvester57/Frama-C-verification/issues/222) | `ghost_builtin_write` | Soundness | `ghost_accesses.ml:64-81, 155-211` | ghost `__builtin_memset(&x, ...)` on a non-ghost `x` is accepted; WP proves facts the erased program violates |
| [#223](https://github.com/Harvester57/Frama-C-verification/issues/223) | `ghost_nonterm_call` | Soundness | `ghost_cfg.ml:157` | a non-terminating ghost call makes the real code dead for Eva; the erased program crashes |
| [#224](https://github.com/Harvester57/Frama-C-verification/issues/224) | `reduc_nan_false` | Soundness | `value2acsl.ml:53-62`, `misc.ml:31` | a NaN-possible value is injected as `assert \false` with status `Valid` |
| [#225](https://github.com/Harvester57/Frama-C-verification/issues/225) | `reduc_float_bound_inward` | Soundness | `value2acsl.ml:25`, `logic_const.ml:181-184` | `%.12g` bounds exclude the value (`1.0/3.0`, `1e308`); WP discharges a real division-by-zero alarm |
| [#226](https://github.com/Harvester57/Frama-C-verification/issues/226) | `reduc_congruence_negative` | Soundness | `value2acsl.ml:43-51` | `x % 4 == 1` excludes the negative values of the congruence class (`-399`) |

On #214, WP warns about the indirect call (`Missing 'calls' for default behavior`, `Unknown callee, considering non-terminating call`) and treats it as unreachable; the defect is kept as a bug because the report still shows the callee's `requires` as plain `[ Valid ] ... by Call Preconditions`, with no dependency on the unproved termination of `main` (compare the asm case, which stays `Partial`), and because adding a `calls` clause (the control) makes the call site a proxy instance and leaves `Pos` unproved.

Design choices of upstream refuted on the model only (no issue; upstream warns or never reaches them): `infer_assigns_ptr_to_ptr` (`assigns \nothing` for `int **`), `asm_memory_clobber` (a `"memory"` clobber yields no `\everything`), `allocates_nothing`.

## Reproducing Offline

```powershell
.\tools\rocq_dev.ps1 init kernel-spec -Image kernel-spec-rocq:local
```

The 6-gate verification runs `cd kernel-spec-verified/rocq && ./verify.sh` inside `kernel-spec-rocq:local` (built from [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) with `fval-verified/rocq` staged next to it for shim parity; the differential campaign runs `cd kernel-spec-verified/diff && ./run_diff.sh` inside `framac-dropin-src:local`. Both use `docker create --network=none`, `docker cp`, `docker start -a`, `docker cp`, `docker rm -f` (no bind mounts), as automated by the Docker-gated test:

```powershell
$env:FRAMAC_DOCKER_TESTS = "1"; pytest kernel-spec-verified/tests -n 0
```
