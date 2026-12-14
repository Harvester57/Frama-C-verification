# Engine drop-in: trusted computing base

This audit covers the Eva engine patch of [`./verified-engine.patch`](./verified-engine.patch), applied to Frama-C `master` `438c6df4c2` (`35.0~~dev`) by [`./apply_engine_patch.sh`](./apply_engine_patch.sh). It separates what is proved in Rocq from what is unverified OCaml glue in the engine. The patch exists to eliminate the two taint defects that live in Eva's engine rather than in a domain:

- GitHub #34: `bug_taint_memexec_acsl_taint_dropped`.
- GitHub #48: `bug_taint_slevel_one_sided_branch_drops_taint`.

## Proved in Rocq (taint-verified)

[`../../taint-verified/rocq/TaintEngineHooks.v`](../../taint-verified/rocq/TaintEngineHooks.v) has 13 theorems and 1 lemma. [`../../taint-verified/rocq/TaintApi.v`](../../taint-verified/rocq/TaintApi.v) re-exports 4 of them at the API level. All are audited by `Print Assumptions` in `verify.sh`: 0 `Admitted` and 0 custom axioms.

| Decision taken by the extracted core | Operation | Theorems |
| --- | --- | --- |
| #34: Mem_exec cache-key and output bases are the C `Inout` bases plus the bases written by ACSL taint annotations | `api_memexec_extend_bases` | `memexec_extend_bases_spec` (exactly the union), `memexec_extend_bases_keeps_logic_written`, `ts_filter_memexec_extended_keeps_taint` (the stored output keeps the taint of every logic-written base), `mt_reuse_extended_sound` / `api_mt_reuse_extended_sound` |
| #48: the engine must join the states of a statement iff the statement closes a tainted control scope in one of them | `api_partitions_must_merge` (plus `api_ss_scope_closes_at`, `api_ts_scope_closes_at`, `api_mt_scope_closes_at`) | `ts_scope_kept_if_not_closing` (no merge is needed elsewhere: the filter keeps every tainted scope open), `partitions_must_merge_if_scope_closed` / `api_partitions_must_merge_if_scope_closed` (every statement where a partition leaves its tainted scope is a merge point) |
| #48: the post-dominator transfer on the merged state is sound | `api_ts_merge_partitions`, `api_ts_partition_merge_assign`, `api_ts_slevel_postdom_fixed` | `ts_merge_partitions_sound` (the join relates every pair related by one partition), `ts_partition_merge_assign_sound` / `api_ts_partition_merge_assign_sound` (weak update), `ts_partition_merge_assign_strong_sound` (strong update), `ts_slevel_postdom_fixed_is_merge` |

`mt_reuse_extended_sound` is the Mem_exec reuse contract. Its hypotheses are:

- the call leaves every bit outside its C outputs and its logic-written bases unchanged;
- the stored output relates the callee's executions.

Under those hypotheses, `mt_reuse` on the extended bases relates the executions after the call. Without the extension, the frame hypothesis fails for a base written only by `/*@ taint g; */`. That failure is refuted concretely in [`../../memexec-verified/rocq/NegativeWitnesses.v`](../../memexec-verified/rocq/NegativeWitnesses.v) (`refute_taint_memexec_acsl_taint_dropped`) and [`../../taint-verified/rocq/NegativeWitnesses.v`](../../taint-verified/rocq/NegativeWitnesses.v) (`refute_buggy_taint_memexec_acsl_taint_dropped`). #48 is refuted by `refute_buggy_taint_slevel_one_sided_branch_drops_taint` in the latter file.

## Unverified OCaml glue (the engine patch)

The patch has 190 added lines and 1 removed line in 8 files of `plugins/eva/src`. None of this glue is proved.

- **`utils/engine_taint_hooks.ml` (new, 79 lines; `.mli` 47 lines).**
  - Conversions: `Base.t` to the core's `base_id` (`Base.id`, an injective integer) and `stmt` to `stmt_id` (`sid`).
  - Mapping back: a `Datatype.Int.Set` filter that turns the core's base list into a `Base.Hptset.t`, and `Kernel_function.find_from_sid` for the post-domination closure (an unknown sid keeps the assume, the side that does not merge). The closure calls Frama-C's `Dominators.postdominates`, which is trusted.
  - The per-function table of logic-written bases: `Kernel_function.Make_Table`, a project state cleared with `Self.state`.
  - The assume-probe registry: a list of `(domain key, accessor to the sids of the active tainted assumes)` pairs, filled at load time by native `taint` and by domain plugins (`register_assume_probe`).
  - Marking: every function of the current Eva callstack (`Current_callstack.get`, `Callstack.to_kf_list`) is marked.
- **`domains/taint_domain.ml`.**
  - The `taint` / `taints` annotation interpreter reports the bases of the over-approximated zone it taints (`Memory_zone.get_bases over`).
  - At load time it registers its assume probe (the sids of each namespace's `assume_stmts`); `taint_domain.mli` is unchanged.
- **`engine/mem_exec.ml`.**
  - `store_computed_call` extends both the cache-key bases (before `expand_inputs_with_relations`) and the output bases with the logic-written bases. When those are `Top`, the call is not cached (`TooImprecise`).
  - A cache hit re-marks the callstack with the callee's logic-written bases. A callee whose annotation is not re-executed still marks its callers (reproducer `e34_nested_hit.c`).
- **`partitioning/partition.ml(i)`.** New: `Flow.join_all` joins every state of a flow under the empty key, keeping the loop-unrolling counters of the first state.
- **`partitioning/trace_partitioning.ml`.**
  - `join` joins all the states of the incoming flow of a vertex into one when the core decides `must_merge` for the vertex statement. It does this before the transfer of the statement and before the slevel and inclusion bookkeeping, which then joins the merged state with the state stored under the same key on earlier visits, as for any state.
  - The taint states are read through `Domain.get` on the key of every registered probe, so native `taint` and `verified-taint` are both seen. When no registered domain is part of the analysis, the hook is inert.
- **`dune`.** Eva links `frama-c.verified_engine_cores`, built from `src/verified_engine_cores/` (the extracted `taint_core_rocq.ml(i)` and `zarith_shim.ml`, copied byte for byte by `apply_engine_patch.sh`).

## Issue rows of `./verified-engine.patch` (`#48`)

Each row names the upstream functions the patch changes for one issue, as a reading of the patch's hunks finds them. `../../tools/ledger/ablation_tier2.py` locates an issue's hunks from these rows; a function the patch adds is marked new.

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) |
| :--- | :--- | :--- |
| `#48` | `plugins/eva/src/partitioning/trace_partitioning.ml` (`join`, new `taint_assumes`, `merge_at_closed_taint_scope`), `plugins/eva/src/partitioning/partition.ml` (new `Flow.join_all`), `plugins/eva/src/partitioning/partition.mli` (`Flow.join_all`), `plugins/eva/src/domains/taint_domain.ml` (`register_assume_probe` call), added `plugins/eva/src/utils/engine_taint_hooks.ml` (`must_merge`) | `Taint_core_rocq.api_partitions_must_merge` |
<!-- END GENERATED: hooks-1 -->

## Assumptions and limits stated plainly

1. **Cache-key side of #34 is not proved.** `mt_reuse_extended_sound` covers the output and frame side. The engine also adds the logic-written bases to the cache-key bases, which keeps a partial annotation such as `taint a[1]` sound when the caller's taint on the rest of `a` changes (`e34_partial_array.c`). Rocq does not model the match on the filtered input state.
   - The `taints` contract clause (with a body and without one, with and without `-eva-use-spec`) was probed natively and patched: `!\tainted(g)` after the second call is `Unknown` in all 8 runs and Mem_exec never reuses such a call, so #34 has no cache path through contract clauses to fix.
2. **Cross-trace soundness of #48 is an engine argument.**
   - What Rocq proves: merge only where a scope closes, merge there every time, and the merged transfer is sound for every pair the join relates.
   - What is argued, not proved: at the merge point the join relates a pair of executions that took different sides of the tainted test. This is the same invariant the non-partitioned analysis relies on, and the trace semantics of Eva are not modelled.
   - Arrival order: only the states that reach the statement on the same visit are joined. States stored on earlier visits under another key are not merged, for example earlier iterations of an unrolled loop, or visits where no scope closed. The argument is that the two sides of one tainted test reach their post-dominator on the same visit, because Eva iterates the weak topological order and finishes the branch components before the post-dominator. This argument is not proved.
   - The engine reproducers exercise it with an outer loop, a tainted loop condition, a tainted `break`, a tainted `continue`, a `//@ split`, a call or the return as post-dominator, and `-eva-partition-history 2` without slevel. Before choosing this design, 36 probe runs covered every #48 shape under no option, slevel, partition history, auto loop unrolling, and combinations. All 36 are `Unknown` with the patch, while native Frama-C reports `Valid` in 23 of them.
   - A first variant also joined all the states already stored at the vertex. It was equally sound on the reproducers and probes, but it merged unrolled loop iterations, which cost cvalue precision in 8 upstream tests instead of 5.
3. **Domain plugins opt in.**
   - Native `taint` registers itself.
   - The read-only Track 1 `verified-taint` plugin opts in through [`./verified-taint-overlay.patch`](./verified-taint-overlay.patch). This overlay adds 9 lines and is applied by [`./build_overlay_plugin.sh`](./build_overlay_plugin.sh) to a temporary copy of `eva_plugins/verified_taint/verified_taint.ml`, which itself is never edited.
   - The overlay adds two calls: its `taint` extension calls `Eva__Engine_taint_hooks.record_logic_written`, and its domain calls `register_assume_probe Domain.key` with the sids of the core state's `ts_assumes`.
   - These calls are unverified glue. The probe reads the core state directly; it does not convert it.
   - Without the overlay, the plugin keeps #34 and #48 on the patched engine. The report keeps this control as `patched_engine_plain`.
   - The overlay builds only against the patched engine, because it references `Eva__Engine_taint_hooks`.
4. **Precision.**
   - Merging at a closing statement drops the partitioning of the merged states, the same loss as without slevel.
   - A loop head that post-dominates a tainted test of the loop body closes that scope on each iteration, so the states reaching the head on one visit are merged there.
   - Functions whose callees run taint annotations have more cache-key bases, so Mem_exec hits less often there.
   - Analyses without a taint domain are unaffected: the logic-written set is empty and no registered probe's key is in the analysis.
5. **Mutable state.** The written-bases table is a Frama-C project state (`Kernel_function.Make_Table`), the same mechanism Mem_exec uses for its cache. The extracted core stays free of `Obj.magic`, `assert false`, `==` and mutable references (checked by `verify.sh` and the host tests). The assume-probe registry is a plain OCaml list reference, not a project state: it is filled once, when Eva and the domain plugins load, and never changes during an analysis.

6. **Every sid of a tainted assume resolves in the current AST.** `must_merge` looks each assume sid up with `Kernel_function.find_from_sid`. On `Not_found` it treats the statement as not post-dominating that assume, which is the side that does not merge, so a failed lookup would bring back the #48 behaviour for that assume. The taint states only hold sids of statements Eva has just interpreted in the same project, so the lookup does not fail in the runs above. A hardened variant would return `true` (merge) on `Not_found`, which is always sound.

## Scope

Only the 8 files of `plugins/eva/src` listed above change, plus the new directory `src/verified_engine_cores/`; `dropin-integration/tests/test_engine_dropin.py` checks the exact list. Every other file of Frama-C master `438c6df4c2` is unchanged. The patch shares no file, directory or library name with the Track 2 kernel patch ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch), which changes `src/kernel/` and adds `src/verified_cores/`); applying both to one tree is not exercised here.
