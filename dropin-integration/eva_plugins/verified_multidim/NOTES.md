# `verified-multidim` Adapter Notes

## (a) Verified Cores

- Stages: [`../../../multidim-verified/README.md`](../../../multidim-verified/README.md) (`Multidim_core`, `391` proved Rocq statements), [`../../../hptmap-verified/README.md`](../../../hptmap-verified/README.md) (`Hptmap_core` verified Patricia `ptree`/`pset` with parametric `*_hc` hooks), and [`../../../multidim-glue-verified/README.md`](../../../multidim-glue-verified/README.md) (`MultidimGlue_core` + `MultidimGlueCexp`, `283` proved Rocq statements: `175` audited theorems including `18` closed theorems in `MultidimGlueCexp.v` + `108` lemmas, `0` `Admitted`, `0` custom axioms).
- Extracted module: `multidim_glue_rocq.ml` / `multidim_glue_rocq.mli` (self-contained, embedding `Multidim_core` types and operations; compiled read-only into `dropin_common.cmxs`).

## (b) Unverified Adapter Boundary (Shrunk: `998 -> 474` LoC, `-52.5%`)

[`./verified_multidim.ml`](./verified_multidim.ml) (`467` LoC) delegates project-scoped base interning (`Bij_tbl`/`Bij_rev`/`Bij_counter`), `Ival` bounds conversion, `State_builder` helpers (`Make_project_interner`, `Make_project_int_tbl`), and weak hash-consing (`Make_ptree_hc`, project-scoped `Make_pset_cache`, `Make_weak_val`) to [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml), and delegates offset lowering, pure bit scaling, cell-location builders, extract/assume/assign/call/logic-assign/init dispatch to `MultidimGlueCexp.v` (`api_glue_cexp_*`):

1. Project-scoped `State_builder` `compinfo`/`fieldinfo` interning (`Fid_intern`, `Comp_env_tbl`, `Comp_keys_tbl`, `Comp_env_cache`, `Bid_mtyp_tbl`, all `dependencies = [ Ast.self ]` and monotonic), `Cil_types.typ -> mtyp` translation, and struct/union `comp_env` construction.
2. Pure AST-to-`bexp`/`md_raw_offset` projection into `api_glue_cexp_cloc_of_var_raw` / `api_glue_cexp_cloc_of_mem_raw` / `api_glue_cexp_cloc_of_bases`.
3. `Eva.Domain.register` (`verified-multidim`, priority 7, with `copy = Datatype.identity` and `rehash = rehash_state` re-interning `cm_map`/`cm_tracked` on `Project.load`; verified in [`../test_multiproject.ml`](../test_multiproject.ml)) and the `Abstractions.Hooks` join hook (with `O(1)` `equal_state` short-circuit) supplying `CVal` side oracles to `api_glue_cm_join_hc`.

All symbolic bound wraparound guards (`guard_no_wrap`), checked indexing (`add_index_checked`), referer tracking (`cm_state`), typed memory transfers, `array_partition`, `eva_domain_scope`, and Mem_exec overwrite invalidation execute inside the extracted Rocq core.

## (c) Defects Fixed and Known Boundaries

- Eliminates all 8 live soundness defects (`#24` union padding, `#25` struct copy referers, `#26` unsigned wrap in bound, `#27` unsigned wrap in increment, `#28` `eva_domain_scope` referers, `#29` pointer index range, `#30` `AddrOf` linearity, `#31` Mem_exec stale bounds) and both live crashes (`oracle_addrof_crash`, `partition_empty_crash`).
- `eva_domain_scope` accepts both `multidim` and `verified-multidim` domain names so unmodified source annotations work identically under both domains.
- On recursive calls (`recursion <> None`), `start_call` returns `api_glue_cm_top` soundly instead of calling `Self.abort`, enabling full 8-domain simultaneous execution on recursive C99 programs.

## (d) Results not computed by the core

The wiring audit (`tools/ledger/wiring_audit.ml`) follows every result of a value of the adapter back to a call of the extracted core, through named converters. The values below have at least one result that it does not follow to the core; each is listed with what that result is.

- `pretty_state`: printer.
- `assume_valuation` (used by `update` and `assume`): fold over Eva's valuation; an entry that is not a reduced scalar lvalue leaves the state unchanged.
- `assigned_to_core`: input converter from Eva's assigned value to the core's destination.
- `assign`: an lvalue of size zero leaves the state unchanged.
- `interpret_acsl_extension`: extensions other than `array_partition` and `eva_domain_scope` for this domain leave the state unchanged.
- The `Abstractions.Hooks.register` hook at the end of the file returns Frama-C's abstraction unchanged when the cvalue or the domain is absent.
- `is_included` answers true without calling the core when the two states are equal (`equal_state a b`): inclusion is reflexive.
- The equality callbacks the adapter passes to the core (`( == )` in the hash-consing hooks and in the `*_fast` operations) are assumed to imply structural equality at run time; the theorems of the `*_fast` operations take `forall a b, eq a b = true -> a = b` as a premise.
