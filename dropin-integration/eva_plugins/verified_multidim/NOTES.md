# `verified-multidim` Adapter Notes

## (a) Verified Cores

- Stages: [`../../../multidim-verified/README.md`](../../../multidim-verified/README.md) (`Multidim_core`, `391` proved Rocq statements), [`../../../hptmap-verified/README.md`](../../../hptmap-verified/README.md) (`Hptmap_core` verified Patricia `ptree`/`pset` with parametric `*_hc` hooks), and [`../../../multidim-glue-verified/README.md`](../../../multidim-glue-verified/README.md) (`MultidimGlue_core` + `MultidimGlueCexp`, `283` proved Rocq statements: `175` audited theorems including `18` closed theorems in `MultidimGlueCexp.v` + `108` lemmas, `0` `Admitted`, `0` custom axioms).
- Extracted module: `multidim_glue_rocq.ml` / `multidim_glue_rocq.mli` (self-contained, embedding `Multidim_core` types and operations; compiled read-only into `dropin_common.cmxs`).

## (b) Unverified Adapter Boundary (Shrunk: `998 -> 451` LoC, `-54.8%`)

[`./verified_multidim.ml`](./verified_multidim.ml) (`451` LoC) delegates base interning, `Ival` bounds conversion, and weak hash-consing (`Make_ptree_hc`, `Make_pset_cache`, `Make_weak_val`) to [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml), and delegates offset lowering, pure bit scaling, cell-location builders, extract/assume/assign/call/logic-assign/init dispatch to `MultidimGlueCexp.v` (`api_glue_cexp_*`):

1. `compinfo`/`fieldinfo` interning, `Cil_types.typ -> mtyp` translation, and struct/union `comp_env` construction.
2. Pure AST-to-`bexp`/`md_raw_offset` projection into `api_glue_cexp_cloc_of_var_raw` / `api_glue_cexp_cloc_of_mem_raw` / `api_glue_cexp_cloc_of_bases`.
3. `Eva.Domain.register` (`verified-multidim`, priority 7) and the `Abstractions.Hooks` join hook (with `O(1)` `equal_state` short-circuit) supplying `CVal` side oracles to `api_glue_cm_join_hc`.

All symbolic bound wraparound guards (`guard_no_wrap`), checked indexing (`add_index_checked`), referer tracking (`cm_state`), typed memory transfers, `array_partition`, `eva_domain_scope`, and Mem_exec overwrite invalidation execute inside the extracted Rocq core.

## (c) Defects Fixed and Known Boundaries

- Eliminates all 8 live soundness defects (`#24` union padding, `#25` struct copy referers, `#26` unsigned wrap in bound, `#27` unsigned wrap in increment, `#28` `eva_domain_scope` referers, `#29` pointer index range, `#30` `AddrOf` linearity, `#31` Mem_exec stale bounds) and both live crashes (`oracle_addrof_crash`, `partition_empty_crash`).
- `eva_domain_scope` accepts both `multidim` and `verified-multidim` domain names so unmodified source annotations work identically under both domains.
- On recursive calls (`recursion <> None`), `start_call` returns `api_glue_cm_top` soundly instead of calling `Self.abort`, enabling full 8-domain simultaneous execution on recursive C99 programs.
