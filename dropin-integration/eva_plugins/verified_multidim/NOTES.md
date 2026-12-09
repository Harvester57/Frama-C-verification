# `verified-multidim` Adapter Notes

## (a) Verified Cores

- Stages: [`../../../multidim-verified/README.md`](../../../multidim-verified/README.md) (`Multidim_core`, `391` proved Rocq statements), [`../../../hptmap-verified/README.md`](../../../hptmap-verified/README.md) (`Hptmap_core` verified Patricia `ptree`/`pset` with parametric `*_hc` hooks), and [`../../../multidim-glue-verified/README.md`](../../../multidim-glue-verified/README.md) (`MultidimGlue_core`, `265` proved Rocq statements: `157` audited theorems + `108` lemmas, `0` `Admitted`, `0` custom axioms).
- Extracted module: `multidim_glue_rocq.ml` / `multidim_glue_rocq.mli` (self-contained, embedding `Multidim_core` types and operations; compiled read-only into `dropin_common.cmxs`).

## (b) Unverified Adapter Boundary

[`./verified_multidim.ml`](./verified_multidim.ml) provides:

1. Bijective `Base.t` / `compinfo` / `fieldinfo` interning into `Z.t`, `Cil_types.typ -> mtyp` translation, and struct/union `comp_env` construction (with bit offsets from `Cil.fieldBitsOffset`).
2. `Eva_ast.exp -> bexp` translation (preserving `AddrOf`/`StartOf`/`MinusPP` index subexpressions and signed/unsigned integer types for wraparound checks) and `Eva_ast.lval -> cloc` translation via `api_glue_cloc_of_lval_var` / `api_glue_cloc_of_lval_mem`.
3. Local weak hash-consing tables (`Weak.Make` + `Ephemeron.K1` lazy unique IDs and allocation-free `O(1)` node hashes for `pset`, `mem`, `cm_entry`, and `ptree`) wired into the verified `cm_hc` record with unconditional `(==)` `fast_eq` callbacks (soundness proved in Rocq under `cm_hc_spec`) and `O(1)` pointer/tag `State_Datatype.{equal,compare,hash}`.
4. `Eva.Domain.register` (`verified-multidim`, priority 7) and the `Abstractions.Hooks` join hook (with `O(1)` `equal_state` short-circuit) supplying `CVal` side oracles to `api_glue_cm_join_hc`.

All symbolic bound wraparound guards (`guard_no_wrap`), checked indexing (`add_index_checked`), referer tracking (`cm_state`), typed memory transfers, `array_partition`, `eva_domain_scope`, and Mem_exec overwrite invalidation execute inside the extracted Rocq core.

## (c) Defects Fixed and Known Boundaries

- Eliminates all 8 live soundness defects (`#24` union padding, `#25` struct copy referers, `#26` unsigned wrap in bound, `#27` unsigned wrap in increment, `#28` `eva_domain_scope` referers, `#29` pointer index range, `#30` `AddrOf` linearity, `#31` Mem_exec stale bounds) and both live crashes (`oracle_addrof_crash`, `partition_empty_crash`).
- `eva_domain_scope` accepts both `multidim` and `verified-multidim` domain names so unmodified source annotations work identically under both domains.
- On recursive calls (`recursion <> None`), `start_call` returns `api_glue_cm_top` soundly instead of calling `Self.abort`, enabling full 8-domain simultaneous execution on recursive C99 programs.
