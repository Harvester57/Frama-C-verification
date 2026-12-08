# Adapter Notes: `verified-octagon` (`Octagons_core`)

This file audits the unverified OCaml adapter [`./verified_octagon.ml`](./verified_octagon.ml) connecting Frama-C Eva to the Rocq-verified core [`../../../octagons-verified/rocq/extracted/octagons_core_rocq.ml`](../../../octagons-verified/rocq/extracted/octagons_core_rocq.ml) (see [`../../../octagons-verified/README.md`](../../../octagons-verified/README.md) and [`../../../octagons-verified/TCB_AUDIT.md`](../../../octagons-verified/TCB_AUDIT.md)).

## (a) Boundary Table (Core vs. Adapter Glue)

| Responsibility | Computed by | Notes |
| :--- | :--- | :--- |
| Scalar `oct_val` arithmetic/lattice, relational `diamond` arithmetic/lattice, sparse octagon state, transitive saturation (`saturate = true`), non-relational interval inference (`infer_itvs = true`) | `Octagons_core` (`api_ov_*`, `api_diamond_*`, `api_oct_top`, `api_oct_find`, `api_itv_find`, `api_rel_find`, `api_oct_related_diamonds`, `api_oct_set_interval`, `api_oct_set_deps`, `api_oct_add`, `api_oct_add_diamond`) | All lattice laws (`is_included`, `join`, `widen`, `narrow`) and relational saturation are proved sound in Rocq (`0` `Admitted`, `0` custom axioms) |
| Lattice (`is_included`, `join`, `widen`, `narrow`), invalidation (`forget_var`, `kill_zones`), comparison evaluation (`api_oct_eval_cmp`), assignment transfers (`api_oct_assign_self_shift`, `api_oct_assign_unknown`) | `Octagons_core` (`api_oct_is_included`, `api_oct_join`, `api_oct_widen`, `api_oct_narrow`, `api_oct_forget_var`, `api_oct_kill_zones`, `api_oct_eval_cmp`, `api_oct_assign_self_shift`, `api_oct_assign_unknown`) | Widening passes `Ival.Widen_Hints.default_widen_hints` to `api_oct_widen` |
| Variable interning (`OVar`, `OInt`, `OStartOf`, `OLval`) | Adapter (`Eva_ast.Lval.Hashtbl` + reverse table) | Bijective deterministic mapping into `C.var_id` (`Z.t`); avoids `HCE` and `Option.get` |
| `Ival.t` <-> `C.oct_val` conversion | Adapter (`oct_val_of_ival`, `ival_of_oct_val`) | Singletons use `api_ov_singleton_int` (avoiding Frama-C's `modu = 0` on singletons); floats use `FItv` / `FNaN` |
| Expression rewriting into `+/- (X +/- Y - c)`, overflow/downcast guards, `MinusPP` byte scaling, `overflow_alarms` | Adapter (`rewrite`, `rewrite_binop`, `make_octagons`, `evaluate_through_octagons`) | Fixes `bug_octagon_minuspp_unscaled` by scaling `MinusPP` by `Cil.bytesSizeOf (Ast_types.C.direct_pointed e1.typ)` and fixes `bug_octagon_eval_ne_missing` by evaluating `Ne` through the core |
| Bit-level dependency tracking (`vdeps : (var_id * Deps.t) list`) and `modified : Memory_zone.t` | Adapter (`State`, `kill`, `assign_variable`, `relate`, `filter`, `reuse`, `overwrite`) | Mirrors native `Deps` + `modified` while synchronizing coarse base-id deps into `core` via `api_oct_set_deps` / `api_oct_kill_zones`. Checks `Memory_zone.intersects data indirect` **before** `api_oct_assign_self_shift` (`bug_octagon_self_indirect_sub_delta`) |
| `Datatype` comparison and hashing | Adapter (`cmp_ostate`, `hash_ostate`) | Explicit structural comparison using `Z.compare`, `Int64.bits_of_float`, `Memory_zone.compare`, and `Deps.compare` (zero polymorphic `Stdlib.compare`/`Hashtbl.hash`) |
| Optional physical-equality fast path (`DROPIN_FAST_PATH=1`) | Adapter (`is_included`, `join`) | Guarded strictly by `fast_path`; zero other `==`, zero `Obj.magic`, zero `assert false` |

## (b) Live Defects Eliminated

1. **[#9](https://github.com/Harvester57/Frama-C-verification/issues/9) (`bug_octagon_self_indirect_sub_delta`, soundness, `octagons.ml:1745-1755`):** `assign_variable` checks `Memory_zone.intersects lvalue_deps.data lvalue_deps.indirect` *before* attempting `api_oct_assign_self_shift` or storing an interval/relation, calling `api_oct_assign_unknown` when an assignment modifies its own indirect index (`a[a[0]] = a[a[0]] + 1`).
2. **[#10](https://github.com/Harvester57/Frama-C-verification/issues/10) (`bug_octagon_minuspp_unscaled`, soundness, `octagons.ml:446-449`):** `make_octagons` scales `MinusPP` element differences by `Cil.bytesSizeOf (Ast_types.C.direct_pointed e1.typ)` before adding byte-offset octagons (preventing unsound dead-code collapse on `p - q == 1` for `int *`).
3. **[#32](https://github.com/Harvester57/Frama-C-verification/issues/32) (`bug_octagons_recursive_finalize_modified`, soundness, `octagons.ml:1828-1830`):** `finalize_call` reverts recursive copy bases (`recursion.substitution`) in `post.modified` back to the caller's original variables before killing `pre`, preventing stale caller octagon relations across recursive pointer writes.
4. **`bug_octagon_eval_ne_missing` (precision, `octagons.ml:520-529`):** `evaluate_through_octagons` handles `Eva_ast.Ne` via `api_oct_eval_cmp` / `api_ov_narrow`, proving `x != y` when `y = x + 1`.

## (c) Documented Sound Precision Losses

- **Self-indirect assignment:** `a[a[0]] = a[a[0]] + 1` forgets all relations and intervals on `a[a[0]]` (required for soundness on `bug_octagon_self_indirect_sub_delta`).
- **Unrepresentable `sizeof` on `MinusPP`:** if `Cil.bytesSizeOf` raises `SizeOfError`, `make_octagons` drops the constraint soundly (`[]`).
- **Mem_exec conflicting reuse:** if `api_oct_add_diamond` returns `OBot` during interprocedural `reuse`, the conflicting relation is skipped with a warning, matching upstream `octagons.ml:1908-1914`.
