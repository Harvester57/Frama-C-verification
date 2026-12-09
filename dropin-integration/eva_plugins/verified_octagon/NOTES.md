# Adapter Notes: `verified-octagon` (`Octagons_core`)

This file audits the thin, unverified OCaml adapter [`./verified_octagon.ml`](./verified_octagon.ml) (`409` lines, shrunk from `1,309` lines) connecting Frama-C Eva to the Rocq-verified core [`../../../octagons-verified/rocq/extracted/octagons_core_rocq.ml`](../../../octagons-verified/rocq/extracted/octagons_core_rocq.ml) (see [`../../../octagons-verified/README.md`](../../../octagons-verified/README.md) and [`../../../octagons-verified/TCB_AUDIT.md`](../../../octagons-verified/TCB_AUDIT.md)) and the shared marshaling bridge [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml).

## (a) Boundary Table (Core vs. Adapter Glue)

| Responsibility | Computed by | Notes |
| :--- | :--- | :--- |
| Scalar `oct_val` arithmetic/lattice, relational `diamond` arithmetic/lattice, sparse octagon state, transitive saturation (`saturate = true`), non-relational interval inference (`infer_itvs = true`) | `Octagons_core` (`api_ov_*`, `api_diamond_*`, `api_oct_*`) | All lattice laws and relational saturation proved sound in Rocq (`0` `Admitted`, `0` custom axioms) |
| Extended state (`oct_ext_state`: `oes_core`, bit-level `oes_modified`, `oes_vdeps`), extended lattice (`is_included`, `join`, `widen`, `narrow`), invalidation (`kill_mzone`, `kill_varinfos`, `remove_var`) | `Octagons_core` (`api_oct_ext_*`, `api_omz_*`, `OctCexp.v`) | Domain state is directly `C.oct_ext_state`; bit-level dependency tracking and modified zone management live in Rocq |
| C-expression rewriting into `+/- (X +/- Y - c)`, overflow/downcast guards, `MinusPP` byte scaling (`#10`), `PlusPI`/`MinusPI` right-linearization and `sz = 1` guards, `Ne` evaluation | `Octagons_core` (`api_oct_rewrite_exp`, `api_oct_rewrite_binop`, `api_oct_make_octagons`, `api_oct_eval_cexp`, `OctCexp.v`) | Formally proved sound over `oct_cexp` and linked to CompCert `3.18` `Int`/`Int64` in `OctCompCertBridge.v` |
| Assignment with `#9` `data`/`indirect` overlap guard, `vdeps` invalidation, and `modified` zone update | `Octagons_core` (`api_oct_assign_cexp`, `OctCexp.v`) | Checks `omz_intersects lhs_data lhs_indirect` before `oct_assign_self_shift` inside Rocq |
| Recursive call copy-base reversion (`#32`) and caller invalidation | `Octagons_core` (`api_oct_finalize_recursive`, `OctCexp.v`) | Reverts recursive copy-base zones in `post.oes_modified` inside Rocq |
| `Ival.t` / `Fval.t` / `Memory_zone.t` marshaling, `overflow_alarms`, structural comparison/hashing | Shared [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) | Audited once and tested on 1,175 live Frama-C 35.0~~dev cases in [`../test_dropin_bridge.ml`](../test_dropin_bridge.ml) |
| Variable interning (`OVar`, `OInt`, `OStartOf`, `OLval`), thin `Eva_ast.exp -> C.oct_cexp` projection, `reduce_further`, Mem_exec `relate`/`filter`/`reuse`, Eva registration | Adapter (`./verified_octagon.ml`) | Thin projection and Eva boilerplate only; zero `Obj.magic`, zero `assert false`, `==` guarded strictly by `fast_path` |

## (b) Live Defects Eliminated

1. **[#9](https://github.com/Harvester57/Frama-C-verification/issues/9) (`bug_octagon_self_indirect_sub_delta`, soundness, `octagons.ml:1745-1755`):** `api_oct_assign_cexp` checks `omz_intersects lhs_data lhs_indirect` in Rocq *before* calling `oct_assign_self_shift` or storing an interval/relation, calling `oct_assign_unknown` when an assignment modifies its own indirect index (`a[a[0]] = a[a[0]] + 1`).
2. **[#10](https://github.com/Harvester57/Frama-C-verification/issues/10) (`bug_octagon_minuspp_unscaled`, soundness, `octagons.ml:446-449`):** `api_oct_make_octagons` scales `OBMinusPP` element differences by `elem_size` (`api_ov_scale_int`) inside Rocq before emitting byte-offset octagon constraints.
3. **[#32](https://github.com/Harvester57/Frama-C-verification/issues/32) (`bug_octagons_recursive_finalize_modified`, soundness, `octagons.ml:1828-1830`):** `api_oct_finalize_recursive` reverts recursive copy bases in `post.oes_modified` back to caller original zones inside Rocq before killing `pre`.
4. **`bug_octagon_eval_ne_missing` (precision, `octagons.ml:520-529`):** `api_oct_eval_cexp` handles `OBCmp RNe` inside Rocq, proving `x != y` when `y = x + 1`.

## (c) Documented Sound Precision Losses

- **Self-indirect assignment:** `a[a[0]] = a[a[0]] + 1` forgets all relations and intervals on `a[a[0]]` (required for soundness on `bug_octagon_self_indirect_sub_delta`).
- **Unrepresentable `sizeof` on `MinusPP` or non-unit `PlusPI`/`MinusPI`:** `api_oct_make_octagons` drops the constraint soundly (`[]`).
- **Mem_exec conflicting reuse:** if `api_oct_add_diamond` returns `OBot` during interprocedural `reuse`, the conflicting relation is skipped with a warning, matching upstream `octagons.ml:1908-1914`.
