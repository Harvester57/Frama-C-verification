# Adapter Notes: `verified-octagon` (`Octagons_core`)

This file audits the thin, unverified OCaml adapter [`./verified_octagon.ml`](./verified_octagon.ml) (`449` lines, under the `< 450` LoC budget) connecting Frama-C Eva to the Rocq-verified, `HptmapVerified`-backed core [`../../../octagons-verified/rocq/extracted/octagons_core_rocq.ml`](../../../octagons-verified/rocq/extracted/octagons_core_rocq.ml) (see [`../../../octagons-verified/README.md`](../../../octagons-verified/README.md) and [`../../../octagons-verified/TCB_AUDIT.md`](../../../octagons-verified/TCB_AUDIT.md)) and the shared marshaling bridge [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml).

## (a) Boundary Table (Core vs. Adapter Glue)

| Responsibility | Computed by | Notes |
| :--- | :--- | :--- |
| Scalar `oct_val` arithmetic/lattice, relational `diamond` arithmetic/lattice, Patricia-backed sparse octagon state (`HptmapVerified.ptree` / `pset`), transitive saturation (`saturate = true`), non-relational interval inference (`infer_itvs = true`), parametric `*_hc` `O(1)` subtree skipping | `Octagons_core` (`api_ov_*`, `api_diamond_*`, `api_oct_*`, `api_oct_*_hc`) | All lattice laws, saturation, and `wf_oct_hc_hooks` parametric `*_hc` soundness proved in Rocq (`299` theorems, `211` lemmas, `0` `Admitted`, `0` custom axioms) |
| Extended state (`oct_ext_state`: `oes_core`, Patricia bit-level `oes_modified`, `oes_vdeps`, incremental reverse dependency index `oes_rev` / `oes_top_deps`), `O(diff)` lattice (`is_included_hc`, `join_hc`, `widen_hc`, `narrow_hc`), invalidation (`kill_mzone_hc`, `kill_varinfos_hc`, `remove_var_hc`), Mem_exec helpers (`relate_bases_hc`, `filter_bases_hc`, `reuse_hc`) | `Octagons_core` (`api_oct_ext_*_hc`, `api_omz_*_hc`, `OctCexp.v`) | Domain state is directly `C.oct_ext_state`; bit-level dependency tracking, reverse index, and `O(1)` subtree skipping live in Rocq (`wf_oct_hc_hooks`) |
| C-expression rewriting into `+/- (X +/- Y - c)`, overflow/downcast guards, `MinusPP` byte scaling (`#10`), `PlusPI`/`MinusPI` right-linearization and `sz = 1` guards, `Ne` evaluation | `Octagons_core` (`api_oct_rewrite_exp`, `api_oct_rewrite_binop`, `api_oct_make_octagons`, `api_oct_eval_cexp`, `OctCexp.v`) | Formally proved sound over `oct_cexp` and linked to CompCert `3.18` `Int`/`Int64` in `OctCompCertBridge.v` |
| Assignment with `#9` `data`/`indirect` overlap guard, `vdeps` invalidation, in-place interval update, and `modified` zone update | `Octagons_core` (`api_oct_assign_cexp_hc`, `OctCexp.v`) | Checks `omz_intersects_hc hc lhs_data lhs_indirect` before `oct_assign_self_shift_hc` inside Rocq |
| Recursive call copy-base reversion (`#32`) and caller invalidation | `Octagons_core` (`api_oct_finalize_recursive_hc`, `OctCexp.v`) | Reverts recursive copy-base zones in `post.oes_modified` inside Rocq |
| `Ival.t` / `Fval.t` / `Memory_zone.t` marshaling, `overflow_alarms`, hash/comparison combinators, project-scoped `State_builder` helpers | Shared [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) | Audited once and tested on 1,211 live Frama-C 35.0~~dev cases in [`../test_dropin_bridge.ml`](../test_dropin_bridge.ml) |
| Weak hash-consing (`Make_ptree_hc`: `Weak.Make` + allocation-free bounded leaf-sampling hash + lazy `Ephemeron.K1` tags + `intern_rec` for `rehash_state`), project-scoped `ZoneMemo`/`PsetMemo` (`Make_project_ephemeron_cache`), project-scoped `Lval_id`/`Var_rev` (`Make_project_interner`/`Make_project_int_tbl`), `O(1)` `eq_state`/`cmp_state`/`hash_state`, thin `Eva_ast.exp -> C.oct_cexp` projection, `reduce_further`, Eva registration | Adapter (`./verified_octagon.ml`) | Passes unconditional Rocq-verified `( == )` as `fast_eq` via `api_mk_oct_hc_hooks`; `State` sets `copy = Datatype.identity` and `rehash = rehash_state` (verified in [`../test_multiproject.ml`](../test_multiproject.ml)); zero `Obj.magic`, zero `assert false`, zero compiler warnings |

## (b) Live Defects Eliminated

1. **[#9](https://github.com/Harvester57/Frama-C-verification/issues/9) (`bug_octagon_self_indirect_sub_delta`, soundness, `octagons.ml:1745-1755`):** `api_oct_assign_cexp_hc` checks `omz_intersects_hc hc lhs_data lhs_indirect` in Rocq *before* calling `oct_assign_self_shift_hc` or storing an interval/relation, removing `lhs_var` when an assignment modifies its own indirect index (`a[a[0]] = a[a[0]] + 1`).
2. **[#10](https://github.com/Harvester57/Frama-C-verification/issues/10) (`bug_octagon_minuspp_unscaled`, soundness, `octagons.ml:446-449`):** `api_oct_make_octagons` scales `OBMinusPP` element differences by `elem_size` (`api_ov_scale_int`) inside Rocq before emitting byte-offset octagon constraints.
3. **[#32](https://github.com/Harvester57/Frama-C-verification/issues/32) (`bug_octagons_recursive_finalize_modified`, soundness, `octagons.ml:1828-1830`):** `api_oct_finalize_recursive_hc` reverts recursive copy bases in `post.oes_modified` back to caller original zones inside Rocq before killing `pre`.
4. **`bug_octagon_eval_ne_missing` (precision, `octagons.ml:520-529`):** `api_oct_eval_cexp` handles `OBCmp RNe` inside Rocq, proving `x != y` when `y = x + 1`.

## (c) Stage C `HptmapVerified` Performance Spot Check (Offline OSCS A/B)

Measured offline (`--network=none`) inside `framac-realworld-corpus:local` (Frama-C `35.0~~dev`, interleaved native `octagon` vs. `verified-octagon,-octagon`):

| Target | Runs | Alarms (Native / Verified) | `-report-csv` Symdiff | Wall Ratio (Median) | Peak RSS Ratio | Major Words Ratio | Top Heap Ratio |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `oscs_papabench` (`-eva-precision 1`) | 3 | `55` / `55` | `0` | `1.1608x` (`8.53s` / `7.35s`) | `1.0217x` (`261.8 MB` / `256.2 MB`) | `1.0325x` (`44.20M` / `42.81M`) | `1.0191x` |
| `oscs_libspng` (`-eva-precision 5`, `-eva-plevel 256`) | 2 | `147` / `147` | `0` | `2.6772x` (`109.60s` / `40.94s`) | `1.1300x` (`323.5 MB` / `286.2 MB`) | `1.4303x` (`203.52M` / `142.29M`) | `1.1665x` |

## (d) Documented Sound Precision Losses

- **Self-indirect assignment:** `a[a[0]] = a[a[0]] + 1` forgets all relations and intervals on `a[a[0]]` (required for soundness on `bug_octagon_self_indirect_sub_delta`).
- **Unrepresentable `sizeof` on `MinusPP` or non-unit `PlusPI`/`MinusPI`:** `api_oct_make_octagons` drops the constraint soundly (`[]`).
- **Mem_exec conflicting reuse:** if `api_oct_add_diamond_hc` returns `OBot` during interprocedural `reuse`, the conflicting relation is skipped with a warning, matching upstream `octagons.ml:1908-1914`.

## (e) Results not computed by the core

The wiring audit (`tools/ledger/wiring_audit.ml`) follows every result of a value of the adapter back to a call of the extracted core, through named converters. The values below have at least one result that it does not follow to the core; each is listed with what that result is.

- `oct_val_of_ival`, `mzone_of`, `pset_of_bases`, `offset_to_coeff`, `proj_cexp`: input converters and builders from Eva's values, zones, base sets, offsets and expressions (some memoised).
- `base_set_of_core`: output converter; the core's `None` (every base) becomes `Base.SetLattice.top`.
- `pp_state`: printer.
- `extract_expr`, `reduce_further`: queries; with an empty octagon set or an expression the core does not model they return top or no reduction.
- `update`: fold over Eva's valuation; an entry that is not a reduced integer lvalue leaves the state unchanged.
- `is_included` answers true without calling the core when the two states are equal (`eq_state a b`): inclusion is reflexive.
- The equality callbacks the adapter passes to the core (`( == )` in the hash-consing hooks and in the `*_fast` operations) are assumed to imply structural equality at run time; the theorems of the `*_fast` operations take `forall a b, eq a b = true -> a = b` as a premise.
