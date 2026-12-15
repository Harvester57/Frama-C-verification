# Adapter Notes: `verified-gauges` (`Gauges_core`)

This file audits the thin, unverified OCaml adapter [`./verified_gauges.ml`](./verified_gauges.ml) (`424` lines) connecting Frama-C Eva to the Rocq-verified core [`../../../gauges-verified/rocq/extracted/gauges_core_rocq.ml`](../../../gauges-verified/rocq/extracted/gauges_core_rocq.ml) (see [`../../../gauges-verified/README.md`](../../../gauges-verified/README.md) and [`../../../gauges-verified/TCB_AUDIT.md`](../../../gauges-verified/TCB_AUDIT.md)) and the shared marshaling bridge [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml).

## (a) Boundary Table (Core vs. Adapter Glue)

| Responsibility | Computed by | Notes |
| :--- | :--- | :--- |
| Absorbing-top extended state (`gstate_ext = GSTop \| GSVal`), canonical `HptmapVerified` Patricia-tree maps (`ptree`) and sets (`pset`), parametric `fast_eq`/`intern` hooks (`gauges_hc_hooks`), checked lattice (`is_included`, `join`, `widen`, `narrow`) | `Gauges_core` (`api_gauges_ext_{top,empty}`, `api_mk_gauges_hc_hooks`, `api_gauges_{is_included,join,widen}_checked_hc`, `api_gauges_narrow_checked`, `GaugesTypes.v`, `GaugesBounds.v`, `GaugesLattice.v`, `GaugesCexp.v`) | Domain state is directly `C.gstate_ext`; `GSTop` absorbs mismatched loop stacks soundly instead of native `assert false` / `MessyJoin`; `wf_gauges_hc_hooks` proves `(==)` subtree short-circuits and hash-cons interning sound |
| Checked loop-stack nesting & non-natural duplicate loop re-entry guard (`enter_loop`, `inc`, `leave_loop`) | `Gauges_core` (`api_gauges_enter_loop_checked`, `api_gauges_{inc,leave_loop}_checked_hc`, `GaugesCexp.v`) | `api_gauges_enter_loop_checked` detects duplicate `loop_id`, falls back soundly to `GSTop` preserving `NoDup`, and returns a `bool` flag for the adapter's `Self.warning ~once:true` |
| `Base.Variable _` (weak/malloc) rejection | `Gauges_core` (`api_gauges_gv_make_checked`, `GaugesCexp.v`) | Rejects variable-validity bases inside Rocq |
| C-expression lowering (`gauge_cexp -> gexp` preserving `gexp_wf` on `GCNeg` and `GCPlusPI`/`GCMinusPI`), `fits_in_type` overflow/pointer-narrowing guards (`#18`, `#19`), assignment, variable evaluation, backward loop-counter reduction, call argument binding, base & `pset` invalidation | `Gauges_core` (`api_gauges_translate_cexp`, `api_gauges_assign_cexp_hc`, `api_gauges_{eval_var,assume}_checked`, `api_gauges_{start_call,kill_bases,kill_pset}_checked_hc`, `api_gauges_top_preserve_loops`) | Never calls any of the six unverified `*_upstream` variants; `overwrite` skips disjoint Patricia subtrees in `O(1)` via `api_gauges_kill_pset_checked_hc` |
| Weak hash-consing (`Weak.Make` + lazy `Ephemeron.K1` tags + allocation-free bounded leaf-sampling `sample_hash`) for `map_val`/`map_coeffs`/`pset`, project-scoped `PsetMemo` (`Make_project_ephemeron_cache`), `O(1 + loop_depth)` tag `equal`/`compare`/`hash`, `rehash = intern_state` | Adapter (`./verified_gauges.ml`) | Passes unconditional `(==)` as Rocq-verified `fast_eq` (`wf_gauges_hc_hooks`); `rehash = intern_state` restores canonical weak sharing on `Project.load` (verified in [`../test_multiproject.ml`](../test_multiproject.ml)) |
| Project-scoped bijective base-id interning (`State_builder` `Bij_tbl`/`Bij_rev`/`Bij_counter`: `Base.null -> 0`, others `>= 1`), `Ival.t` <-> `int_bounds` (with pure-float guard & singleton `modu = 0` normalization), `ptr_elem_bytes`, helper combinators | Shared [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) | Audited once and tested on 1,211 live Frama-C 35.0~~dev cases in [`../test_dropin_bridge.ml`](../test_dropin_bridge.ml) |
| Tracked-variable & exact-location predicates (`IntraproceduralNonReferenced`), thin `Eva_ast.exp -> C.gauge_cexp` projection, valuation fold, Mem_exec hooks, Eva registration | Adapter (`./verified_gauges.ml`) | Zero `Obj.magic`, zero `assert false`, zero compiler warnings under `-w +a-4-9-40-41-42-44-45-70 -warn-error +a-4-9-40-41-42-44-45-70` |

## (b) Live Defects Eliminated

Replayed against Frama-C 35.0~~dev (`5/5` cases pass, `0` control regressions, `0` crashes):

1. **[#18](https://github.com/Harvester57/Frama-C-verification/issues/18) (`bug_gauges_pointer_narrow_cast`, soundness, `gauges_domain.ml:1031-1051`):** `api_gauges_assign_cexp_hc` / `fits_in_type` drops a pointer gauge when cast to a narrower integer type.
2. **[#19](https://github.com/Harvester57/Frama-C-verification/issues/19) (`bug_gauges_absolute_pointer_wrap`, soundness w.r.t. Eva's wrapping absolute-address semantics under `-warn-unsigned-overflow`, outside ISO C; `gauges_domain.ml:1035-1039`):** `Gauges_core` does not skip range checks for `GTPtr` under `-warn-unsigned-overflow`, preventing unsound bottom/dead-code collapse on wrapping absolute pointer arithmetic.

## (c) Documented Sound Precision Losses

- **Mismatched loop stacks on `join`/`widen`:** `api_gauges_join_checked_hc`/`api_gauges_widen_checked_hc` return absorbing `GSTop` (sound; native raises `MessyJoin` or drops to `empty`).
- **Variable-validity (`Base.Variable _`) bases:** rejected by `api_gauges_gv_make_checked`, matching native `sanitize_v`.
- **Non-natural duplicate loop entry:** `api_gauges_enter_loop_checked` falls back to `GSTop` to preserve `NoDup (map fst gs_loops)`.
- **Call mode:** only the shipped `IntraproceduralNonReferenced` mode is implemented (non-global, non-address-taken scalars).

## (d) Results not computed by the core

The wiring audit (`tools/ledger/wiring_audit.ml`) follows every result of a value of the adapter back to a call of the extracted core, through named converters. The values below have at least one result that it does not follow to the core; each is listed with what that result is.

- `pset_of_hptset`, `gval_of_v`: input converters from Frama-C's base sets and values (memoised; a value that is not a single base gives `None`).
- `pp_state`: printer.
- `is_included` answers true without calling the core when the two states are equal (`a == b`): inclusion is reflexive.
- The equality callbacks the adapter passes to the core (`( == )` in the hash-consing hooks and in the `*_fast` operations) are assumed to imply structural equality at run time; the theorems of the `*_fast` operations take `forall a b, eq a b = true -> a = b` as a premise.
