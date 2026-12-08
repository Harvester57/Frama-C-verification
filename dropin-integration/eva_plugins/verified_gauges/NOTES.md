# Adapter Notes: `verified-gauges` (`Gauges_core`)

This file audits the unverified OCaml adapter [`./verified_gauges.ml`](./verified_gauges.ml) connecting Frama-C Eva to the Rocq-verified core [`../../../gauges-verified/rocq/extracted/gauges_core_rocq.ml`](../../../gauges-verified/rocq/extracted/gauges_core_rocq.ml) (see [`../../../gauges-verified/README.md`](../../../gauges-verified/README.md) and [`../../../gauges-verified/TCB_AUDIT.md`](../../../gauges-verified/TCB_AUDIT.md)).

## (a) Boundary Table (Core vs. Adapter Glue)

| Responsibility | Computed by | Notes |
| :--- | :--- | :--- |
| Value lattice (`is_included`, `join`, `widen`, `narrow`), loop lifecycle (`enter_loop`, `inc`, `leave_loop`) | `Gauges_core` (`api_is_included`, `api_join`, `api_widen`, `api_narrow`, `api_enter_loop`, `api_inc`, `api_leave_loop`) | Absorbing `GTop` wrapper absorbs `None` fallbacks (mismatched loop stacks / empty loop stack) instead of native `assert false` / `MessyJoin` |
| Expression translation, overflow/cast guards (`fits_in_type`), assignment transfer, variable evaluation, backward loop-counter reduction, call argument binding, base invalidation | `Gauges_core` (`api_assign`, `api_eval_var`, `api_assume`, `api_start_call`, `api_kill_bases`, `api_top`) | Never calls any of the six unverified `*_upstream` variants |
| Base-id interning (`bid` / `base_of_bid`) | Adapter (`Base.Hashtbl` bijection) | Maps `Base.null` to `0` (`base_null0`) and every other base to a unique positive integer (`>= 1`), avoiding `Base.id` collisions across `Var`/`CLogic_Var`/`Absolute` |
| `Ival.t` / `Cvalue.V.t` conversions | Adapter (`itv_of_ival`, `gval_of_v`, `v_of_gval`) | Normalizes Frama-C singleton `modu = 0` to `rem = 0, modu = 1`; rejects floats (except zero) and `Base.Variable _` (weak/malloc) bases |
| Tracked-variable & exact-location predicates (`tracked_variable`, `loc_to_base`) | Adapter (mirrors native `IntraproceduralNonReferenced` mode) | Non-global, non-address-taken, non-volatile integral or pointer variables at offset `0` with full size and matching C type |
| AST to `gexp` lowering (`gexp_of_exp`) | Adapter | Preserves `gexp_wf` (`GENeg` carries `e1.typ`; `GPlusPI`/`GMinusPI` pass `Cil.bytesSizeOf` or fall back to `GELeaf`) |
| `update` / `assume` / `assign` valuation fold | Adapter | Folds `valuation.Abstract_domain.fold` over `Created`/`Reduced` initialized non-escaping `Lval` entries and delegates each reduction to `C.api_assume` |
| `Datatype` canonicalization (`canon_gstate`, `cmp_state`, `hash_state`) | Adapter | First-binding-wins deduplication sorted by `Z.compare` (retaining explicit `gb_zero` entries); explicit structural comparison and hashing with zero polymorphic `Stdlib.compare`/`Hashtbl.hash` |
| Non-natural loop re-entry guard (`enter_loop`) | Adapter | Detects duplicate `stmt.sid` in `gs_loops` and falls back soundly to `GTop`, preserving `GaugesLattice`'s `NoDup` precondition |
| Mem_exec hooks (`relate`, `overwrite`, `filter`/`reuse`/`project`) | Adapter (`Domain_builder.Complete` defaults + `relate = empty`, `overwrite = kill_base_list`) | Sound in `IntraproceduralNonReferenced` mode because `start_call` starts from `api_start_call` (arguments only) and `finalize_call` restores `pre` |
| Optional physical-equality fast path (`DROPIN_FAST_PATH=1`) | Adapter (`is_included`, `join`) | Guarded strictly by `fast_path`; zero other `==`, zero `Obj.magic`, zero `assert false` |

## (b) Live Defects Eliminated

1. **`bug_gauges_pointer_narrow_cast`** (soundness, `gauges_domain.ml:1031-1051`): `Gauges_core`'s `api_assign` / `fits_in_type` drops a pointer gauge when cast to a narrower integer type instead of keeping the pointer gauge across narrowing casts.
2. **`bug_gauges_absolute_pointer_wrap`** (soundness w.r.t. Eva's wrapping absolute-address semantics under `-warn-unsigned-overflow`, outside ISO C; `gauges_domain.ml:1035-1039`): `Gauges_core` does not skip range checks for `GTPtr` under `-warn-unsigned-overflow`, preventing unsound bottom/dead-code collapse on wrapping absolute pointer arithmetic.

## (c) Documented Sound Precision Losses

- **Mismatched loop stacks on `join`/`widen`:** `api_join`/`api_widen` return `None`, which the adapter maps to absorbing `GTop` (sound; native raises `MessyJoin` or drops to `empty`).
- **Variable-validity (`Base.Variable _`) bases:** rejected in `gval_of_v`, matching native `sanitize_v`.
- **Non-natural duplicate loop entry:** falls back to `GTop` to preserve `NoDup (map fst gs_loops)`.
- **Call mode:** only the shipped `IntraproceduralNonReferenced` mode is implemented (non-global, non-address-taken scalars).
