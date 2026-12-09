# Adapter Notes: `verified-gauges` (`Gauges_core`)

This file audits the thin, unverified OCaml adapter [`./verified_gauges.ml`](./verified_gauges.ml) (`274` lines, shrunk from `592` lines) connecting Frama-C Eva to the Rocq-verified core [`../../../gauges-verified/rocq/extracted/gauges_core_rocq.ml`](../../../gauges-verified/rocq/extracted/gauges_core_rocq.ml) (see [`../../../gauges-verified/README.md`](../../../gauges-verified/README.md) and [`../../../gauges-verified/TCB_AUDIT.md`](../../../gauges-verified/TCB_AUDIT.md)) and the shared marshaling bridge [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml).

## (a) Boundary Table (Core vs. Adapter Glue)

| Responsibility | Computed by | Notes |
| :--- | :--- | :--- |
| Absorbing-top extended state (`gstate_ext = GSTop \| GSVal`), canonicalization (`canon_gstate`: first-binding-wins deduplication sorted by key while preserving explicit `gb_zero`), checked lattice (`is_included`, `join`, `widen`, `narrow`) | `Gauges_core` (`api_gauges_ext_{top,empty}`, `api_gauges_canon_state`, `api_gauges_{is_included,join,widen,narrow}_checked`, `GaugesCexp.v`) | Domain state is directly `C.gstate_ext`; `GSTop` absorbs mismatched loop stacks soundly instead of native `assert false` / `MessyJoin` |
| Checked loop-stack nesting & non-natural duplicate loop re-entry guard (`enter_loop`, `inc`, `leave_loop`) | `Gauges_core` (`api_gauges_enter_loop_checked`, `api_gauges_inc_checked`, `api_gauges_leave_loop_checked`, `GaugesCexp.v`) | `api_gauges_enter_loop_checked` detects duplicate `loop_id`, falls back soundly to `GSTop` preserving `NoDup`, and returns a `bool` flag for the adapter's `Self.warning ~once:true` |
| `Base.Variable _` (weak/malloc) rejection | `Gauges_core` (`api_gauges_gv_make_checked`, `GaugesCexp.v`) | Rejects variable-validity bases inside Rocq |
| C-expression lowering (`gauge_cexp -> gexp` preserving `gexp_wf` on `GCNeg` and `GCPlusPI`/`GCMinusPI`), `fits_in_type` overflow/pointer-narrowing guards (`#18`, `#19`), assignment, variable evaluation, backward loop-counter reduction, call argument binding, base invalidation | `Gauges_core` (`api_gauges_translate_cexp`, `api_gauges_assign_cexp`, `api_gauges_{eval_var,assume,start_call,kill_bases}_checked`, `api_gauges_top_preserve_loops`) | Never calls any of the six unverified `*_upstream` variants |
| Bijective base-id interning (`Base.null -> 0`, others `>= 1`), `Ival.t` <-> `int_bounds` (with pure-float guard & singleton `modu = 0` normalization), `ptr_elem_bytes`, structural comparison/hashing | Shared [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) | Audited once and tested on 1,175 live Frama-C 35.0~~dev cases in [`../test_dropin_bridge.ml`](../test_dropin_bridge.ml) |
| Tracked-variable & exact-location predicates (`IntraproceduralNonReferenced`), thin `Eva_ast.exp -> C.gauge_cexp` projection, valuation fold, Mem_exec hooks, Eva registration | Adapter (`./verified_gauges.ml`) | Thin projection and Eva boilerplate only; zero `Obj.magic`, zero `assert false`, `==` guarded strictly by `fast_path` |

## (b) Live Defects Eliminated

Replayed against Frama-C 35.0~~dev (`5/5` cases pass, `0` control regressions, `0` crashes):

1. **[#18](https://github.com/Harvester57/Frama-C-verification/issues/18) (`bug_gauges_pointer_narrow_cast`, soundness, `gauges_domain.ml:1031-1051`):** `api_gauges_assign_cexp` / `fits_in_type` drops a pointer gauge when cast to a narrower integer type.
2. **[#19](https://github.com/Harvester57/Frama-C-verification/issues/19) (`bug_gauges_absolute_pointer_wrap`, soundness w.r.t. Eva's wrapping absolute-address semantics under `-warn-unsigned-overflow`, outside ISO C; `gauges_domain.ml:1035-1039`):** `Gauges_core` does not skip range checks for `GTPtr` under `-warn-unsigned-overflow`, preventing unsound bottom/dead-code collapse on wrapping absolute pointer arithmetic.

## (c) Documented Sound Precision Losses

- **Mismatched loop stacks on `join`/`widen`:** `api_gauges_join_checked`/`api_gauges_widen_checked` return absorbing `GSTop` (sound; native raises `MessyJoin` or drops to `empty`).
- **Variable-validity (`Base.Variable _`) bases:** rejected by `api_gauges_gv_make_checked`, matching native `sanitize_v`.
- **Non-natural duplicate loop entry:** `api_gauges_enter_loop_checked` falls back to `GSTop` to preserve `NoDup (map fst gs_loops)`.
- **Call mode:** only the shipped `IntraproceduralNonReferenced` mode is implemented (non-global, non-address-taken scalars).
