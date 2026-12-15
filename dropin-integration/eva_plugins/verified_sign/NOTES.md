# `verified-sign` Adapter Notes

## (a) Verified Core

- Stage: [`../../../inout-sign-verified/README.md`](../../../inout-sign-verified/README.md) (`InoutSign_core` + `SignCexp`, `340` proved Rocq statements: `228` audited theorems including `16` closed theorems in `SignCexp.v` + `112` lemmas, `0` `Admitted`, `0` custom axioms).
- Extracted module: `inout_sign_core_rocq.ml` / `inout_sign_core_rocq.mli` (compiled read-only into `dropin_common.cmxs`).

## (b) Unverified Adapter Boundary (Shrunk: `489 -> 260` LoC, `-46.8%`)

[`./verified_sign.ml`](./verified_sign.ml) (`254` LoC) delegates weak hash-consing over `HptmapVerified` canonical Patricia trees (`Make_ptree_hc`, project-scoped `Make_pset_cache`) and option/bottom helpers to [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml), and delegates sign code/comparison, constant/unop dispatch, valuation entry folding, assignment, and recursive call start/finalize dispatch to `SignCexp.v` (`api_sc_*`):

1. 8-element canonical sign pool (`sign_pool` indexed by `api_sc_sign_code`), `Eva_ast.unop`/`binop` and `Eval_typ.scalar_typ` marshaling.
2. Per-location `sloc` / `env` projection from `Precise_locs.precise_location` via project-scoped `State_builder` tables in [`../common/dropin_glue.ml`](../common/dropin_glue.ml) (`Base_table`, `Typ_table`, `Typ_counter`).
3. Registration of `Value` (`Abstract_value.Leaf`, with `copy = Datatype.identity` and `rehash = intern_sign`) and `Domain` (`verified-sign`, priority 4, with `copy = Datatype.identity` and `rehash = Tree_hc.intern_rec` for `Project.copy` / `Project.save`+`load` safety; verified in [`../test_multiproject.ml`](../test_multiproject.ml)).

All sign value transfers, `Simple_memory` Patricia-tree lattice/memory operations, recursion substitution reversal, and Mem_exec shape-based `filter` / `overwrite` / `reuse` execute inside the extracted Rocq core.

## (c) Results not computed by the core

The wiring audit (`tools/ledger/wiring_audit.ml`) follows every result of a value of the adapter back to a call of the extracted core, through named converters. The values below have at least one result that it does not follow to the core; each is listed with what that result is.

- None: every result of a value of the adapter is traced to the core.
- `is_included` answers true without calling the core when the two states are equal (`a == b`), or when `b` is the empty map, which is the core's top (`sm_top`): inclusion is reflexive, and every state is included in top.
- The equality callbacks the adapter passes to the core (`( == )` in the hash-consing hooks) are assumed to imply structural equality at run time.
