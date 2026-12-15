# `verified-bitwise` Adapter Notes

## (a) Verified Core

- Stage: [`../../../bitwise-offsm-verified/README.md`](../../../bitwise-offsm-verified/README.md) (`BitwiseOffsm_core` + `BitwiseCexp`, `246` proved Rocq statements: `167` audited theorems including `19` in `BitwiseCexp.v` + `79` lemmas, `0` `Admitted`, `0` custom axioms).
- Extracted module: `bitwise_offsm_rocq.ml` / `bitwise_offsm_rocq.mli` (compiled read-only into `dropin_common.cmxs`).

## (b) Unverified Adapter Boundary (Shrunk: `1,050 -> 472` LoC, `-55.0%`)

[`./verified_bitwise.ml`](./verified_bitwise.ml) (`463` LoC) delegates all project-scoped base interning (`Bij_tbl`/`Bij_rev`/`Bij_counter`), `Ival`/`Fval` conversions, and `HptmapVerified` weak hash-consing to [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) (`Make_ptree_hc`, project-scoped `Make_pset_cache`) and all reduced-product/cast/shift/store/extract/overwrite logic to `BitwiseCexp.v` (`bw_cexp_*`, `bw_cmp_*`, `bw_hash_*`):

1. Thin Frama-C `Base.validity` / `Cvalue.V.t` / `Locations.t` marshaling via `Dropin_bridge`.
2. Registration of `Verified_Offsm` (`Abstract_value.Leaf`, with `rehash = intern_offsm_or_top`), the `Abstractions.Hooks` reduced product between `Main_values.CVal` and `Verified_Offsm`, and `Domain` (`verified-bitwise`, priority 6, with `copy = Datatype.identity` and `rehash` via `Tree_hc.intern_rec` for `Project.copy` / `Project.save`+`load` safety; verified in [`../test_multiproject.ml`](../test_multiproject.ml)).

All bitwise offsetmap operations (`api_ov_*`), reduced-product planning and `Shiftlt` / `#38` float guards (`bw_cexp_reduced_unop_plan`, `bw_cexp_reduced_binop_prep`, `bw_cexp_reduced_binop_finish`, `bw_cexp_rewrap_integer`, `bw_cexp_reduced_cast_finish`), and memory domain transfers (`bw_cexp_store_loc_hc`, `bw_cexp_extract_lval_fold`, `bw_cexp_overwrite_hc`) execute inside the extracted Rocq core.

## (c) Defects Fixed and Known Boundaries

- `#35` (`merge_list` negative remainder), `#36` (`read_bit` uninitialized bits mapped to `BitZeroOne`), `#37` (signed widening cast of indeterminate sign bit), `#38` (`~` on float-typed value without crashing), `#39` (mismatched slice widths returning `Top`), `#40` (`store` on `loc.size = Top` invalidating cleanly), `#41` (reduced-product strengthening on `Shiftlt`, `Shiftrt`, and `forward_cast`), and `#17` (0-size paste to garbled destination leaving state unchanged).
- `BitwiseOffsm_core` models scalar/bit-level slices; pointer bit patterns in `Cvalue.V` are safely over-approximated as `Top` in the bitwise component while keeping `CVal` intact via `Cvalue.V.narrow`.

## (d) Results not computed by the core

The wiring audit (`tools/ledger/wiring_audit.ml`) follows every result of a value of the adapter back to a call of the extracted core, through named converters. The values below have at least one result that it does not follow to the core; each is listed with what that result is.

- `fval_to_core`, `fval_of_core`: converters between Frama-C's `Fval.t` and the core's `fval`; the NaN case is built directly.
- `pretty_state`: printer.
- The `Abstractions.Hooks.register` hook at the end of the file returns Frama-C's abstraction unchanged when the cvalue or the offsm value is absent.
- `is_included` answers true without calling the core when the two states are equal (`a == b`): inclusion is reflexive. The value module's `is_included` also answers true when the right-hand value is `Top`, or when both offsetmaps are physically equal.
- The equality callbacks the adapter passes to the core (`( == )` in the hash-consing hooks and in the `*_fast` operations) are assumed to imply structural equality at run time; the theorems of the `*_fast` operations take `forall a b, eq a b = true -> a = b` as a premise.
