# `verified-bitwise` Adapter Notes

## (a) Verified Core

- Stage: [`../../../bitwise-offsm-verified/README.md`](../../../bitwise-offsm-verified/README.md) (`BitwiseOffsm_core` + `BitwiseCexp`, `246` proved Rocq statements: `167` audited theorems including `19` in `BitwiseCexp.v` + `79` lemmas, `0` `Admitted`, `0` custom axioms).
- Extracted module: `bitwise_offsm_rocq.ml` / `bitwise_offsm_rocq.mli` (compiled read-only into `dropin_common.cmxs`).

## (b) Unverified Adapter Boundary (Shrunk: `1,050 -> 463` LoC, `-55.9%`)

[`./verified_bitwise.ml`](./verified_bitwise.ml) (`463` LoC) delegates all project-scoped base interning (`Bij_tbl`/`Bij_rev`/`Bij_counter`), `Ival`/`Fval` conversions, and `HptmapVerified` weak hash-consing to [`../common/dropin_bridge.ml`](../common/dropin_bridge.ml) (`Make_ptree_hc`, project-scoped `Make_pset_cache`) and all reduced-product/cast/shift/store/extract/overwrite logic to `BitwiseCexp.v` (`bw_cexp_*`, `bw_cmp_*`, `bw_hash_*`):

1. Thin Frama-C `Base.validity` / `Cvalue.V.t` / `Locations.t` marshaling via `Dropin_bridge`.
2. Registration of `Verified_Offsm` (`Abstract_value.Leaf`, with `rehash = intern_offsm_or_top`), the `Abstractions.Hooks` reduced product between `Main_values.CVal` and `Verified_Offsm`, and `Domain` (`verified-bitwise`, priority 6, with `copy = Datatype.identity` and `rehash` via `Tree_hc.intern_rec` for `Project.copy` / `Project.save`+`load` safety; verified in [`../test_multiproject.ml`](../test_multiproject.ml)).

All bitwise offsetmap operations (`api_ov_*`), reduced-product planning and `Shiftlt` / `#38` float guards (`bw_cexp_reduced_unop_plan`, `bw_cexp_reduced_binop_prep`, `bw_cexp_reduced_binop_finish`, `bw_cexp_rewrap_integer`, `bw_cexp_reduced_cast_finish`), and memory domain transfers (`bw_cexp_store_loc_hc`, `bw_cexp_extract_lval_fold`, `bw_cexp_overwrite_hc`) execute inside the extracted Rocq core.

## (c) Defects Fixed and Known Boundaries

- `#35` (`merge_list` negative remainder), `#36` (`read_bit` uninitialized bits mapped to `BitZeroOne`), `#37` (signed widening cast of indeterminate sign bit), `#38` (`~` on float-typed value without crashing), `#39` (mismatched slice widths returning `Top`), `#40` (`store` on `loc.size = Top` invalidating cleanly), `#41` (reduced-product strengthening on `Shiftlt`, `Shiftrt`, and `forward_cast`), and `#17` (0-size paste to garbled destination leaving state unchanged).
- `BitwiseOffsm_core` models scalar/bit-level slices; pointer bit patterns in `Cvalue.V` are safely over-approximated as `Top` in the bitwise component while keeping `CVal` intact via `Cvalue.V.narrow`.
