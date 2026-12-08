# `verified-bitwise` Adapter Notes

## (a) Verified Core

- Stage: [`../../../bitwise-offsm-verified/README.md`](../../../bitwise-offsm-verified/README.md) (`BitwiseOffsm_core`, `202` proved Rocq statements, `0` `Admitted`, `0` custom axioms).
- Extracted module: `bitwise_offsm_rocq.ml` / `bitwise_offsm_rocq.mli` (compiled read-only into `dropin_common.cmxs`).

## (b) Unverified Adapter Boundary

[`./verified_bitwise.ml`](./verified_bitwise.ml) provides:

1. Bijective `Base.t <-> Z.t` interning (`Base.null -> 0`, positive IDs for all other bases) and `Base.validity` translation into `Bitwise_offsm_rocq.model_env`.
2. Conversion between Frama-C `Ival.t` / `Fval.t` / `Cvalue.V.t` / `Locations.t` and `Bitwise_offsm_rocq` scalar/interval/float/location records.
3. Registration of `Verified_Offsm` (`Abstract_value.Leaf`), the `Abstractions.Hooks` reduced product between `Main_values.CVal` and `Verified_Offsm`, and `Domain` (`verified-bitwise`, priority 6).

All bitwise offsetmap operations (`api_ov_*`), reduced-product strengthening (`api_ov_reduced_unop`, `api_ov_reduced_binop`, `api_ov_reduced_cast`, `api_ov_strengthen_v`), and memory domain transfers (`api_bw_*`) execute inside the extracted Rocq core.

## (c) Defects Fixed and Known Boundaries

- `#35` (`merge_list` negative remainder), `#36` (`read_bit` uninitialized bits mapped to `BitZeroOne`), `#37` (signed widening cast of indeterminate sign bit), `#38` (`~` on float-typed value without crashing), `#39` (mismatched slice widths returning `Top`), `#40` (`store` on `loc.size = Top` invalidating cleanly), `#41` (reduced-product strengthening on `Shiftlt`, `Shiftrt`, and `forward_cast`), and `#17` (0-size paste to garbled destination leaving state unchanged).
- `BitwiseOffsm_core` models scalar/bit-level slices; pointer bit patterns in `Cvalue.V` are safely over-approximated as `Top` in the bitwise component while keeping `CVal` intact via `Cvalue.V.narrow`.
