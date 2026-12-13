# Trusted Computing Base Audit: `eva_tail_v10_patch` (50-Core Unified Eva Tail Layer)

This audit documents the unverified OCaml glue and patch boundary wiring `BuiltinsFloat_core`, `Cvalue_core`, `InoutSign_core`, and `BitwiseOffsm_core` into `plugins/eva/src/` of Frama-C `35.0~~dev` (`framac-dropin-src:local`) as Layer v10 additively on top of the 13-layer 48-core stack (`kernel_patch` + `engine_patch` + `non_eva_patch` + `v4_patch` + `v5_patch` + `hptmap_kernel_patch` + `v6_patch` + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md) + [`../wp_full_v8_patch/README.md`](../wp_full_v8_patch/README.md) + [`../cil_acsl_full_v8_patch/README.md`](../cil_acsl_full_v8_patch/README.md) + [`../wp_gap_v9_patch/README.md`](../wp_gap_v9_patch/README.md) + [`../eva_gap_v9_patch/README.md`](../eva_gap_v9_patch/README.md)) to produce a single **50-core** unified Frama-C binary.

## 1. Read-Only Extracted Cores & Hygiene

[`./apply_eva_tail_v10_patch.sh`](./apply_eva_tail_v10_patch.sh) copies `inout_sign_core_rocq.ml{,i}` read-only from [`../../inout-sign-verified/rocq/extracted/`](../../inout-sign-verified/rocq/extracted/), `bitwise_offsm_rocq.ml{,i}` read-only from [`../../bitwise-offsm-verified/rocq/extracted/`](../../bitwise-offsm-verified/rocq/extracted/), and `zarith_shim.ml` read-only from [`../../fval-verified/rocq/zarith_shim.ml`](../../fval-verified/rocq/zarith_shim.ml) into `src/verified_eva_v10_cores/` (public library `frama-c.verified_eva_v10_cores`, `(libraries zarith)` defined by [`./verified_eva_v10_cores.dune`](./verified_eva_v10_cores.dune)). `Builtins_float_core_rocq` and `Cvalue_core_rocq` are already compiled read-only in `frama-c.verified_cores` by `kernel_patch`; [`./patches/eva_v10_dune.patch`](./patches/eva_v10_dune.patch) exposes both `frama-c.verified_cores` and `frama-c.verified_eva_v10_cores` to `frama-c-eva.core`. Zero extracted `.ml`/`.mli` files are vendored inside `dropin-integration/eva_tail_v10_patch/` or hand-edited.

| Core | Library | Stage Directory | Extracted Module | `.ml` LoC | `.mli` LoC | `Obj.magic` | `assert false` | `==` | Mutable refs | `Float_shim` |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `BuiltinsFloat_core` | `frama-c.verified_cores` | [`../../builtins-float-verified/README.md`](../../builtins-float-verified/README.md) | `Builtins_float_core_rocq` | 1,615 | 397 | 0 | 0 | 0 | 0 | 132 (shared C stubs) |
| `Cvalue_core` | `frama-c.verified_cores` | [`../../cvalue-verified/README.md`](../../cvalue-verified/README.md) | `Cvalue_core_rocq` | 9,069 | 1,358 | 0 | 0 | 0 | 0 | 113 (shared C stubs) |
| `InoutSign_core` | `frama-c.verified_eva_v10_cores` | [`../../inout-sign-verified/README.md`](../../inout-sign-verified/README.md) | `Inout_sign_core_rocq` | 3,375 | 1,090 | 0 | 0 | 0 | 0 | 0 |
| `BitwiseOffsm_core` | `frama-c.verified_eva_v10_cores` | [`../../bitwise-offsm-verified/README.md`](../../bitwise-offsm-verified/README.md) | `Bitwise_offsm_rocq` | 7,781 | 1,674 | 0 | 0 | 0 | 0 | 0 |

Shared shim: `zarith_shim.ml` is SHA-256 identical across [`../../fval-verified/rocq/zarith_shim.ml`](../../fval-verified/rocq/zarith_shim.ml), `inout-sign-verified/rocq/zarith_shim.ml`, and `bitwise-offsm-verified/rocq/zarith_shim.ml`. Neither `Inout_sign_core_rocq` nor `Bitwise_offsm_rocq` references `Float_shim` or any C stubs, avoiding duplicate C symbols during linking.

## 2. Upstream Patch Surface & Composition Disjointness

All `8` modified upstream files reside strictly inside `plugins/eva/src/`. Zero files in `src/kernel/`, `src/lib/`, `share/libc/`, `plugins/wp/`, `plugins/region/`, or `src/lib/qed/` are touched. The `5` sub-patches are 100% pairwise file-disjoint:

1. [`./patches/eva_v10_dune.patch`](./patches/eva_v10_dune.patch) (`1` file): `plugins/eva/src/dune` (additive `frama-c.verified_cores frama-c.verified_eva_v10_cores` in `frama-c-eva.core`).
2. [`./patches/builtins_split_watch.patch`](./patches/builtins_split_watch.patch) (`2` files): `plugins/eva/src/domains/cvalue/builtins_split.ml`, `plugins/eva/src/domains/cvalue/builtins_watchpoint.ml`.
3. [`./patches/cvalue_fwd_bwd.patch`](./patches/cvalue_fwd_bwd.patch) (`2` files): `plugins/eva/src/values/cvalue_forward.ml`, `plugins/eva/src/values/cvalue_backward.ml`.
4. [`./patches/inout_domain_v10.patch`](./patches/inout_domain_v10.patch) (`1` file): `plugins/eva/src/domains/inout_domain.ml` (layered cleanly on top of `eva_gap_v9_patch`'s `#436` `Eva_gap_core_rocq` hunks without modifying them).
5. [`./patches/offsm_native_v10.patch`](./patches/offsm_native_v10.patch) (`2` files): `plugins/eva/src/values/offsm_value.ml`, `plugins/eva/src/domains/offsm_domain.ml`.

## 3. Live-Data Rocq Hook Traceability Matrix

Every patched call site marshals live Frama-C values, zones, offsetmaps, or AST/call contexts into extracted Rocq functions and consumes the returned value directly to drive Frama-C execution. Across all `5` sub-patches there are **zero** `unit -> bool` constant probes, **zero** hardcoded dummy-witness probes, **zero** `ignore` calls on Rocq outputs, and **zero** dead-coded branches.

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Defect / Case | Issue | Sub-patch | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :---: | :--- | :--- | :--- |
| `bf-107-split-level-overflow` | `#107` | `builtins_split_watch` | `plugins/eva/src/domains/cvalue/builtins_split.ml` (`split_v` / `aux_split`) | `Builtins_float_core_rocq.api_aux_split`, `Builtins_float_core_rocq.ocaml_max_int` (live `Z.t` split level and abstract value representation; guards `>= 2^62` and `< -2^62` against uncaught `Z.Overflow`) |
| `bf-110-watch-outside-fatal` | `#110` | `builtins_split_watch` | `plugins/eva/src/domains/cvalue/builtins_watchpoint.ml` (`add_watch`) | `Builtins_float_core_rocq.api_add_watch` (live `Z.t option` size/count/cardinal; consumes `WatchStates` / `WatchFatal` so non-constant arguments warn and preserve state with exit `0` instead of exit `4`) |
| `cvalue-assume-pointer-float` | `cvalue-assume-pointer` | `cvalue_fwd_bwd` | `plugins/eva/src/values/cvalue_forward.ml` (`assume_pointer`, `reduce_to_nearly_valid_bit_offset`) | `Cvalue_core_rocq.api_assume_pointer` (plus `api_iv_bottom`, `base_null`, `map_lookup`; live `Base.null` float/scalar validation before `Addresses.Bits.of_bytes` widens floats to `Ival.top`) |
| `cvalue-backward-binop-float` | `cvalue-backward-binop` | `cvalue_fwd_bwd` | `plugins/eva/src/values/cvalue_backward.ml` (`backward_binop`) | `Cvalue_core_rocq.api_backward_binop` (plus `api_iv_bottom`, `base_null`; live `binop`, types, operands, and `res_value` eliminating `Assert_failure` on `Ival.Float` `res_value`) |
| `inout-114-call-args` | `#114` | `inout_domain_v10` | `plugins/eva/src/domains/inout_domain.ml` (`Transfer`, `finalize_call`) | `Inout_sign_core_rocq.api_io`, `api_io_view`, `api_catenate`, `api_io_assume`, `api_io_finalize_call`, `insert_itv`, `itv_of_list` (live bit-interval `Locations.Zone.t` encoding of call arguments and callee function-pointer reads) |
| `inout-115-recursive-copies` | `#115` | `inout_domain_v10` | `plugins/eva/src/domains/inout_domain.ml` (`finalize_call`) | `Inout_sign_core_rocq.api_io_finalize_call` (live `call.recursion` base substitution list renaming/removing `\copy<l>[n]` bases before merging callee inout into caller) |
| `inout-116-entry-initializers` | `#116` | `inout_domain_v10` | `plugins/eva/src/domains/inout_domain.ml` (`Domain.assign`, `Domain.assume` on `Position.GlobalInit`) | `Inout_sign_core_rocq.api_io_entry_state` (excludes non-constant global initializer writes/reads from entry-point sure outputs and inputs) |
| `offsm-35-merge-list-neg-rem` | `#35` | `offsm_native_v10` | `plugins/eva/src/values/offsm_value.ml` (`merge_list` / `restrict_range`) | `Bitwise_offsm_rocq.mk_norm_slice`, `Bitwise_offsm_rocq.slice_restrict` (normalizes every split `Rel` remainder into `[0, modu)`) |
| `offsm-36-read-bit-uninit-zero` | `#36` | `offsm_native_v10` | `plugins/eva/src/values/offsm_value.ml` (`read_bit`) | `Bitwise_offsm_rocq.api_ov_inject`, `Bitwise_offsm_rocq.api_ov_read_bit` (live `V_Offsetmap` slice encoded to `Bitwise_offsm_rocq.offsetmap`; maps uninitialized/escaping/bottom bits to `BitZeroOne` / `` `ZeroOne ``) |
| `offsm-37-signed-cast-botvalue` | `#37` | `offsm_native_v10` | `plugins/eva/src/values/offsm_value.ml` (`sign_bit`, `signed_default`) | `Bitwise_offsm_rocq.ov_sign_bit`, `Bitwise_offsm_rocq.ov_signed_default` (returns sound `V_Or_Uninitialized.top` on indeterminate/uninitialized sign bits instead of `C_init_noesc V.bottom`) |
| `offsm-39-merge-list-mismatch` | `#39` | `offsm_native_v10` | `plugins/eva/src/values/offsm_value.ml` (`map2`, `CacheOr`/`CacheAnd`/`CacheXor`) | `Bitwise_offsm_rocq.ov_map2`, `Bitwise_offsm_rocq.om_size` (returns `None` -> `` `Value Top `` on mismatched-width offsetmaps instead of `Assert_failure`) |
| `offsm-40-domain-store-top-size` | `#40` | `offsm_native_v10` | `plugins/eva/src/domains/offsm_domain.ml` (`D.store` / `store_via_bw`) | `Bitwise_offsm_rocq.api_bw_store` (live `STop`/`SValue` location and `BWMap` Patricia tree encoding; topifies/kills affected bases while preserving unrelated bases instead of `Assert_failure`) |
<!-- END GENERATED: hooks-1 -->

## 4. `-eva-secure-flow` and Track 1 Domain-Routing Boundary

Layer v10 explicitly does **not** hard-route `-eva-secure-flow` or alias built-in Eva domain names (`taint`, `sign`, `equality`, `symblocs`, `octagon`, `gauges`, `multidim`) in `plugins/eva/src/` to the dynamically loaded Track 1 plugins under [`../eva_plugins/build.sh`](../eva_plugins/build.sh):

- `-eva-secure-flow` (`plugins/eva/src/parameters.ml` `SecureFlow`, read by `plugins/eva/src/domains/taint_domain.ml` `secure_flow_analysis`) activates Frama-C's built-in `Taint_domain` (`-eva-domains taint`) with `"private"` and `"public"` namespaces, which is already protected against `Taint_core #48` by `engine_patch`.
- Track 1 verified domain plugins (`verified_taint`, `verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_octagon`, `verified_gauges`, `verified_bitwise`, `verified_multidim`) remain dynamically loaded `.cmxs` modules outside `plugins/eva/src/`. Hard-routing built-in names inside `plugins/eva/src/` to external `.cmxs` plugins would break standalone `frama-c` operation whenever those `.cmxs` files are absent and would cause avoidable `plugins/eva/tests/secure_flow` test churn.
- Native `-eva-domains bitwise` instead gets verified Rocq execution directly in `plugins/eva/src/values/offsm_value.ml` and `plugins/eva/src/domains/offsm_domain.ml` via `frama-c.verified_eva_v10_cores` with zero external plugin dependency.

## 5. Residual Unverified Adapter Trust Assumptions

- **Value, zone, and offsetmap marshaling between Frama-C and the 4 extracted Rocq cores.** Each patched site translates live Frama-C `Z.t`, `Ival.t`, `Cvalue.V.t`, `Locations.Zone.t`, `V_Offsetmap.t`, and `Precise_locs.precise_location` structures into the algebraic types of `Builtins_float_core_rocq`, `Cvalue_core_rocq`, `Inout_sign_core_rocq`, and `Bitwise_offsm_rocq`, and translates each verified result back into Frama-C data structures.
- **Bit-interval zone encoding (`inout_domain.ml`).** Finite `Int_Intervals.t` bit ranges map losslessly to `Inout_sign_core_rocq.IItvList` via `insert_itv`/`itv_of_list`, while top zones map to `ZTop` / `IItvTop`. Unmapped/opaque `Base.id` handles round-trip via an analysis-local `Base.id -> Base.t` association map constructed from live inputs on each call.
- **Non-float / matching-width fast paths (`cvalue_forward.ml`, `cvalue_backward.ml`, `offsm_value.ml`, `offsm_domain.ml`).** Standard pointer validity checks (including `-absolute-valid-range`), normal integer backward binop reductions, and aligned finite-size bitwise offsetmap stores preserve upstream Frama-C behavior so upstream Eva `ptests` incur zero unexpected regressions.
