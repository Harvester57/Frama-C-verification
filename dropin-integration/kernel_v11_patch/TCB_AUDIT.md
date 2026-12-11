# TCB Audit: Layer 16 (`kernel_v11_patch`)

Additive Drop-In Layer 16 completes Track 2 verified-core wiring across all 10 files under `src/kernel/services/abstract_interp/` on top of the 15-layer 50-core stack ([`../glue_v10_patch/README.md`](../glue_v10_patch/README.md)).

## 1. Provenance & Composition Guarantees

- **Zero vendored extracted code**: Layer 16 adds no `.ml`/`.mli` extracted core files and modifies no `dune` files. All 5 updated Track 2 extracted cores are linked read-only by Layer 1 ([`../kernel_patch/apply_kernel_patch.sh`](../kernel_patch/apply_kernel_patch.sh)):
  - [`../../ival-verified/rocq/extracted/ival_core_rocq.ml`](../../ival-verified/rocq/extracted/ival_core_rocq.ml) (`0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs)
  - [`../../fval-verified/rocq/extracted/fval_core_rocq.ml`](../../fval-verified/rocq/extracted/fval_core_rocq.ml) (`0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs)
  - [`../../offsetmap-verified/rocq/extracted/offsetmap_core_rocq.ml`](../../offsetmap-verified/rocq/extracted/offsetmap_core_rocq.ml) (`0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs)
  - [`../../cvalue-verified/rocq/extracted/cvalue_core_rocq.ml`](../../cvalue-verified/rocq/extracted/cvalue_core_rocq.ml) (`0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs)
  - [`../../model-verified/rocq/extracted/model_core_rocq.ml`](../../model-verified/rocq/extracted/model_core_rocq.ml) (`0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs)
- **Zero dummy glue**: Audited by [`./kernel_v11_report.py`](./kernel_v11_report.py) (`check-composition`) and [`../tests/test_kernel_v11_patch.py`](../tests/test_kernel_v11_patch.py): `0` ignored-return calls (`let _ = Core.op ...` / `ignore (Core.op ...)`), `0` `Obj.magic`. Every wired entry point returns and uses the value computed by the verified Rocq core.
- **Pairwise-disjoint 5-patch partition**: The 5 sub-patches under [`./patches/`](./patches/) strictly partition the 10 target files under `src/kernel/services/abstract_interp/`.

## 2. Exact Before/After Function-Level Replacement Count Table

| File (`src/kernel/services/abstract_interp/`) | Sub-Patch | Verified Core(s) | L15 Ops | L16 Ops | Net New | Key Defects / Traps Resolved |
|---|---|---|---:|---:|---:|---|
| `int_interval.ml` | [`int_interval_v11.patch`](./patches/int_interval_v11.patch) | `Ival_core_rocq` | 17 | 33 | +16 | Fixes #442 (`reduce_sign`, `link`, `subdivide`); eliminates shadowed native helpers |
| `int_val.ml` | [`int_val_ival_v11.patch`](./patches/int_val_ival_v11.patch) | `Cvalue_core_rocq` | 8 | 45 | +37 | Trap #6 (`api_iv_join_v2`), Trap #7 (`diff_if_one`/`Rneq` demotion), Trap #8 (precise bitwise ops) |
| `ival.ml` | [`int_val_ival_v11.patch`](./patches/int_val_ival_v11.patch) | `Cvalue_core_rocq` | 3 | 13 | +10 | Fixes #444 (`api_ival_intersects_v2`), Trap #9 (`api_ival_narrow_full`), float bit-reinterpretation |
| `float_interval.ml` | [`fval_v11.patch`](./patches/fval_v11.patch) | `Fval_core_rocq`, `Builtins_float_core_rocq` | 41 | 62 | +21 | Fixes #440 (`cast_int_to_float` single rounding), Trap #10 (`widen_hints` Single + `±max_float`) |
| `fval.ml` | [`fval_v11.patch`](./patches/fval_v11.patch) | `Fval_core_rocq` | 0 | 2* | +2* | Trap #11 (`next_float_frama`/`prev_float_frama` on `±inf`); inherits 62 ops via `include Fc_verified` |
| `offsetmap.ml` | [`cvalue_offsetmap_v11.patch`](./patches/cvalue_offsetmap_v11.patch) | `Offsetmap_core_rocq`, `Model_core_rocq` | 0 | 43 | +43 | Option B parametric node algebra + residual #7 (`om_weak_update_node_step`) + `Int_Intervals` + `Make_bitwise` |
| `cvalue.ml` | [`cvalue_offsetmap_v11.patch`](./patches/cvalue_offsetmap_v11.patch) | `Cvalue_core_rocq`, `Offsetmap_core_rocq`, `Model_core_rocq` | 0 | 54 | +54 | All 23 `vou_flags_*` ops (Trap #12 tags `0..3`), Trap #13 physical sharing, Trap #14 `contains_zero`, `Default_offsetmap` |
| `locations.ml` | [`model_lmap_v11.patch`](./patches/model_lmap_v11.patch) | `Model_core_rocq` | 1 | 10 | +9 | All 10 `api_loc_*_ext` ops with dynamic `plevel` and `IExtSet` |
| `lmap.ml` | [`model_lmap_v11.patch`](./patches/model_lmap_v11.patch) | `Model_core_rocq` | 1 | 21 | +20 | Fixes #443 (`api_lm_paste_offsetmap_step` OOB -> `Bottom`) inside Layer 6 `Hptmap` |
| `lmap_bitwise.ml` | [`model_lmap_v11.patch`](./patches/model_lmap_v11.patch) | `Model_core_rocq` | 1 | 14 | +13 | Trap #15 canonical join (`api_lmb_join_base_step` when `not V.default_is_bottom`) |
| **Total (10 files)** | **5 disjoint patches** | **5 Track 2 cores** | **72** | **297** | **+225** | **All 10 Track 2 files wired; 30/30 live probes PASS** |

\* `fval.ml` directly calls 2 new `Fval_core_rocq` functions (`next_float_frama`, `prev_float_frama`) in `F` and re-exports all 62 verified operations of `Float_interval.Fc_verified`.

## 3. Explicit Remaining Scope Boundaries (Unverified TCB Surface)

The following components intentionally remain in OCaml outside the Rocq formalization boundary:

1. **Non-IEEE-754 binary32/binary64 floating-point formats**: `Float_sig.Long_Double` (x87 80-bit extended / platform-dependent) and `Float_sig.Real` fall back to `Fc_native` in `float_interval.ml` and identity/top in `fval.ml`/`ival.ml`.
2. **Float32 libm transcendentals & backward nonlinear ops**: `Builtins_float_core_rocq` covers IEEE-754 binary64 transcendentals (`exp`, `log`, `log10`, `cos`, `sin`, `acos`, `asin`, `atan`, `pow`, `fmod`, `atan2`); Single-precision transcendentals and `backward_mul`/`backward_div`/`backward_sqrt` remain in `Fc_native`.
3. **Datatype, serialization, hashing, and pretty-printing**: `Datatype.Make`, `Structural_descr`, `pretty`, `pretty_typ`, `pretty_english`, `pretty_generic`, and `Bit_utils.pretty_bits` remain in OCaml across all 10 files.
4. **Hash-consed tree containers & caches (Option B)**: `Offsetmap.Make` preserves its hash-consed AVL tree (`NewoHashconsTbl`, zippers, `Binary_cache`) and delegates all slice/node arithmetic, alignment, inclusion, merge, widen, extraction, copy/paste planning, and weak-update decisions to `Offsetmap_core_rocq`. `Lmap` and `Lmap_bitwise` preserve Layer 6 `Hptmap` O(log N) patricia trees and persistent caches while delegating all top/bottom lattice wrappers and per-base combinators to `Model_core_rocq`.
5. **CIL AST & mutable runtime hooks**: `Locations.of_varinfo`, `of_type_offset`, `size_of_varinfo`, `is_volatile`, `Lmap.widen`'s mutable `Base.update_variable_validity` side effect, `Base.is_weak` summary-base checks in `Cvalue.V`, and `Base.is_valid_offset` empty-struct tail detection (`Eva_gap_core_rocq.api_final_empty_struct`) in `Locations.{is_valid,valid_part}`.
6. **OCaml C FFI primitives**: `Fval.F.compare` (`float_compare_total [@@noalloc]`) and `Cvalue.V_Or_Uninitialized.get_flags` (`caml_obj_tag [@@noalloc]`, explicitly checked by probe `trap12_vou_constructor_tags_and_flags` to match tags `0..3`).
