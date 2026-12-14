# Trusted Computing Base Audit: `wp_full_v8_patch` (Drop-In v8a -- Full WP, Qed, Region, and Alias Wiring)

This audit documents the unverified OCaml glue and patch boundary connecting **44 remaining unwired live defects** from three already-verified Rocq cores (`WpQed_core`, `WpVc_core`, and `WpRegionWhy3_core`), and carrying upstream's own fix of a 45th (`#229`), into Frama-C `35.0~~dev` (`438c6df4c2`) as an additive 10th layer on top of the 46-core stack (`kernel_patch` + `engine_patch` + [`../non_eva_patch/README.md`](../non_eva_patch/README.md) + [`../v4_patch/README.md`](../v4_patch/README.md) + [`../v5_patch/README.md`](../v5_patch/README.md) + [`../hptmap_kernel_patch/README.md`](../hptmap_kernel_patch/README.md) + [`../v6_patch/README.md`](../v6_patch/README.md) + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md)).

## 1. Reused Extracted Cores & Hygiene

`wp_full_v8_patch` introduces **zero** new Dune libraries and vendors **zero** extracted OCaml files. All four sub-patches link directly against `frama-c.verified_non_eva_cores`, which is compiled read-only by [`../non_eva_patch/apply_non_eva_patch.sh`](../non_eva_patch/apply_non_eva_patch.sh) from the stage directories below.

| Core | Stage Directory | Extracted Module | `.ml` LoC | `.mli` LoC | `Obj.magic` | `assert false` | `==` | Mutable refs |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `WpQed_core` | [`../../wp-qed-verified/README.md`](../../wp-qed-verified/README.md) | `Wp_qed_core_rocq` | 4,207 | 1,177 | 0 | 0 | 0 | 0 |
| `WpVc_core` | [`../../wp-vc-verified/README.md`](../../wp-vc-verified/README.md) | `Wp_vc_core_rocq` | 2,459 | 711 | 0 | 0 | 0 | 0 |
| `WpRegionWhy3_core` | [`../../wp-region-why3-verified/README.md`](../../wp-region-why3-verified/README.md) | `Wp_region_why3_core_rocq` | 2,029 | 536 | 0 | 0 | 0 | 0 |

## 2. Upstream Patch Surface & Composition Disjointness

Every file modified by `wp_full_v8_patch` resides strictly under `src/lib/qed/`, `plugins/wp/`, `plugins/region/`, or `plugins/alias/` (`38` files total; zero edits to `src/kernel/`, `src/lib/dune`, `plugins/eva/`, or `share/libc/`). The four sub-patches are 100% pairwise file-disjoint:

1. [`./patches/wp_qed_full.patch`](./patches/wp_qed_full.patch) (`12` files): `src/lib/qed/{dune,term.ml}`, `plugins/wp/src/{Cmath,Cint,Cfloat,CodeSemantics,MemLoader,MemTyped,MemAddr,MemVar,cfgWP}.ml`, `plugins/wp/share/why3/frama_c_wp/cfloat.mlw`.
2. [`./patches/wp_vc_full.patch`](./patches/wp_vc_full.patch) (`10` files): `plugins/wp/src/{cfgCalculus.ml,cfgInfos.ml,cfgInfos.mli,Conditions.ml,Conditions.mli,Filtering.ml,LogicCompiler.ml,TacOverflow.ml,TacCongruence.ml,TacHavoc.ml}`. The section for `TacOverflow.ml` is upstream's own change to that file (upstream commit `bc11f96c56`), taken unchanged so that the fork merges with upstream without a conflict; the patched file is byte-identical to upstream's and calls no extracted code.
3. [`./patches/wp_region_memval.patch`](./patches/wp_region_memval.patch) (`14` files): `plugins/region/src/{dune,memory.ml,code.ml,annot.ml,guards.ml,ranges.ml,fields.ml}`, `plugins/wp/src/{Factory.ml,MemRegion.mli,MemRegion.ml,RegionAnalysis.ml,MemVal.ml,MemZeroAlias.ml,MemBytes.ml}`.
4. [`./patches/alias_full.patch`](./patches/alias_full.patch) (`2` files): `plugins/alias/src/{dune,abstract_state.ml}`.

Additive file overlaps with earlier layers are strictly bounded to six files:
- `non_eva_patch`: `plugins/wp/share/why3/frama_c_wp/cfloat.mlw`, `plugins/wp/src/Cfloat.ml`, `plugins/wp/src/cfgWP.ml`.
- `v4_patch`: `src/lib/qed/dune`, `plugins/wp/src/Cfloat.ml`, `plugins/wp/src/cfgCalculus.ml`, `plugins/wp/src/cfgInfos.ml`.
- Zero overlap with `kernel_patch`, `engine_patch`, `v5_patch`, `hptmap_kernel_patch`, `v6_patch`, `eva_ext_patch`, and `eva_core_v7_patch`.

## 3. Live-Data Rocq Hook Traceability Matrix

Every patched site marshals live Frama-C terms, signs, layouts, sequents, region graphs, validity lattices, or alias graphs into `Frama_c_verified_non_eva_cores.{Wp_qed_core_rocq,Wp_vc_core_rocq,Wp_region_why3_core_rocq}` and consumes the verified return value directly. Across all four sub-patches there are **zero** `unit -> bool` constant probes, **zero** `ignore` calls on Rocq helpers, and **zero** identical-branch dead code.

### 3.1 `WpQed_core` (`23` Issues: `#154`--`#161`, `#163`, `#166`--`#179`, plus `#421`) via `wp_qed_full.patch`

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- |
| `#154` | `src/lib/qed/term.ml` (`eq_symb` / `neq_symb` on `Acst`/`Aset`) | `Wp_qed_core_rocq.api_qed_eq_acst_aset` (real `QAAcst`/`QAAset`/`QAVar` array terms) |
| `#155` | `src/lib/qed/term.ml` (`consequence_aux` on `Or`/`Imply`) | `Wp_qed_core_rocq.api_qed_consequence` (real `QBOr`/`QBImply`/`QBAnd`/`QBNot` boolean ASTs) |
| `#156` | `src/lib/qed/term.ml` (`lc_alpha` / `rebuild` on `Acst`) | `Wp_qed_core_rocq.api_qed_subst_arr` (real variable binding ID and `Acst` body) |
| `#157` | `plugins/wp/src/Cmath.ml` (`builtin_pow`) | `Wp_qed_core_rocq.api_cmath_pow_simp` (real base positivity flag and exponent `QIKint`/`QIVar`) |
| `#158` | `plugins/wp/src/Cint.ml` (`smp_cmp_with_lsl`) | `Wp_qed_core_rocq.api_smp_cmp_with_lsl`, `sign_gt_zero`, `sign_lt_zero` (real `Sign.get` domain and shift exponents) |
| `#159` | `plugins/wp/src/Cint.ml` (`smp_bitk_positive`) | `Wp_qed_core_rocq.api_smp_bitk_lsr`, `api_smp_bitk_lsl`, `api_smp_bitk_power2` (real bit index `k` and shift/power exponent) |
| `#160` | `plugins/wp/src/Cint.ml` (`smp_eq_with_lsl_cst`) | `Wp_qed_core_rocq.api_smp_eq_with_lsl_cst` (real `Sign.get` of shift operand and integer constants `a1`, `b1`) |
| `#161` | `plugins/wp/src/Cint.ml` (`smp_shift`; `bi_lsl`/`bi_lsr` in the builtin registration; `shift_cap` guard in `smp_bitk_positive`) | `Wp_qed_core_rocq.api_smp_shift_lsl`, `api_smp_shift_lsr`, `shift_cap` (real `Z.t` operand and shift width, preventing `Z.Overflow`) |
| `#163` | `plugins/wp/src/Cfloat.ml` (`round`; new helper `f32_bits_of_float`) | `Wp_qed_core_rocq.api_f32_round_of_real` (real `is_finite` provenance and IEEE-754 float kind) |
| `#166` | `plugins/wp/share/why3/frama_c_wp/cfloat.mlw` (`round_float`, `round_double`, `to_f32_minus_infinity`, `to_f32_plus_infinity`, `to_f64_minus_infinity`, `to_f64_plus_infinity`) | Clamps directed-mode (`RTZ`/`RTN`/`RTP`) overflows to `+/-max_real` matching `Wp_qed_core_rocq.cfloat_of_Z_mode`, and completes `#164` by guarding `to_f32_*_infinity`/`to_f64_*_infinity` on `F32.round RNE x` / `F64.round RNE x` so Z3 cannot derive `False` in the `(max_real, max_real + 0.5 ulp)` gap |
| `#167` | `plugins/wp/src/CodeSemantics.ml` (`float_cond_nonzero`) | `Wp_qed_core_rocq.api_f32_to_bool` (real IEEE-754 32-bit pattern for constant floats and `Cfloat.fneq` with `float_of_real 0.0` for symbolic floats) |
| `#168` | `src/lib/qed/term.ml` + `plugins/wp/src/MemLoader.ml` (`ARRAY_GEN`) | `Wp_qed_core_rocq.api_memloader_2d_get` (real 2D matrix dimensions `(d1, d2)` and index order `(k1, k2)`) |
| `#169` | `plugins/wp/src/MemLoader.ml` (`ARRAY_GEN` `set_builtin_get`) | `Wp_qed_core_rocq.api_memloader_2d_get` (enforces in-bounds guards before reducing `Array_*_access`) |
| `#170` | `plugins/wp/src/MemTyped.ml` (`Chunk.rank`, new `Chunk.to_rocq_chunk` replacing `Chunk.int_rank`, `all_value_chunks`) | `Wp_qed_core_rocq.api_chunk_rank` (collision-free ranks for `CM_S128`/`CM_U128` vs. `CM_F32`/`CM_F64`) |
| `#171` | `plugins/wp/src/MemAddr.ml` (`range_set`) | `Wp_qed_core_rocq.api_memaddr_range` (preserves pointer base offset `offset(a)` on symbolic range sets) |
| `#172` | `plugins/wp/src/MemVar.ml` (`in_range` / `valid_range`) | `Wp_qed_core_rocq.api_memvar_range_check_2d` (checks both outer and inner bounds on 2D `MemVar` arrays) |
| `#173` | `plugins/wp/src/MemVar.ml` (`loc_compare`) | `Wp_qed_core_rocq.api_memvar_loc_lt` (returns `CmpUnknown` rather than `CmpTrue`/`CmpFalse` across distinct bases) |
| `#174` | `plugins/wp/src/MemVar.ml` (`is_always_init_mem`, `load_init`) | `Wp_qed_core_rocq.api_memvar_cref_init` (prevents `CREF` pointees from being hardcoded always initialized) |
| `#175` | `plugins/wp/src/MemTyped.ml` (`valid_obj` / `valid`) | `Wp_qed_core_rocq.api_valid_obj` (preserves full `length_of_object` instead of dropping length to `1`) |
| `#176` | `plugins/wp/src/MemVar.ml` (`valid_base`) | `Wp_qed_core_rocq.api_memvar_valid_base` (rejects write-validity `\valid(&x)` on `const`-qualified local variables) |
| `#177` | `plugins/wp/src/MemTyped.ml` (`Layout.fits`), `cfgWP.ml` (`assign`, `init`) | `Wp_qed_core_rocq.api_layout_fits_typed` (enforces byte offsets, tail padding, and pointer-to-pointer pointee compatibility; `#421` `cfgWP.ml` havocs on rejected cast warnings) |
| `#178` | `plugins/wp/src/MemTyped.ml` (`cast` under `Unsafe`), `cfgWP.ml` (`assign`, `init`) | `Wp_qed_core_rocq.api_typed_cast_sound` (rejects cross-chunk punning under `Typed+cast`; `#421` `cfgWP.ml` havocs on rejected cast warnings) |
| `#179` | `plugins/wp/src/MemAddr.ml` (`int_of_addr`, `addr_of_int`) | `Wp_qed_core_rocq.api_int_of_addr_trunc`, `api_addr_of_int_trunc`, `ptr_modulus` (enforces pointer-width modular arithmetic) |
<!-- END GENERATED: hooks-1 -->

### 3.2 `WpVc_core` (`6` Issues: `#219`, `#220`, `#227`, `#228`, `#230`, `#234`; `#229` by upstream's own fix) via `wp_vc_full.patch`

<!-- BEGIN GENERATED: hooks-2 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- |
| `#219` | `plugins/wp/src/cfgCalculus.ml` (`loop` assigns, `Asm` assigns) | `Wp_vc_core_rocq.api_frame` (computes sound unguarded havoc over all behavior-guarded `assigns` locations) |
| `#220` | `plugins/wp/src/cfgInfos.ml{,i}` (`dead_exit`) | `Wp_vc_core_rocq.api_dead_exit` (prevents indirect calls `WV.Indirect` from being classified as dead-exit) |
| `#227` | `plugins/wp/src/Conditions.ml{,i}`, `Filtering.ml` (`filter`) | `Wp_vc_core_rocq.filter_step` (retains branch guard `WV.Branch` when any dependent branch hypothesis survives) |
| `#228` | `plugins/wp/src/LogicCompiler.ml` (`compile_logic` recursive label params) | `Wp_vc_core_rocq.api_sig` (canonicalizes recursive logic signature label parameters before Why3 emission) |
| `#229` | `plugins/wp/src/TacOverflow.ml` (`select`) | None (the file is replaced by upstream's own fix of the Lower case, upstream commit `bc11f96c56`; it calls no extracted code) |
| `#230` | `plugins/wp/src/TacCongruence.ml` (`compare` on `IDIV_K`/`Ival`, `compare_ratio` on `QDIV`, `equal` on `IDIV_K`; `compare_div` and `EQ` removed) | `Wp_vc_core_rocq.api_tac_congruence` (guards division congruence rules with non-zero divisor and exact divisibility) |
| `#234` | `plugins/wp/src/TacHavoc.ml` (`separated`) | `Wp_vc_core_rocq.api_tac_separated` (adds `EmptyLeft`/`EmptyRight` cases `n <= 0`, `m <= 0` and guards `OverLap` with `0 < n /\ 0 < m`) |
<!-- END GENERATED: hooks-2 -->

### 3.3 `WpRegionWhy3_core` (`15` Issues: `#283`--`#297`, plus `#420`) via `wp_region_memval.patch` and `alias_full.patch`

<!-- BEGIN GENERATED: hooks-3 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) |
| :--- | :--- | :--- |
| `#283` | `plugins/region/src/memory.ml` (`included`), `plugins/wp/src/Factory.ml` (`RegionStatic`) | `Wp_region_why3_core_rocq.prune_fixed` (corrects upward parent-walk depth pruning so `&s.a` is included in `s`, and places structs with pointed-to sub-regions in `MemRegion`) |
| `#284` | `plugins/region/src/code.ml` (`add_formal_aliasing`) | `Wp_region_why3_core_rocq.api_region_may_alias` (unifies unseparated formal pointers lacking explicit `\separated` or user `region` clauses) |
| `#285` | `plugins/region/src/code.ml` (`add_global_inits`) | `Wp_region_why3_core_rocq.api_region_may_alias` (links pointer-typed global initializers `int *g = &x` to their targets) |
| `#286` | `plugins/region/src/code.ml` (`add_exp` on integer/pointer casts) | `Wp_region_why3_core_rocq.api_region_may_alias` with `WR.ERoundTrip` (tracks `uintptr_t` pointer roundtrips) |
| `#287` | `plugins/region/src/code.ml`, `annot.ml` (`add_writes_from`), `MemRegion.ml{,i}`, `RegionAnalysis.ml` | `Wp_region_why3_core_rocq.api_region_may_alias` with `WR.SByteCopy` (propagates pointees across byte-wise copies and contracts; `#420` `MemRegion.frame` guards `global` with `R.is_entry_ptr`) |
| `#288` | `plugins/region/src/annot.ml` (`add_points_to` on `From []`) | `Wp_region_why3_core_rocq.api_contract_may_alias` (links `assigns gp \from \nothing` to address-taken globals) |
| `#289` | `plugins/wp/src/MemVal.ml` (`vset_from_validity`, `separated`, `initialized`) | `Wp_region_why3_core_rocq.vset_of_validity_fixed`, `api_separated`, `api_included`, `api_memval_init` (fixes `Base.Invalid -> VEmpty`, inclusive range bound, `separated` implication/disjunction, and non-constant `initialized`) |
| `#290` | `plugins/region/src/{guards,memory,ranges,fields}.ml`, `plugins/wp/src/MemBytes.ml` | `Wp_region_why3_core_rocq.api_region_node` with `RIntToPtr`, `RField`, `RIncompleteArray` (replaces fatal crashes with sound over-approximation or `Warning.error`) |
| `#291` | `plugins/wp/src/MemZeroAlias.ml` (`object_of_rpath`) | `Wp_region_why3_core_rocq.api_obj_path` (handles pointer-dereference array indexing `p[0]` without crashing) |
| `#292` | `plugins/alias/src/abstract_state.ml` (`call`, `fsucc_opt`, `lhost`) | `Wp_region_why3_core_rocq.api_bind_targets`, `api_alias_fsucc`, `api_alias_lhost_mem` (prevents crashes on mixed-arity indirect calls, array-to-struct casts, and constant addresses) |
| `#293` | `plugins/alias/src/abstract_state.ml` (`assignment`; new helpers `ptr_field_offsets`, `add_field_path`) | `Wp_region_why3_core_rocq.api_may_alias` with `WR.SCopy` (propagates field pointer aliasing across struct copy and initialization) |
| `#294` | `plugins/alias/src/abstract_state.ml` (`lval` offset resolution) | `Wp_region_why3_core_rocq.api_alias_lval_vertex` with `WR.TUnion` (maps overlapping union fields to a shared byte-offset vertex) |
| `#295` | `plugins/alias/src/abstract_state.ml` (`call`) | `Wp_region_why3_core_rocq.api_alias_inst_summary` (preserves global vertex identity across callee summary instantiation) |
| `#296` | `plugins/alias/src/abstract_state.ml` (`is_included`) | `Wp_region_why3_core_rocq.api_alias_incl` (checks full-depth inclusion during loop fixpoint iteration) |
| `#297` | `plugins/alias/src/abstract_state.ml` (`lval` cast/offset resolution) | `Wp_region_why3_core_rocq.api_alias_lval_vertex` with `WR.TStruct` (unifies struct base address with first-member offset-0 cast) |
<!-- END GENERATED: hooks-3 -->

## 4. Newly Discovered Upstream Defects Tracked During Live Wiring

Live drop-in verification uncovered two additional Frama-C `35.0~~dev` soundness bugs that masked `#287` and `#177`/`#178` at the full-binary CLI; both were filed immediately on `Harvester57/Frama-C-verification` per workspace rules and fixed cleanly within `wp_full_v8_patch`:

- **Issue `#420` (`plugins/wp/src/MemRegion.ml:442-458`)**: `MemRegion.Make.frame` assumed `global sigma (e_var m)` (`region(m.base) <= 0`) for every `Value Ptr` chunk including local pointer variables, contradicting `region(L_x) = 1` when a local pointer held the address of another local variable. Fixed by guarding `Value Ptr` with `R.is_entry_ptr region` (`RegionAnalysis.ml`).
- **Issue `#421` (`plugins/wp/src/cfgWP.ml:787-828,1031-1039`)**: `cfgWP.assign` and `cfgWP.init` silently dropped `"Typed Model"` `"Cast with incompatible ..."` warnings caught by `CodeSemantics.exp_protected` whenever the target chunk did not occur in the VC, proving stale values by Qed with zero goal warnings. Fixed by havocing memory (`Sigma.havoc_any ~call:false`) and attaching warnings (`add_warnings`) whenever `assign` or `init` encounters a rejected incompatible cast.

## 5. Residual Unverified Adapter Trust Assumptions

- **AST/term/graph marshaling between Frama-C and the three extracted Rocq cores.** Each hook translates live Frama-C `Qed.Term.term`, `Ctypes.c_object`, `Cil_types.typ`, `Conditions.sequence`, `Region.Memory.node`, `Locations.Zone.t`, or `Alias.Abstract_state.t` structures into the extracted Rocq algebraic types and interprets the verified return value back into Frama-C.
- **Why3 `cfloat.mlw` axiom translation (`#164`, `#166`, `#441`).** `cfloat.mlw` is a Why3 theory consumed by Alt-Ergo and Z3 rather than extracted OCaml code; its `round_float`/`round_double` clamping, `F32.round Rounding.RNE`/`F64.round Rounding.RNE` overflow guards, and `real_0_is_zero_f32`/`real_0_is_zero_f64` `is_finite` guards (`#441`) are mechanically realized and proved against Flocq `4.2.2` in [`../../wp-qed-verified/rocq/WpFloat.v`](../../wp-qed-verified/rocq/WpFloat.v) and [`../../wp-why3-proofcheck/rocq/realizations_float_math/CfloatRealization.v`](../../wp-why3-proofcheck/rocq/realizations_float_math/CfloatRealization.v).
- **Direct OCaml API probe (`#154`--`#156`, `#159`, `#163`, `#179`).** Six internal Qed/WP simplifier defects that are unreachable or masked at the CLI are verified directly against the installed 10-layer `frama-c-wp.core` and `qed` libraries via [`./reproducers/wp_qed_api_probe.ml`](./reproducers/wp_qed_api_probe.ml) loaded with `frama-c -load-module`.
