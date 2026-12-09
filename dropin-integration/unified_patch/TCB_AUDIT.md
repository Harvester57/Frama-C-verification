# Trusted Computing Base Audit: Unified Drop-In Integration v4

This audit summarizes the combined trusted computing base (TCB) when Track 2 Kernel ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)), Engine Hooks ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)), Non-Eva Verified Subsystems ([`../non_eva_patch/verified-non-eva.patch`](../non_eva_patch/verified-non-eva.patch)), the Unified Drop-In v4 layer ([`../v4_patch/apply_v4_patch.sh`](../v4_patch/apply_v4_patch.sh): `lib_reexport`, `parser`, `kernelspec`, `wpbackend`, and `fps` sub-patches), and all eight Track 1 Eva domain plugins ([`../eva_plugins/build.sh`](../eva_plugins/build.sh) + [`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch)) are composed into one Frama-C `35.0~~dev` (`438c6df4c2`) build. It builds on and cites [`../TCB_AUDIT.md`](../TCB_AUDIT.md), [`../engine_patch/TCB_AUDIT.md`](../engine_patch/TCB_AUDIT.md), [`../non_eva_patch/TCB_AUDIT.md`](../non_eva_patch/TCB_AUDIT.md), and [`../v4_patch/TCB_AUDIT.md`](../v4_patch/TCB_AUDIT.md).

## 1. Rocq-Verified Cores (Proved, Zero `Admitted`, Zero Custom Axioms)

Twenty-five extracted OCaml cores are compiled read-only from their verified stage directories (never vendored into `dropin-integration/`):

| Stage | Extracted module | Linked into | Rocq theorems | `Admitted` |
| :--- | :--- | :--- | ---: | ---: |
| [`../../ival-verified/`](../../ival-verified/README.md) | `ival_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 127 | 0 |
| [`../../fval-verified/`](../../fval-verified/README.md) | `fval_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 201 | 0 |
| [`../../builtins-float-verified/`](../../builtins-float-verified/README.md) | `builtins_float_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 84 | 0 |
| [`../../cvalue-verified/`](../../cvalue-verified/README.md) | `cvalue_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 447 | 0 |
| [`../../offsetmap-verified/`](../../offsetmap-verified/README.md) | `offsetmap_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 181 | 0 |
| [`../../model-verified/`](../../model-verified/README.md) | `model_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 327 | 0 |
| [`../../inout-sign-verified/`](../../inout-sign-verified/README.md) | `inout_sign_core_rocq` | `dropin_common.cmxs` | 179 | 0 |
| [`../../equality-verified/`](../../equality-verified/README.md) | `equality_core_rocq` | `dropin_common.cmxs` | 217 | 0 |
| [`../../taint-verified/`](../../taint-verified/README.md) | `taint_core_rocq` | `frama-c.verified_engine_cores` and `dropin_common.cmxs` | 187 | 0 |
| [`../../symbolic-locs-verified/`](../../symbolic-locs-verified/README.md) | `symbolic_locs_core_rocq` | `dropin_common.cmxs` | 166 | 0 |
| [`../../octagons-verified/`](../../octagons-verified/README.md) | `octagons_core_rocq` | `dropin_common.cmxs` | 205 | 0 |
| [`../../gauges-verified/`](../../gauges-verified/README.md) | `gauges_core_rocq` | `dropin_common.cmxs` | 332 | 0 |
| [`../../bitwise-offsm-verified/`](../../bitwise-offsm-verified/README.md) | `bitwise_offsm_rocq` | `dropin_common.cmxs` | 133 | 0 |
| [`../../multidim-glue-verified/`](../../multidim-glue-verified/README.md) | `multidim_glue_rocq` | `dropin_common.cmxs` | 85 | 0 |
| [`../../rte-verified/`](../../rte-verified/README.md) | `rte_core_rocq` | `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`) | 80 | 0 |
| [`../../acsl-typing-verified/`](../../acsl-typing-verified/README.md) | `acsl_typing_core_rocq` | `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`) | 109 | 0 |
| [`../../cil-verified/`](../../cil-verified/README.md) | `cil_core_rocq` | `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`) | 121 | 0 |
| [`../../cil-transform-verified/`](../../cil-transform-verified/README.md) | `cil_transform_core_rocq` | `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`) | 72 | 0 |
| [`../../wp-qed-verified/`](../../wp-qed-verified/README.md) | `wp_qed_core_rocq` | `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`) | 353 | 0 |
| [`../../wp-vc-verified/`](../../wp-vc-verified/README.md) | `wp_vc_core_rocq` | `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`) | 81 | 0 |
| [`../../wp-region-why3-verified/`](../../wp-region-why3-verified/README.md) | `wp_region_why3_core_rocq` | `frama-c.verified_non_eva_cores` (`src/verified_non_eva_cores/`) | 147 | 0 |
| [`../../parser-verified/`](../../parser-verified/README.md) | `parser_core_rocq` | `frama-c.verified_v4_cores` (`src/verified_v4_cores/`) | 264 | 0 |
| [`../../kernel-spec-verified/`](../../kernel-spec-verified/README.md) | `kernel_spec_core_rocq` | `frama-c.verified_v4_cores` (`src/verified_v4_cores/`) | 135 | 0 |
| [`../../wp-backend-verified/`](../../wp-backend-verified/README.md) | `wp_backend_core_rocq` | `frama-c.verified_v4_cores` (`src/verified_v4_cores/`) | 281 | 0 |
| [`../../from-pdg-slicing-verified/`](../../from-pdg-slicing-verified/README.md) | `from_pdg_slicing_core_rocq` | `frama-c.verified_v4_cores` (`src/verified_v4_cores/`) | 195 | 0 |
| **Total** | **25 cores** | **5 isolated compilation units** | **4,709** | **0** |

All extracted modules are audited in their stages for zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references. Note that `multidim_glue_rocq` is self-contained and includes the verified `Multidim_core` types and operations.

### Dual linkage of `Taint_core`

In the unified build, `taint_core_rocq` is compiled once into `frama-c.verified_engine_cores` (linked by Eva for the Mem_exec and trace-partitioning hooks) and once into `dropin_common.cmxs` (loaded by `verified_taint.cmxs`). Both copies are copied byte-for-byte from `taint-verified/rocq/extracted/taint_core_rocq.ml(i)` and share no mutable state; the overlay communicates with `Eva__Engine_taint_hooks` purely through Frama-C `Base.Hptset.t` and integer statement IDs (`int list`), never exchanging core-internal values across the boundary.

## 2. Unverified Boundary Summary

Everything outside the 25 extracted cores above is unverified OCaml/C/Why3 glue and must be trusted:

| Component | Files | Size | Role |
| :--- | ---: | :--- | :--- |
| Track 2 kernel patch ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)) | 13 files in `src/kernel/` | `+574/-32` lines | Delegates `Int_interval`, `Int_val`, `Ival`, `Fval` (`Float_interval.Fc_verified`), `Cvalue.V_Or_Uninitialized`, `Offsetmap`, `Locations`, `Lmap`, `Lmap_bitwise`, and `Base` to `frama-c.verified_cores` |
| Engine taint hooks ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)) | 8 files in `plugins/eva/src/` | `+190/-1` lines | Adds `Engine_taint_hooks`, Mem_exec base extension (`#34`), and post-dominator trace merge (`#48`) |
| Non-Eva verified patch ([`../non_eva_patch/verified-non-eva.patch`](../non_eva_patch/verified-non-eva.patch)) | 23 files across `src/lib/`, `src/kernel/`, `plugins/rte/`, `plugins/wp/` | `+394/-95` lines | Routes RTE, ACSL typing/logic, CIL/CilTransform, and WP/Qed/Why3 defects through `frama-c.verified_non_eva_cores` (re-exported via `src/lib/dune`) |
| Unified v4 verified layer ([`../v4_patch/patches/`](../v4_patch/TCB_AUDIT.md): `lib_reexport`, `parser`, `kernelspec`, `wpbackend`, `fps`) | 57 files (52 disjoint + 5 layered on `non_eva_patch`) | `+2,858/-870` lines | Routes Parser (`#331`--`#341`), KernelSpec (`#212`--`#215`, `#222`--`#226`), WpBackend (`#299`--`#310`), and From/PDG/Slicing/Sparecode/Impact/Scope (`#311`--`#330`) through `frama-c.verified_v4_cores` (93 distinct Rocq core symbols) |
| Shared plugin glue and profiler ([`../eva_plugins/common/dropin_glue.ml`](../eva_plugins/common/dropin_glue.ml), [`../eva_plugins/common/dropin_profile.ml`](../eva_plugins/common/dropin_profile.ml)) | 2 `.ml` files | 117 lines | Identifier interning, location flattening, and exit-time `Gc.quick_stat` logging |
| Track 1 domain adapters (`verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_taint`, `verified_octagon`, `verified_gauges`, `verified_bitwise`, `verified_multidim`) | 8 `.ml` files | 6,481 lines | Eva `Domain` / `Domain_functor` / `Abstractions.Hooks` wrappers around the 8 domain cores (`371 + 783 + 744 + 1,014 + 1,309 + 592 + 877 + 791` lines) |
| Build-time taint overlay ([`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch)) | 1 patch on copy of `verified_taint.ml` | `+9/-0` lines | Calls `Eva__Engine_taint_hooks.record_logic_written` and `register_assume_probe Domain.key` |
| Arithmetic and rounding shims | 3 files (`zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c`) | shared | Maps Rocq `Z` to Zarith and IEEE-754 directed rounding to C99 `fesetround` stubs with save/restore hygiene |

Total patched upstream Frama-C footprint: **96 distinct upstream files** across 4 layers (0 overlap between `v4_patch` and `kernel_patch`/`engine_patch`; 0 pairwise overlap among the 5 `v4_patch` sub-patches; 5 files cleanly layered between `v4_patch` and `non_eva_patch`). Total unverified plugin OCaml footprint: **6,598 lines** + **9 overlay lines**.

## 3. Cross-Layer Resolution and Open Limitations

1. **Cross-layer interaction closure (`107/107` simultaneous 8-domain cases sound):**
   - `verified-equality` preserves `!\dangling` and `\initialized` alarms (`#198`, `Alarmset.all`).
   - `verified-multidim` evaluates full `PlusPI` pointer expressions when index expressions have no symbolic linear bound, erases whole touched bases in `logic_assign` for multi-byte builtins (`memcpy`/`memset`), and returns `api_glue_cm_top` on both `start_call` and `finalize_call` for recursive calls.
   - All `107` simultaneous 8-domain cases pass with `0` crashes, `0` soundness regressions, `0` tracked interactions, and `0` control differences even with all 25 cores active simultaneously.
2. **Remaining native code and external solvers:**
   - Unpatched Eva engine plumbing (outside `#34`/`#48`), unpatched `Offsetmap`/`Lmap`/`Cvalue` helper functions, Why3/Alt-Ergo/Z3 external solvers, OCaml `5.5.2`, `ocamllex`, `menhir`, `gcc -E`, Zarith `1.14`, and out-of-scope upstream modules (enumerated in [`../non_eva_patch/TCB_AUDIT.md`](../non_eva_patch/TCB_AUDIT.md) and [`../v4_patch/TCB_AUDIT.md`](../v4_patch/TCB_AUDIT.md)) remain in the TCB.
3. **Measurement harness asymmetry noted explicitly:**
   - Native corpus baselines load only `dropin_profile.cmxs`, while unified overlaid plugin runs load `dropin_profile.cmxs`, `dropin_common.cmxs`, and all eight verified `.cmxs` adapters; `cvalue,verified-multidim` is measured against native `cvalue` and the full 8-domain verified stack against the 7-domain native stack because native `multidim` aborts on recursive benchmarks (`b11`, `b12`, `b13`).
