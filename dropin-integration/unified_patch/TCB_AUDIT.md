# Trusted Computing Base Audit: Unified Drop-In Integration v2

This audit summarizes the combined trusted computing base (TCB) when Track 2 ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)), Engine Hooks ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)), and all six Track 1 Eva domain plugins ([`../eva_plugins/build.sh`](../eva_plugins/build.sh) + [`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch)) are composed into one Frama-C `35.0~~dev` (`438c6df4c2`) build. It builds on and cites the layer-specific audits in [`../TCB_AUDIT.md`](../TCB_AUDIT.md) and [`../engine_patch/TCB_AUDIT.md`](../engine_patch/TCB_AUDIT.md).

## 1. Rocq-Verified Cores (Proved, Zero `Admitted`, Zero Custom Axioms)

Ten extracted OCaml cores are compiled read-only from their verified stage directories (never vendored into `dropin-integration/`):

| Stage | Extracted module | Linked into | Rocq theorems | `Admitted` |
| :--- | :--- | :--- | ---: | ---: |
| [`../../ival-verified/`](../../ival-verified/README.md) | `ival_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 127 | 0 |
| [`../../fval-verified/`](../../fval-verified/README.md) | `fval_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 201 | 0 |
| [`../../builtins-float-verified/`](../../builtins-float-verified/README.md) | `builtins_float_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 84 | 0 |
| [`../../cvalue-verified/`](../../cvalue-verified/README.md) | `cvalue_core_rocq` | `frama-c.verified_cores` (`src/verified_cores/`) | 447 | 0 |
| [`../../inout-sign-verified/`](../../inout-sign-verified/README.md) | `inout_sign_core_rocq` | `dropin_common.cmxs` | 179 | 0 |
| [`../../equality-verified/`](../../equality-verified/README.md) | `equality_core_rocq` | `dropin_common.cmxs` | 217 | 0 |
| [`../../taint-verified/`](../../taint-verified/README.md) | `taint_core_rocq` | `frama-c.verified_engine_cores` and `dropin_common.cmxs` | 187 | 0 |
| [`../../symbolic-locs-verified/`](../../symbolic-locs-verified/README.md) | `symbolic_locs_core_rocq` | `dropin_common.cmxs` | 166 | 0 |
| [`../../octagons-verified/`](../../octagons-verified/README.md) | `octagons_core_rocq` | `dropin_common.cmxs` | 205 | 0 |
| [`../../gauges-verified/`](../../gauges-verified/README.md) | `gauges_core_rocq` | `dropin_common.cmxs` | 332 | 0 |
| **Total** | **10 cores** | **3 isolated compilation units** | **2,145** | **0** |

All extracted modules are audited in their stages for zero `Obj.magic`, zero `assert false`, zero physical equality (`==`), and zero mutable references.

### Dual linkage of `Taint_core`

In the unified build, `taint_core_rocq` is compiled once into `frama-c.verified_engine_cores` (linked by Eva for the Mem_exec and trace-partitioning hooks) and once into `dropin_common.cmxs` (loaded by `verified_taint.cmxs`). Both copies are copied byte-for-byte from `taint-verified/rocq/extracted/taint_core_rocq.ml(i)` and share no mutable state; the overlay communicates with `Eva__Engine_taint_hooks` purely through Frama-C `Base.Hptset.t` and integer statement IDs (`int list`), never exchanging core-internal values across the boundary.

## 2. Unverified Boundary Summary

Everything outside the 10 extracted cores above is unverified OCaml/C glue and must be trusted:

| Component | Files | Size | Role |
| :--- | ---: | :--- | :--- |
| Track 2 kernel patch ([`../kernel_patch/verified-kernel.patch`](../kernel_patch/verified-kernel.patch)) | 7 files in `src/kernel/` | `+417/-20` lines | Delegates `Int_interval`, `Int_val`, `Ival`, and binary32/binary64 `Fval` (`Float_interval.Fc_verified`) to `frama-c.verified_cores` (`Ival_core`, `Fval_core`, `BuiltinsFloat_core`, `Cvalue_core`) |
| Engine taint hooks ([`../engine_patch/verified-engine.patch`](../engine_patch/verified-engine.patch)) | 8 files in `plugins/eva/src/` | `+190/-1` lines | Adds `Engine_taint_hooks` (assume-probe registry and logic-written base table), Mem_exec base extension (`#34`), and post-dominator trace merge (`#48`) |
| Shared plugin glue and profiler ([`../eva_plugins/common/dropin_glue.ml`](../eva_plugins/common/dropin_glue.ml), [`../eva_plugins/common/dropin_profile.ml`](../eva_plugins/common/dropin_profile.ml)) | 2 `.ml` files | 117 lines | Identifier interning, location flattening, and exit-time `Gc.quick_stat` logging |
| Track 1 domain adapters (`verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_taint`, `verified_octagon`, `verified_gauges`) | 6 `.ml` files | 4,813 lines | Eva `Domain` / `Domain_functor` wrappers around the 6 domain cores (`371 + 783 + 744 + 1,014 + 1,309 + 592` lines) |
| Build-time taint overlay ([`../engine_patch/verified-taint-overlay.patch`](../engine_patch/verified-taint-overlay.patch)) | 1 patch on copy of `verified_taint.ml` | `+9/-0` lines | Calls `Eva__Engine_taint_hooks.record_logic_written` and `register_assume_probe Domain.key` |
| Arithmetic and rounding shims | 3 files (`zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c`) | shared | Maps Rocq `Z` to Zarith and IEEE-754 directed rounding to C99 `fesetround` stubs with save/restore hygiene |

Total patched upstream Frama-C footprint: **15 disjoint files** (`+607/-21` lines). Total unverified plugin OCaml footprint: **4,930 lines** + **9 overlay lines**.

## 3. Cross-Layer Resolution and Open Limitations

1. **Resolution of cross-layer defect [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) (`equality` `coop_eval` / `Alarmset.all`).**
   - Applying [`../../eva-glue-verified/patches/fix_198_and_adapters.patch`](../../eva-glue-verified/patches/fix_198_and_adapters.patch) to [`../eva_plugins/verified_equality/verified_equality.ml`](../eva_plugins/verified_equality/verified_equality.ml) replaces the unverified `Alarmset.none` return in `coop_eval` with `Alarmset.all` (neutral for `Domain_product`'s `Alarmset.inter`, proved sound by `EvaGlue_core` theorems `eq_coop_fixed_sound` and `fixed_eq_coop_eval_preserves_alarms`).
   - All `89` simultaneous full-stack cases (with all six verified plugins + Track 2 kernel + Engine hooks active) pass with `0` crashes, `0` soundness regressions, and `0` tracked cross-layer interactions, including `59-free-dangling`, `198-eq-free`, and `198-eq-scope`.
2. **Engine and remaining Cvalue plumbing remain native.**
   - Outside the two hooked taint decisions (`#34`, `#48`) and the Track 2 kernel abstractions (`Int_interval`, `Int_val`, `Ival`, `Fval`), Eva's abstract interpreter, `Cvalue.V` (`Base.Hptmap` / `Origin.t`), `Cvalue_forward`, `Cvalue_backward`, `Offsetmap`, `Domain_product`, `Dominators.postdominates`, and C expression evaluation remain unverified native OCaml.
   - All assumptions documented in [`../TCB_AUDIT.md`](../TCB_AUDIT.md) (Sections 3-7, including `verified-octagon` and `verified-gauges` adapter notes in [`../eva_plugins/verified_octagon/NOTES.md`](../eva_plugins/verified_octagon/NOTES.md) and [`../eva_plugins/verified_gauges/NOTES.md`](../eva_plugins/verified_gauges/NOTES.md)) and [`../engine_patch/TCB_AUDIT.md`](../engine_patch/TCB_AUDIT.md) continue to apply.
3. **Overlay build order and dynlink determinism.**
   - [`./run_unified_dropin.sh`](./run_unified_dropin.sh) compiles `verified_sign`, `verified_equality`, `verified_symbolic_locs`, `verified_octagon`, and `verified_gauges` via [`../eva_plugins/build.sh`](../eva_plugins/build.sh) and then builds overlaid `verified_taint` (plus `dropin_common.cmxs` and `dropin_profile.cmxs`) into the same directory via [`../engine_patch/build_overlay_plugin.sh`](../engine_patch/build_overlay_plugin.sh), then verifies that all eight `.cmxs` modules dynlink together in one `frama-c -load-module` call.
4. **Measurement harness asymmetry noted explicitly.**
   - In the C99 corpus comparison, native baselines (`cvalue`, `cvalue,taint`, `cvalue,octagon`, `cvalue,gauges`, and native 6-domain stack) load only `dropin_profile.cmxs`, while the unified overlaid plugin runs load `dropin_profile.cmxs`, `dropin_common.cmxs`, and all six verified `.cmxs` adapters. Measured overheads therefore include full real-world plugin dynlink startup cost.
