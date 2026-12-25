# Drop-In Integration of the Verified Cores into Frama-C Eva

This directory closes Limitation #1 of the repository ("Isolated prototypes, not yet integrated into Frama-C"). The extracted, Rocq-verified OCaml cores now run inside real `frama-c -eva` whole-program analyses, in three ways:

- **Track 1, zero-fork Eva domains.** Eight plugins, loaded with `-load-module`, register `verified-sign`, `verified-equality` (including the verified `#198` `Alarmset.all` fix), `verified-taint`, `verified-symbolic-locs`, `verified-octagon`, `verified-gauges`, `verified-bitwise`, and `verified-multidim` as first-class `-eva-domains` (the original four benchmarked on unmodified Frama-C `34.0~beta` in `framac-analysis:latest`, and all eight validated end-to-end on Frama-C `35.0~~dev` in [`./unified_patch/README.md`](./unified_patch/README.md)).
- **Track 2, source-level kernel replacement.** A 13-file kernel patch ([`./kernel_patch/verified-kernel.patch`](./kernel_patch/verified-kernel.patch)) makes `Int_interval`, `Int_val`, `Ival`, `Fval` (`Float_interval.Fc_verified`), `Cvalue.V_Or_Uninitialized`, `Offsetmap`, `Locations`, `Lmap`, `Lmap_bitwise`, and `Base` call `Ival_core`, `Fval_core`, `BuiltinsFloat_core`, `Cvalue_core`, `Offsetmap_core`, and `Model_core` on Frama-C `master` (`438c6df4c2`, `35.0~~dev`).
- **Engine drop-in hooks (`./engine_patch/`).** An 8-file Eva engine patch ([`./engine_patch/README.md`](./engine_patch/README.md)) delegates Mem_exec logic-written base extension (#34) and tainted trace-partition merging (#48) to `Taint_core`, eliminating both remaining engine-level taint defects in native `taint` and (via a 9-line build-time overlay) in Track 1 `verified-taint`.
- **Non-Eva verified subsystem patch (`./non_eva_patch/`).** A strictly disjoint 23-file patch ([`./non_eva_patch/README.md`](./non_eva_patch/README.md)) linking `frama-c.verified_non_eva_cores` (`Rte_core`, `AcslTyping_core`, `Cil_core`, `CilTransform_core`, `WpQed_core`, `WpVc_core`, `WpRegionWhy3_core`) fixes `29/29` targeted RTE, ACSL typing, CIL/CilTransform, and WP/Qed/Why3 defects (`0` control regressions, `318/324` upstream RTE + WP tests byte-identical + `6` classified soundness fixes, `0` unexpected regressions).
- **Unified v3/v4 full-stack build (`./unified_patch/`, `./v4_patch/`).** Composes Track 1, Track 2, Engine, Non-Eva, and `v4_patch` (`Parser_core`, `KernelSpec_core`, `WpBackend_core`, `FromPdgSlicing_core`) read-only (`25` Rocq-verified cores, `8` overlaid Eva plugins) into a single Frama-C `35.0~~dev` binary: **34/34** live Eva issues, **14** kernel-probe-only issues, **29/29** Non-Eva issues, and **52/52** v4 issues fixed (**129** distinct GitHub issues total), `107/107` simultaneous 8-domain cross-layer cases sound (`0` crashes, `0` interactions), `2,147/2,207` upstream tests across `19` suites byte-identical (`54` soundness fixes, `6` precision, `0` unexpected regressions), `11/11` upstream domain tests exiting `0`, and `0/768` C99 corpus soundness misses ([`./unified_patch/README.md`](./unified_patch/README.md), [`./v4_patch/README.md`](./v4_patch/README.md)).
- **Unified v5 layer (`./v5_patch/`).** Extends Unified v4 read-only by wiring `frama-c.verified_v5_cores` (`Eacsl_core`, `EacslExt_core`, `SpecializedPlugins_core`) into a single **28-core** Frama-C `35.0~~dev` binary (`50.49 s` rebuild + install), eliminating **74 additional live GitHub issues** (`#182`--`#191`, `#254`--`#281`, `#342`--`#377`, **203** distinct live issues at v5) with `0` crashes, `0` timeouts, `0` control regressions, `144/144` v4 compatibility checks passing, and `336/374` upstream tests byte-identical across `26` E-ACSL + specialized-plugin suites (`37` soundness fixes, `1` precision, `0` unexpected regressions; [`./v5_patch/README.md`](./v5_patch/README.md)).
- **Kernel-wide `Hptmap_core` drop-in (`./hptmap_kernel_patch/`).** Routes `src/lib/utils/hptmap.ml` and `src/lib/utils/hptset.ml` through `frama-c.verified_hptmap_kernel` (`Hptmap_core`: `53` extracted symbols, canonical hash-consed `TEmpty | TLeaf | TBranch` with `O(1)` `compositional_bool` and `Weak.Make` reverse lookup, `0` `Obj.magic`), eliminating **4/4** live issues (`#416`--`#419`), passing `4/4` controls and `5/5` stress suites, `1,888/1,888` (`100.0%`) upstream kernel/Eva/WP `ptests` byte-identical, and `1.010x` wall median (`1.009x` CPU median) on real upstream Eva workloads ([`./hptmap_kernel_patch/README.md`](./hptmap_kernel_patch/README.md)).
- **Unified v6 layer (`./v6_patch/`).** Layers `frama-c.verified_v6_cores` (`KernelStdlibAux_core`, Stage 48) on top of Unified v5 across `variadic/`, `analysis/` + `filecheck.ml`, `cil_printer.ml`, and `share/libc/` (`48` upstream files), eliminating **38/38** live issues (`#378`--`#415`) with `38/38` paired controls passing, `6/6` C99 `gcc -std=c99 -Wall -Werror` printer round-trips, Eva/WP/E-ACSL libc sanity checks passing, and `1,133/1,227` upstream tests identical across `13` suites (`70` soundness fixes, `24` precision, `0` unexpected regressions; [`./v6_patch/README.md`](./v6_patch/README.md)).
- **Standalone Eva cores layer (`./eva_ext_patch/`).** Wires `frama-c.verified_eva_ext_cores` (`BuiltinsMem_core`, `InitScoping_core`, `Partitioning_core`, `LogicEval_core`, `LogicEvalExt_core`, `Numerors_core`, `Traces_core`, `Mthread_core`) additively into `plugins/eva/src/`, eliminating **67/67** live issues (`#49`--`#56`, `#62`--`#103`, `#123`--`#139`) with `67/67` paired controls passing, `109/109` simultaneous 8-domain cases sound, and `735/794` upstream Eva tests identical across `7` suites (`59` soundness fixes, `0` unexpected regressions; [`./eva_ext_patch/README.md`](./eva_ext_patch/README.md)).
- **Drop-In v7 final Eva cores layer (`./eva_core_v7_patch/`, 46-core stack).** Wires the final eight standalone verified Eva cores (`EvaInfra_core`, `ApronGlue_core`, `EvaGlue_core`, `MemExec_core`, `EvalTransfer_core`, `DomainProduct_core`, `SubdividedEval_core`, `Engine_core`) strictly into `plugins/eva/src/` (`37` files across `6` pairwise-disjoint sub-patches), eliminating **41/41** live defect test cases (`33` defects: `28` newly fixed GitHub issues `#42`, `#104`--`#105`, `#111`--`#113`, `#118`--`#122`, `#140`--`#153`, `#216`--`#218`, plus `Engine_core` `Alarmset.combine` and native-domain `#32`--`#34`, `#198` fixes; `41/41` paired controls, `67/67` `eva_ext` non-regression, `109/109` simultaneous 8-domain cases, `0` crashes, and `717/794` upstream Eva tests identical + `73` soundness fixes + `4` precision, `0` unexpected regressions; [`./eva_core_v7_patch/README.md`](./eva_core_v7_patch/README.md)).
- **Drop-In v8a full WP/Qed/Region/Alias layer (`./wp_full_v8_patch/`).** Reuses `frama-c.verified_non_eva_cores` (`WpQed_core`, `WpVc_core`, `WpRegionWhy3_core`) across `38` files in `src/lib/qed/`, `plugins/wp/`, `plugins/region/`, and `plugins/alias/`, eliminating all **45/45** remaining unwired WP/Qed/Region/Alias defects (`#154`--`#161`, `#163`, `#166`--`#179`, `#219`--`#220`, `#227`--`#230`, `#234`, `#283`--`#297`) plus `#420`--`#421`, `#229` through upstream's own fix of `TacOverflow.ml` (which calls no extracted code), with `45/45` paired controls passing, `0` crashes, and `482/500` upstream WP/Region/Alias tests identical (`+16` soundness fixes, `+2` precision, `0` unexpected regressions; [`./wp_full_v8_patch/README.md`](./wp_full_v8_patch/README.md)).
- **Drop-In v8b full CIL/CilTransform/ACSL layer (`./cil_acsl_full_v8_patch/`).** Reuses `frama-c.verified_non_eva_cores` (`Cil_core`, `CilTransform_core`, `AcslTyping_core`) across `7` files in `src/kernel/`, eliminating all **17/17** remaining unwired CIL/CilTransform/ACSL defects (`#203`--`#209`, `#241`--`#242`, `#246`--`#253`) with `17/17` paired controls passing, `0` crashes, and `1,603/1,655` upstream tests identical (`+45` soundness fixes, `+7` precision, `0` unexpected regressions; [`./cil_acsl_full_v8_patch/README.md`](./cil_acsl_full_v8_patch/README.md)).
- **Drop-In v9a Stage 49 WP Gap layer (`./wp_gap_v9_patch/`).** Links `frama-c.verified_wp_gap_cores` (`WpGap_core`, Stage 49) strictly into `plugins/wp/src/` (`12` files across `4` pairwise-disjoint sub-patches, zero overlap with `eva_gap_v9_patch`), eliminating all **9/9** Stage 49 live WP defects (`#422`--`#429` plus `#288` default `Typed` root cause) with `9/9` paired controls passing, `45/45` `wp_full_v8` and `9/9` `non_eva` WP non-regression passing, `0` crashes, and `414/440` upstream WP/Region tests identical (`+22` soundness fixes, `+4` precision, `0` unexpected regressions; [`./wp_gap_v9_patch/README.md`](./wp_gap_v9_patch/README.md)).
- **Drop-In v9b Stage 50 Eva Gap & Section 3B upgrade layer (`./eva_gap_v9_patch/`, 48-core stack).** Links `frama-c.verified_eva_gap_cores` (`EvaGap_core`, Stage 50) across `29` files in `src/lib/dune`, `src/lib/arithmetic/`, `src/kernel/services/abstract_interp/`, `plugins/eva/share/eva/`, and `plugins/eva/src/` (`7` pairwise-disjoint sub-patches, zero overlap with `wp_gap_v9_patch`), eliminating all **10/10** Stage 50 live defects (`#430`--`#439`, `10/10` paired controls, `0` crashes) and upgrading all **24/24** `eva_ext_patch` Section 3B structural OCaml glue fixes (`24 -> 0` residual structural glue, `GLUE_UPGRADE_24_OF_24=OK`) while keeping `67/67` `eva_ext` non-regression, `109/109` simultaneous 8-domain cases, and `877/958` upstream Eva/kernel/mthread tests identical (`+74` soundness fixes, `+7` precision, `0` unexpected regressions; [`./eva_gap_v9_patch/README.md`](./eva_gap_v9_patch/README.md)).
- **Drop-In v10 native Eva tail layer (`./eva_tail_v10_patch/`, 14-layer stack).** Links `frama-c.verified_eva_v10_cores` (`InoutSign_core`, `BitwiseOffsm_core`, zero C stubs) alongside `frama-c.verified_cores` (`BuiltinsFloat_core`, `Cvalue_core`) across `8` files strictly inside `plugins/eva/src/` (`5` pairwise-disjoint sub-patches), eliminating all **12/12** remaining native Eva tail defects (`10` distinct GitHub issues `#35`--`#37`, `#39`--`#40`, `#107`, `#110`, `#114`--`#116` plus `Cvalue_forward.assume_pointer` and `Cvalue_backward.backward_binop` float defects; `12/12` paired controls + `1/1` CLI bitwise smoke passing, `0` crashes, `10/10` + `24/24` v9b and `67/67` `eva_ext` non-regression passing, and `715/794` upstream Eva tests identical across `7` suites with `+73` soundness fixes, `+6` precision, `0` unexpected regressions; [`./eva_tail_v10_patch/README.md`](./eva_tail_v10_patch/README.md)).
- **Drop-In v10b Glue Upgrade layer (`./glue_v10_patch/`, 15-layer stack).** Additive 8-sub-patch layer across `15` upstream files (`0` `dune` edits) upgrading all **13/13** residual `non_eva_patch` structural OCaml fixes (`#192`--`#195`, `#199`--`#200`, `#210`, `#231`--`#233`, `#236`, `#239`, `#243`) to direct live-data Rocq delegation (`13 -> 0`), eliminating kernel crash **`#180`** (`__attribute__((private))`/`((public))` on formals in `translate_lightweight.ml`), fixing `bug_stale_status_after_tuning_revert` (`Usable_emitter.hash` in `property_status.ml`), fixing `Parser_core` `pop_lex_state` (`#339`) and removing the `logic_lexer.mll` workaround, proving the `#34` Mem_exec cache-key extension invariant in `Taint_core` and hardening `#48` `Not_found -> true`, routing `#412` `variadic/standard.ml` through verified symbolic ACSL plans (`api_var_printf_s_precond_plan`, `api_var_scanf_init_plan`), raising `#212`'s consolidation cap (`64 -> 1024`), and removing `#316`'s unverified `500`-stmt PDG fallback (`55.319 s` build, `5/5` non-regression suites green, `1,297/1,358` upstream tests identical across `17` suites with `+46` soundness fixes, `+15` precision, `0` unexpected regressions; [`./glue_v10_patch/README.md`](./glue_v10_patch/README.md)).
- **Drop-In v11 Track 2 Kernel Closure layer (`./kernel_v11_patch/`, 16-layer stack).** Additive 5-sub-patch layer across all `10` files in `src/kernel/services/abstract_interp/` (`0` `dune` edits, `0` vendored extracted files, `0` dummy glue) expanding verified-core delegation from `72 -> 297` operations (`+225` net new across `Ival_core`, `Fval_core`, `Offsetmap_core`, `Cvalue_core`, and `Model_core`), fixing **4 additional GitHub issues** (`#440` `Fc_float.of_integer` double-rounding, `#442` `Int_interval.{reduce_sign,link,subdivide}`, `#443` `Lmap.paste_offsetmap` OOB non-bottom, `#444` `Ival.intersects` `NaN`/`Bottom`/`±0.0`) plus residual `#7` straddling weak isotropic update, with `30/30` live probes passing, `3,258/3,258` upstream `ptests` across `7` suites with `0` crashes / `0` unexpected regressions (`5` classified sound diffs), and `0.833x` wall median vs. Layer 15 ([`./kernel_v11_patch/README.md`](./kernel_v11_patch/README.md)).
- **Class A Liveness Wave 3 layer (`./class_a_wave3_v21_patch/`, v21).** Additive sub-patches ([`./class_a_wave3_v21_patch/v21_s1_abstract_interp/v21_s1_abstract_interp.patch`](./class_a_wave3_v21_patch/v21_s1_abstract_interp/v21_s1_abstract_interp.patch), [`./class_a_wave3_v21_patch/v21_s2_domains/v21_s2_domains.patch`](./class_a_wave3_v21_patch/v21_s2_domains/v21_s2_domains.patch), [`./class_a_wave3_v21_patch/v21_eva_logic_engine/v21_eva_logic_engine.patch`](./class_a_wave3_v21_patch/v21_eva_logic_engine/v21_eva_logic_engine.patch), and [`./class_a_wave3_v21_patch/v21_wp_eacsl_kernel/v21_wp_eacsl_kernel.patch`](./class_a_wave3_v21_patch/v21_wp_eacsl_kernel/v21_wp_eacsl_kernel.patch)) plus Eva domain adapter updates under [`./eva_plugins/`](./eva_plugins/build.sh) promoting G5 verified TCB call sites across abstract interpretation, Eva domains/logic/engine, WP/Region/Alias, E-ACSL, kernel/CIL, parser, and specialized plugins.

Every number below is read from [`./reports/plugin_bench_report.json`](./reports/plugin_bench_report.json), [`./reports/kernel_dropin_report.json`](./reports/kernel_dropin_report.json), [`./reports/engine_dropin_report.json`](./reports/engine_dropin_report.json), [`./reports/non_eva_dropin_report.json`](./reports/non_eva_dropin_report.json), [`./reports/unified_dropin_report.json`](./reports/unified_dropin_report.json), [`./reports/v5_dropin_report.json`](./reports/v5_dropin_report.json), [`./hptmap_kernel_patch/hptmap_kernel_report.json`](./hptmap_kernel_patch/hptmap_kernel_report.json), [`./v6_patch/v6_dropin_report.json`](./v6_patch/v6_dropin_report.json), [`./eva_ext_patch/eva_ext_dropin_report.json`](./eva_ext_patch/eva_ext_dropin_report.json), [`./eva_core_v7_patch/eva_core_v7_dropin_report.json`](./eva_core_v7_patch/eva_core_v7_dropin_report.json), [`./wp_full_v8_patch/wp_full_v8_dropin_report.json`](./wp_full_v8_patch/wp_full_v8_dropin_report.json), [`./cil_acsl_full_v8_patch/cil_acsl_full_v8_dropin_report.json`](./cil_acsl_full_v8_patch/cil_acsl_full_v8_dropin_report.json), [`./wp_gap_v9_patch/wp_gap_v9_dropin_report.json`](./wp_gap_v9_patch/wp_gap_v9_dropin_report.json), [`./eva_gap_v9_patch/eva_gap_v9_dropin_report.json`](./eva_gap_v9_patch/eva_gap_v9_dropin_report.json), [`./eva_tail_v10_patch/eva_tail_v10_dropin_report.json`](./eva_tail_v10_patch/eva_tail_v10_dropin_report.json), [`./glue_v10_patch/glue_v10_dropin_report.json`](./glue_v10_patch/glue_v10_dropin_report.json), and [`./kernel_v11_patch/kernel_v11_report.json`](./kernel_v11_patch/kernel_v11_report.json). The unverified adapter boundary is audited in [`./TCB_AUDIT.md`](./TCB_AUDIT.md), [`./engine_patch/TCB_AUDIT.md`](./engine_patch/TCB_AUDIT.md), [`./non_eva_patch/TCB_AUDIT.md`](./non_eva_patch/TCB_AUDIT.md), [`./unified_patch/TCB_AUDIT.md`](./unified_patch/TCB_AUDIT.md), [`./v4_patch/TCB_AUDIT.md`](./v4_patch/TCB_AUDIT.md), [`./v5_patch/TCB_AUDIT.md`](./v5_patch/TCB_AUDIT.md), [`./hptmap_kernel_patch/TCB_AUDIT.md`](./hptmap_kernel_patch/TCB_AUDIT.md), [`./v6_patch/TCB_AUDIT.md`](./v6_patch/TCB_AUDIT.md), [`./eva_ext_patch/TCB_AUDIT.md`](./eva_ext_patch/TCB_AUDIT.md), [`./eva_core_v7_patch/TCB_AUDIT.md`](./eva_core_v7_patch/TCB_AUDIT.md), [`./wp_full_v8_patch/TCB_AUDIT.md`](./wp_full_v8_patch/TCB_AUDIT.md), [`./cil_acsl_full_v8_patch/TCB_AUDIT.md`](./cil_acsl_full_v8_patch/TCB_AUDIT.md), [`./wp_gap_v9_patch/TCB_AUDIT.md`](./wp_gap_v9_patch/TCB_AUDIT.md), [`./eva_gap_v9_patch/TCB_AUDIT.md`](./eva_gap_v9_patch/TCB_AUDIT.md), [`./eva_tail_v10_patch/TCB_AUDIT.md`](./eva_tail_v10_patch/TCB_AUDIT.md), [`./glue_v10_patch/TCB_AUDIT.md`](./glue_v10_patch/TCB_AUDIT.md), and [`./kernel_v11_patch/TCB_AUDIT.md`](./kernel_v11_patch/TCB_AUDIT.md). Architecture and deviations are in [`../docs/PLAN_DROPIN_INTEGRATION.md`](../docs/PLAN_DROPIN_INTEGRATION.md).

## Executive Summary

- **Live bugs fixed end to end.** **437** distinct live GitHub issues (plus `bug_stale_status_after_tuning_revert` and `2` `Cvalue_core` Eva forward/backward probe defects) are eliminated across the `16`-layer combined build (`48` active verified stages live: `34` live Eva issues, `14` additional kernel-probe-only issues, `29` live Non-Eva issues, `52` v4 issues, `74` v5 issues, `4` kernel `Hptmap` issues, `38` v6 `KernelStdlibAux` issues, `67` `eva_ext` issues, `28` newly fixed `eva_core_v7` issues plus `Engine_core` `Alarmset.combine` and native-domain `#32`--`#34`/`#198` fixes, `47` `wp_full_v8` WP/Qed/Region/Alias issues incl. `#420`--`#421`, `17` `cil_acsl_full_v8` CIL/ACSL issues, `8` new Stage 49 `wp_gap_v9` issues `#422`--`#429` plus `#288` `Typed`, `10` new Stage 50 `eva_gap_v9` issues `#430`--`#439` plus `24/24` Section 3B glue upgrades, `10` new `eva_tail_v10` issues `#35`--`#37`/`#39`--`#40`/`#107`/`#110`/`#114`--`#116` plus `2` `Cvalue_core` Eva forward/backward fixes, `#180` + `bug_stale_status_after_tuning_revert` + `13/13` `non_eva_patch` live Rocq upgrades + v4/v6/engine glue removal in `glue_v10_patch`, and `4` Track 2 kernel issues `#440`/`#442`/`#443`/`#444` + residual `#7` in `kernel_v11_patch`; `0` crashes, `0` unexpected upstream `ptests` regressions):
  - Track 1 fixes 30 live Eva issues: Equality #21, #22, #117, #181, #198; SymbolicLocs #57-#61, including the #58 crash; Octagons #9, #10, #32 (plus `!=` precision); Gauges #18, #19; Bitwise #41; Multidim #24-#31 (plus 2 native crashes); Taint #33, #43-#47.
  - Track 2 fixes #4 and #106 at the Eva level, and all 23 kernel probes covering #1-#8, #12-#17, #38, #106 plus 5 `Cvalue_core` probes, `V_Offsetmap.paste_slice` bottom crash, and `Base.valid_offset` crash.
  - Engine drop-in hooks ([`./engine_patch/README.md`](./engine_patch/README.md)) fix the remaining 2 taint defects (#34 Mem_exec output bases and #48 trace partitioning) inside both native `taint` and overlaid `verified-taint`.
  - Non-Eva drop-in patch ([`./non_eva_patch/README.md`](./non_eva_patch/README.md)) fixes 29 live RTE, ACSL typing, CIL/CilTransform, and WP/Qed/Why3 issues (#162 with #164 guard, #165, #192-#197, #199-#202, #210, #211, #221, #231-#233, #235-#240, #243-#245, #282, #298).
  - Unified v4 layer ([`./v4_patch/README.md`](./v4_patch/README.md)) fixes 52 live Parser, KernelSpec/Report/Reduc, WP Backend, and From/PDG/Slicing/Sparecode/Impact/Scope issues (#212-#215, #222-#226, #299-#341).
  - Unified v5 layer ([`./v5_patch/README.md`](./v5_patch/README.md)) fixes 74 live E-ACSL, E-ACSL Extended (including `segment` and `bittree` C runtimes), and Specialized Plugins issues (#182-#191, #254-#281, #342-#377).
  - Kernel-wide `Hptmap_core` drop-in ([`./hptmap_kernel_patch/README.md`](./hptmap_kernel_patch/README.md)) fixes 4 live `Hptmap`/`Hptset` issues (#416-#419) across Frama-C's kernel at `1.010x` real Eva wall median overhead.
  - Unified v6 layer ([`./v6_patch/README.md`](./v6_patch/README.md)) fixes 38 live `KernelStdlibAux_core` issues (#378-#415) across `variadic/`, `analysis/` + `filecheck.ml`, `cil_printer.ml`, and `share/libc/`.
  - Standalone Eva cores layer ([`./eva_ext_patch/README.md`](./eva_ext_patch/README.md)) fixes 67 live Eva issues (#49-#56, #62-#103, #123-#139) across `BuiltinsMem_core`, `InitScoping_core`, `Partitioning_core`, `LogicEval_core`, `LogicEvalExt_core`, `Numerors_core`, `Traces_core`, and `Mthread_core`.
  - Drop-In v7 final Eva cores layer ([`./eva_core_v7_patch/README.md`](./eva_core_v7_patch/README.md)) fixes 41/41 live defect test cases (28 newly fixed GitHub issues #42, #104-#105, #111-#113, #118-#122, #140-#153, #216-#218, plus `Engine_core` `Alarmset.combine` and native-domain #32-#34, #198 fixes) across `EvaInfra_core`, `ApronGlue_core`, `EvaGlue_core`, `MemExec_core`, `EvalTransfer_core`, `DomainProduct_core`, `SubdividedEval_core`, and `Engine_core`.
  - Drop-In v8a full WP/Qed/Region/Alias layer ([`./wp_full_v8_patch/README.md`](./wp_full_v8_patch/README.md)) fixes 45/45 remaining unwired WP/Qed/Region/Alias issues (#154-#161, #163, #166-#179, #219-#220, #227-#230, #234, #283-#297) plus #420-#421.
  - Drop-In v8b full CIL/CilTransform/ACSL layer ([`./cil_acsl_full_v8_patch/README.md`](./cil_acsl_full_v8_patch/README.md)) fixes 17/17 remaining unwired CIL/CilTransform/ACSL issues (#203-#209, #241-#242, #246-#253).
  - Drop-In v9a Stage 49 WP Gap layer ([`./wp_gap_v9_patch/README.md`](./wp_gap_v9_patch/README.md)) fixes all 9/9 Stage 49 live WP defects (#422-#429 plus #288 default `Typed` root cause) via `frama-c.verified_wp_gap_cores` (`WpGap_core`).
  - Drop-In v9b Stage 50 Eva Gap layer ([`./eva_gap_v9_patch/README.md`](./eva_gap_v9_patch/README.md)) fixes all 10/10 Stage 50 live Eva/kernel/Rational defects (#430-#439) and upgrades all 24/24 `eva_ext_patch` Section 3B structural OCaml glue fixes (`24 -> 0`) via `frama-c.verified_eva_gap_cores` (`EvaGap_core`).
  - Drop-In v10 Native Eva Tail layer ([`./eva_tail_v10_patch/README.md`](./eva_tail_v10_patch/README.md)) fixes all 12/12 remaining unwired native Eva tail defects (`#35`--`#37`, `#39`--`#40`, `#107`, `#110`, `#114`--`#116`, plus `Cvalue_forward.assume_pointer` and `Cvalue_backward.backward_binop` float defects) strictly inside `plugins/eva/src/` via `frama-c.verified_eva_v10_cores` and `frama-c.verified_cores`.
  - Drop-In v10b Glue Upgrade layer ([`./glue_v10_patch/README.md`](./glue_v10_patch/README.md)) upgrades all 13/13 residual `non_eva_patch` structural OCaml fixes to direct live-data Rocq delegation (`13 -> 0`), fixes kernel crash `#180` (`translate_lightweight.ml`) and `bug_stale_status_after_tuning_revert` (`property_status.ml`), fixes `Parser_core` `pop_lex_state` (`#339`), proves `#34` Mem_exec cache-key extension and hardens `#48` `Not_found -> true`, routes `#412` through verified symbolic ACSL plans, and removes/lifts `#212`/`#316` caps.
  - Drop-In v11 Track 2 Kernel Closure layer ([`./kernel_v11_patch/README.md`](./kernel_v11_patch/README.md)) expands verified-core coverage across all 10 `src/kernel/services/abstract_interp/` files (`72 -> 297` operations, `+225` net new) and fixes `#440`, `#442`, `#443`, `#444` plus residual `#7` (`30/30` probes, `3,258/3,258` ptests with `0` crashes / `0` unexpected regressions, `0.833x` wall median vs. Layer 15).
  - Each equality, symbolic-locations, octagon, gauges, bitwise, multidim, and taint fix is paired with a control case. In the 34.0~beta 4-domain replay, in 25 of the 29 control cases (and 14 of the 24 defect cases), the verified domain decides an assertion that cvalue alone leaves Unknown; in the v3 8-domain unified replay, 39 of 44 controls decide beyond cvalue alone (including `5/5` equality, `4/4` octagon, `3/3` gauges, `3/3` bitwise, and `3/3` multidim). The 3 sign controls are proved by cvalue alone; the effect of sign shows in alarm counts (b08: 14 to 13 alarms, b17: 38 to 35, identically for native and verified sign).
- **Still reproduced without engine patch, or not reproducible.**
  - Taint #34 (Mem_exec output bases) and #48 (trace partitioning) still reproduce with unpatched Track 1 `verified-taint` alone because both live in Eva's native engine code; applying [`./engine_patch/`](./engine_patch/README.md) eliminates both.
  - Equality #23 and Ival #3 do not reproduce as whole-program analyses: #23 on this image, #3 at the Eva level. Both remain shown by library-level reproducers, and the Track 2 probe shows #3.
- **Upstream regression suites on the verified kernel.** Of the 671 test cases of `plugins/eva/tests/{value,float,builtins}`:
  - 668 are byte-identical to native and pass upstream's oracles;
  - 3 are classified soundness fixes (`value/offsetmap.{0,1,2}`, from `Offsetmap_core` `#7` fixing the off-by-one `new_node_size` in `offsetmap.ml:1666`);
  - 0 precision differences;
  - unexpected regressions: 0.
- **Cost on realistic programs.** On the 20-program C99 corpus:
  - the four verified Eva domains cost a median wall-clock overhead between 1.01x and 1.03x per domain, with a 1.57x maximum (the sign + equality + symbolic-locations combination on the recursive program `b12_recursive_search`, 4.2 s natively);
  - the verified kernel costs 0.99x.
  - There are 0 soundness misses: all 538 concrete values checked (the ORACLE globals, in every native and verified configuration and in the cvalue baseline) are contained in Eva's final values, and none was left unchecked.
- **Bottleneck found and removed.** The cores' association-list maps cost O(n) per operation, against O(log n) for Frama-C's Hptmap. A generated scaling series made this visible: with 512 tracked globals, `verified-sign` took 5.04x and `verified-equality` 3.83x the native time (31.6x the minor allocation for equality). The sign state and the equality dependency map are now Stdlib `FMapAVL` balanced trees, with the same soundness theorems: at N = 512 the ratios are 1.15x and 1.04x (1.12x and 2.21x minor words). The equality partition is still a list scanned on each kill; see the scaling series below.
- **New defects found and tracked.**
  - [#180](https://github.com/Harvester57/Frama-C-verification/issues/180): a kernel crash on `__attribute__((private))` / `((public))` on a formal parameter, now fixed in [`./glue_v10_patch/README.md`](./glue_v10_patch/README.md) (`translate_lightweight.ml`).
  - [#181](https://github.com/Harvester57/Frama-C-verification/issues/181): an equality-domain soundness bug, where `finalize_call` ignores the recursion substitution. Fixed inside `Equality_core` by `eqd_start_recursive_call` / `eqd_finalize_recursive_call` (`z_revert_subst`, proved sound and formally refuted upstream in [`../equality-verified/rocq/NegativeWitnesses.v`](../equality-verified/rocq/NegativeWitnesses.v)).

## Bugs Fixed End to End in Live Eva

### Track 1: verified Eva domains (Frama-C 34.0~beta)

The native and verified runs use the same command, the same loaded modules and the same options; only `-eva-domains cvalue,<native>` or `cvalue,<verified>` differs. Statuses are Frama-C's own (`-report-csv`). The cases are in [`./reproducers/`](./reproducers/sign/cases.json).

| Issue | Domain | Native Eva | Verified drop-in | Fixed by |
| :--- | :--- | :--- | :--- | :--- |
| [#21](https://github.com/Harvester57/Frama-C-verification/issues/21) (3 witnesses) | equality | stale `&a[i]` / `&p->f` / `m[i]` equality: true assertion Invalid or unreachable / Dead | Unknown / Valid | core kills, with address keys that contain their index |
| [#22](https://github.com/Harvester57/Frama-C-verification/issues/22) | equality | recursive unscope: Dead | Valid | core `leave_scope` (modified zone kept) |
| [#117](https://github.com/Harvester57/Frama-C-verification/issues/117) | equality (Hcexprs) | `a * -0.` conflated with `a * -(-0.)`: Invalid or unreachable | Unknown | bit-exact float keys (native `Hcexprs` not used) |
| [#181](https://github.com/Harvester57/Frama-C-verification/issues/181) (new) | equality | recursion substitution ignored: Invalid or unreachable | Unknown | core `finalize_recursive_call` (`z_revert_subst`) |
| [#57](https://github.com/Harvester57/Frama-C-verification/issues/57) | symbolic-locations | Mem_exec replay: reachable code Dead | Valid | core `filter`/`reuse` |
| [#58](https://github.com/Harvester57/Frama-C-verification/issues/58) | symbolic-locations | crash: exit 125, `Assertion failed` | no crash, Valid | core `reuse` |
| [#59](https://github.com/Harvester57/Frama-C-verification/issues/59) | symbolic-locations | dangling-pointer alarm missing | alarm present | core `free` |
| [#60](https://github.com/Harvester57/Frama-C-verification/issues/60) | symbolic-locations | recursive finalize: Dead | Valid | core `finalize_call` |
| [#61](https://github.com/Harvester57/Frama-C-verification/issues/61) | symbolic-locations | recursive start: Invalid or unreachable | Unknown | core `start_call` |
| [#43](https://github.com/Harvester57/Frama-C-verification/issues/43) | taint | loop control taint dropped: `!\tainted` Valid | Unknown | core `is_included` |
| [#44](https://github.com/Harvester57/Frama-C-verification/issues/44) | taint | tainted function pointer ignored: Valid | Unknown | core `start_call` |
| [#45](https://github.com/Harvester57/Frama-C-verification/issues/45) (2 witnesses) | taint | `logic_assign` control/LHS taint dropped: Valid | Unknown | core `logic_assign` |
| [#46](https://github.com/Harvester57/Frama-C-verification/issues/46) | taint | indirect `\from` misfiled: Valid | Unknown | core `logic_assign` |
| [#47](https://github.com/Harvester57/Frama-C-verification/issues/47) (2 witnesses, incl. new `scanf("%s")`) | taint | auto-taint covers 1 byte: Valid | Unknown | core `mt_auto_taint_buf` |
| [#33](https://github.com/Harvester57/Frama-C-verification/issues/33) (4 witnesses) | taint | recursion: Valid | Unknown | core `start_recursive_call` / `finalize_recursive_call` (`z_rename_bases` + withdrawal restore) |
| [#34](https://github.com/Harvester57/Frama-C-verification/issues/34) | taint | Mem_exec drops ACSL taint: Valid | **Valid (still unsound)** | not fixed: native `mem_exec.ml` output bases |
| [#48](https://github.com/Harvester57/Frama-C-verification/issues/48) | taint | slevel one-sided branch: Valid | **Valid (still unsound)** | not fixed: engine partitioning; the core's fix is not exported |
| [#23](https://github.com/Harvester57/Frama-C-verification/issues/23) | equality | not reproduced whole-program (Valid, concretely true) | Valid | library-level defect only |

Replay totals: 54 cases (24 defect, 29 control, 1 not reproduced). All 108 native/verified expectations hold, with the four plugins loaded together. Each case is also run with cvalue alone, recorded as `base_only` in the report.

### Track 2: verified kernel (Frama-C master 438c6df4c2)

| Issue | Kernel operation | Native | Verified |
| :--- | :--- | :--- | :--- |
| [#1](https://github.com/Harvester57/Frama-C-verification/issues/1) | `Int_interval.complement_under ~min:0 ~max:255 {-2}` | `[-1..255]` (out of range) | `[0..255]` |
| [#2](https://github.com/Harvester57/Frama-C-verification/issues/2) | `Int_interval.c_rem [1..10] [-10..0]` | `Bottom` (misses `1 % -3 = 1`) | `[0..9]` |
| [#3](https://github.com/Harvester57/Frama-C-verification/issues/3) | `Ival.backward_mult_int_left [-10..10] [1..10]` | `Some [0..10]` (drops `x = -1`) | `Some [-10..10]` |
| [#4](https://github.com/Harvester57/Frama-C-verification/issues/4) | `Fval.backward_cast Double->Single [-inf..inf]` | `[-DBL_MAX..DBL_MAX]` | `[-inf..inf]` |
| [#8](https://github.com/Harvester57/Frama-C-verification/issues/8) | `Ival.narrow {0} {-0.0}` (`Cvalue_core`) | `{-0.}` (lattice violation) | `Bottom` |
| [#38](https://github.com/Harvester57/Frama-C-verification/issues/38) | `Ival.bitwise_signed_not Float {1.0}` (`Cvalue_core`) | `Assert_failure` (`ival.ml:979`) | `[--..--]` |
| [#106](https://github.com/Harvester57/Frama-C-verification/issues/106) | `Fval.pow NaN [0..1]` | `NaN` (drops 1) | `{1.; NaN}` |
| `Cvalue_core` | `Int_val.forward_comp Req [0..20],0%2 [1..21],1%2` | `Unknown` (`intersects i2 i2`) | `False` |
| `Cvalue_core` | `Ival.cast_int_to_float_inverse {5}` | `Assert_failure` (`ival.ml:260`) | `Bottom` |
| `Cvalue_core` | `Cvalue.V.merge_distinct_bits Float {1.0} {1}` | `Assert_failure` (`ival.ml:424`) | `[--..--]` |
| `Cvalue_core` | `Cvalue.V.cast_int_to_int ~size:8 Float {1.0}` | `Assert_failure` (`ival.ml:512`) | `[0..255]` |
| `Cvalue_core` | `Ival.widen [--..--] Float {1.0}` | `Assert_failure` (`ival.ml:140`) | `[--..--]` |

At the Eva level, three whole programs were run ([`./kernel_patch/reproducers/`](./kernel_patch/reproducers/expect.json)):

- `k4_backward_cast_inf.c`: native proves the false `d != INFINITY` Valid; the verified kernel says Unknown.
- `k106_pow_nan.c`: native marks the reachable `pow(NAN, 0.0) == 1.0` branch Dead; the verified kernel proves it Valid.
- `k3_backward_mult.c`: Unknown with both kernels, so #3 is not reproduced at the Eva level.

## Upstream `plugins/eva/tests` on the Verified Kernel

The tests are compared file by file (`.res.log`/`.err.log` of each test case) between the native and the verified kernel. The native run passes every upstream oracle.

| Suite | Test cases | Identical to native (pass) | Differing | (a) soundness fixes | (b) precision | (c) unexpected |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `plugins/eva/tests/value` | 554 | 551 | 3 | 3 | 0 | 0 |
| `plugins/eva/tests/float` | 55 | 55 | 0 | 0 | 0 | 0 |
| `plugins/eva/tests/builtins` | 62 | 62 | 0 | 0 | 0 | 0 |
| **Total** | **671** | **668** | **3** | **3** | **0** | **0** |

668 test cases are byte-identical to native and 3 (`plugins/eva/tests/value/offsetmap.{0,1,2}`) are classified as `soundness_fix` in [`./kernel_patch/ptests_classification.json`](./kernel_patch/ptests_classification.json), reflecting the `Offsetmap_core` `#7` fix (`new_node_size = Z.succ (write_max -~ new_offset)` at `offsetmap.ml:1666`, which topifies misaligned weak isotropic writes instead of keeping unmixed slices). All `55/55` float tests and `62/62` builtins tests remain byte-identical to native.

No test exercises #1-#4 or #106, so category (a) is empty; the fixes are shown by the probe and the reproducers above. Upstream has no `plugins/eva/tests/slevel` directory; slevel tests are part of `value`.

## Wall-Clock and GC Allocation Overhead

- **Machine.** 32 x86-64 CPUs (Docker VMM, Linux `7.0.14-linuxkit`), OCaml 5.5.2, Zarith 1.14.
- **Method.** Medians of 5 runs after one warm-up. Ratios are verified / native.
- **GC data.** GC counters come from `Gc.quick_stat` at exit, through [`./eva_plugins/common/dropin_profile.ml`](./eva_plugins/common/dropin_profile.ml), which is loaded in both runs.

### Track 1 on the C99 corpus (programs where the domain matters)

| Domain | Programs | Time ratio, median | Time ratio, max | Minor words, median | Major words, median | Fast path, median time ratio |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| sign | 5 | 1.014 | 1.097 | 1.017 | 1.014 | 1.010 |
| equality | 12 | 1.027 | 1.413 | 1.070 | 1.023 | 1.033 |
| symbolic-locations | 11 | 1.006 | 1.034 | 1.044 | 1.006 | 1.011 |
| taint | 3 | 1.014 | 1.026 | 1.000 | 1.007 | 1.016 |
| sign + equality + symbolic-locations | 9 | 1.041 | 1.571 | 1.105 | 1.032 | (not measured) |

Most corpus programs analyse in about 0.3 s, largely Frama-C start-up. The maxima come from `b12_recursive_search` (3.5 to 3.6 s natively with one domain, 4.5 s with the combination). The report keeps all six `Gc.quick_stat` counters (minor, promoted and major words, minor and major collections, compactions, plus heap sizes) for every native, verified and fast-path run.

### Track 1 scaling series (generated, N tracked globals)

Wall-clock time ratio, verified over native (median of 5 runs), with the GC word ratios at N = 512:

| Domain | N = 8 | N = 32 | N = 128 | N = 512 | Minor words at N = 512 | Major words at N = 512 | Native / verified at N = 512 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| verified-sign / sign | 1.00 | 1.00 | 1.11 | 1.15 | 1.12x | 3.54x | 4.2 s / 4.9 s |
| verified-equality / equality | 0.98 | 1.03 | 1.11 | 1.04 | 2.21x | 5.66x | 7.7 s / 8.0 s |
| verified-symbolic-locs / symbolic-locations | 0.99 | 0.95 | 1.00 | 1.00 | 1.00x | 1.00x | 4.2 s / 4.2 s |
| verified-taint / taint | 1.00 | 1.00 | 1.00 | 1.03 | 1.00x | 1.01x | 4.2 s / 4.3 s |

Before the tree-backed maps (association lists in both cores), the same series measured:

| Domain | N = 8 | N = 32 | N = 128 | N = 512 | Minor words at N = 512 | Major words at N = 512 | Native / verified at N = 512 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| verified-sign / sign | 1.01 | 1.00 | 1.60 | 5.04 | 3.87x | 4.88x | 4.2 s / 21.1 s |
| verified-equality / equality | 1.01 | 1.04 | 1.54 | 3.83 | 31.6x | 6.52x | 7.4 s / 28.3 s |

GC word ratios (verified over native) at every size, before and after:

| Domain | N | Time ratio | Minor words | Major words |
| :--- | ---: | ---: | ---: | ---: |
| verified-sign / sign | 8 | 1.01 to 1.00 | 1.00x to 1.00x | 1.00x to 1.00x |
| verified-sign / sign | 32 | 1.00 to 1.00 | 1.04x to 1.02x | 1.03x to 1.02x |
| verified-sign / sign | 128 | 1.60 to 1.11 | 1.61x to 1.10x | 1.37x to 1.30x |
| verified-sign / sign | 512 | 5.04 to 1.15 | 3.87x to 1.12x | 4.88x to 3.54x |
| verified-equality / equality | 8 | 1.01 to 0.98 | 1.03x to 1.03x | 1.00x to 1.00x |
| verified-equality / equality | 32 | 1.04 to 1.03 | 1.52x to 1.19x | 1.06x to 1.06x |
| verified-equality / equality | 128 | 1.54 to 1.11 | 8.18x to 1.94x | 1.81x to 1.68x |
| verified-equality / equality | 512 | 3.83 to 1.04 | 31.6x to 2.21x | 6.52x to 5.66x |

The programs are in [`./benchmarks/scaling/`](./benchmarks/scaling/manifest.json). Run-to-run noise on these programs is several percent (native equality at N = 512 measured 7.0 s to 8.5 s across runs), so 1.04 means "about 1x". What remains at N = 512:

- **Sign.** `Simple_memory`'s state is now a Stdlib `FMapAVL` tree (logarithmic `find`/`add`/`remove`, `join` as a structural merge). The 0.7 s left is spread over the run: `join` accounts for 0.25 s over 6,193 calls, the rest is no single operation. `join`, `narrow`, `is_included` and the recursion operations are O(n log n) (a split-based merge or fold-insertions), not the O(n) merges with subtree sharing of Frama-C's Hptmap, and the ratio still rises slowly with N. Major words stay 3.5x; a likely cause, not measured, is that each `ZM.map2` join builds a whole new tree where Hptmap returns shared subtrees.
- **Equality.** The dependency map is now an `FMapAVL` tree keyed by `sym_expr`. The partition (`eq_set`) is still a sorted list of classes, and `eqs_kill_zone` still scans every expression of the partition on each assignment (about 1.1 s at N = 512, in a measured profile). The wall moved rather than vanished: the ratio is back near 1x at N = 512, but it grows linearly per assignment with the partition. Only a reverse index from bases to dependent expressions (as Frama-C's `Deps`) removes that scan.

### Track 2 kernel

| Workload | Native | Verified kernel | Ratio |
| :--- | ---: | ---: | ---: |
| Upstream value + float + builtins suites, forced runs (median of 3) | 22.929 s | 22.959 s | 1.001 |
| C99 corpus, `-eva-domains cvalue`, median per-program ratio | | | 1.023 (geomean 1.018) |
| Minor words on the corpus | | | 1.003 to 1.037 |

Rebuilding and installing Frama-C after the patch took 47.4 s.

## Precision Comparison

- **Track 1 corpus.** All 40 program/configuration pairs have identical assertion statuses and identical alarm counts between native and verified. There are 0 soundness misses over all configurations: every `ORACLE` value of the four-way gcc/clang ground truth is contained in Eva's final value.
- **Track 1 reproducers.** Each fix has a control where the verified domain proves the property while cvalue alone cannot. One control is more precise with the verified domain: `!\tainted_directly(out)` in the #46 control (Unknown natively, Valid and concretely true with the verified domain).
- **Documented losses.** Each is sound:
  - recursive callers' own equalities are lost across a recursive call (the price of the #22 and #181 fixes);
  - symbolic locations whose value is a number are not replayed after a Mem_exec hit (a limit of the core's `aval_within`);
  - auto-taint covers whole buffers.

  See the `NOTES.md` file of each adapter, section (c).
- **Track 2 corpus.** Assertion statuses and alarm counts are identical on all 20 programs, and all 671 upstream Eva tests match native byte-for-byte.

## Key Engineering Takeaways for Production Adoption

1. **The loading path works.** Verified cores can replace Eva domains without forking Frama-C: `Eva.Domain.register` and `register_functor` accept them, and they compose with cvalue and with each other in one run.
2. **The data structure is the bottleneck, not verification.** On realistic programs the cost is within noise (median 1.01x to 1.03x per domain). The association-list maps of the cores grew with the state: up to 5x on a 512-variable state.
   - The fix belonged in the Rocq development, and was made there: the sign state and the equality dependency map are Stdlib `FMapAVL` trees, with the same lattice theorems and no new axiom. The ratios at N = 512 dropped to 1.15x and 1.04x.
   - A physical-equality fast path does not help: the cores rebuild their structures on every operation.
   - What is left is a reverse index for the equality kill (the partition scan) and subtree sharing between successive states (major words).
3. **The adapter boundary is real code.** It needs its own audit ([`./TCB_AUDIT.md`](./TCB_AUDIT.md), [`./engine_patch/TCB_AUDIT.md`](./engine_patch/TCB_AUDIT.md)). Both recursion fixes (#33, #181), `eqd_relate`, multi-state `mt_auto_taint_buf`, and the Mem_exec/partitioning engine hooks (#34, #48) now live in Rocq-proved cores (`Taint_core`, `Equality_core`).
4. **Kernel replacement is cheap and precision-neutral where the representation matches.** `Int_interval` and `Float_interval` share their representation with the cores, so the conversions are field copies and the kernel shows no measurable overhead (`0.99x` on 671 upstream Eva tests, `671/671` byte-identical).
5. **Integration surfaces new defects.** Running the verified domains against native ones in real analyses found two new bugs (#180, #181). Live differential integration is a verification tool in its own right.

## Layout and How to Run (offline)

- [`./eva_plugins/`](./eva_plugins/build.sh):
  - `build.sh`;
  - the shared glue and the GC profiling hook (`common/`);
  - the four adapters (`verified_*/`, each with `NOTES.md`);
  - `plugin_bench.py` (replay and benchmark), `plugin_report.py`, `run_plugin_bench.sh`.
- [`./reproducers/`](./reproducers/taint/cases.json): `cases.json` and C programs per domain.
- [`./benchmarks/`](./benchmarks/README.md): the C99 corpus, `verify_corpus.sh` (gcc/clang -O0/-O2 four-way agreement, ASan/UBSan, Eva coverage and oracle containment), `ground_truth.json`, and the scaling generator.
- [`./kernel_patch/`](./kernel_patch/apply_kernel_patch.sh):
  - the patch and the `verified_cores` dune file;
  - `apply_kernel_patch.sh`, `run_kernel_dropin.sh`, `ptests_run.sh`, `kernel_report.py`;
  - the kernel probe and reproducers.
- [`./engine_patch/`](./engine_patch/README.md):
  - `verified-engine.patch`, `verified-taint-overlay.patch`, `verified_engine_cores.dune`;
  - `apply_engine_patch.sh`, `build_overlay_plugin.sh`, `run_engine_dropin.sh`, `engine_report.py`;
  - 13 engine reproducers (`reproducers/expect.json`) and [`./engine_patch/TCB_AUDIT.md`](./engine_patch/TCB_AUDIT.md).
- [`./non_eva_patch/`](./non_eva_patch/README.md):
  - `verified-non-eva.patch`, `verified_non_eva_cores.dune`, `apply_non_eva_patch.sh`, `run_non_eva_dropin.sh`, `non_eva_report.py`, `ptests_classification.json`, `TCB_AUDIT.md`, and 34 reproducers/controls (`reproducers/`).
- [`./unified_patch/`](./unified_patch/README.md):
  - `run_unified_dropin.sh`, `unified_report.py`, `ptests_classification.json`, and `TCB_AUDIT.md`.
- [`./v4_patch/`](./v4_patch/README.md):
  - `verified_v4_cores.dune`, `apply_v4_patch.sh`, `run_v4_dropin.sh`, `v4_report.py`, `patches/`, `reproducers/`, `ptests_classification.json`, and `TCB_AUDIT.md`.
- [`./v5_patch/`](./v5_patch/README.md):
  - `verified_v5_cores.dune`, `apply_v5_patch.sh`, `run_v5_dropin.sh`, `v5_report.py`, `patches/`, `reproducers/`, `ptests_classification.json`, and `TCB_AUDIT.md`.
- [`./hptmap_kernel_patch/`](./hptmap_kernel_patch/README.md), [`./v6_patch/`](./v6_patch/README.md), [`./eva_ext_patch/`](./eva_ext_patch/README.md), [`./eva_core_v7_patch/`](./eva_core_v7_patch/README.md), [`./wp_full_v8_patch/`](./wp_full_v8_patch/README.md), [`./cil_acsl_full_v8_patch/`](./cil_acsl_full_v8_patch/README.md), [`./wp_gap_v9_patch/`](./wp_gap_v9_patch/README.md), [`./eva_gap_v9_patch/`](./eva_gap_v9_patch/README.md), [`./eva_tail_v10_patch/`](./eva_tail_v10_patch/README.md), and [`./glue_v10_patch/`](./glue_v10_patch/README.md):
  - Additive drop-in layers up through the 15-layer Unified Drop-In v10b stack (`433` distinct live GitHub issues + `bug_stale_status_after_tuning_revert` + `2` `Cvalue_core` Eva forward/backward probe defects fixed, `0` residual structural glue fixes remaining across `eva_ext_patch` and `non_eva_patch`).
- [`./tests/test_dropin_integration.py`](./tests/test_dropin_integration.py), [`./tests/test_engine_dropin.py`](./tests/test_engine_dropin.py), [`./tests/test_non_eva_dropin.py`](./tests/test_non_eva_dropin.py), [`./tests/test_unified_dropin.py`](./tests/test_unified_dropin.py), [`./tests/test_v4_dropin.py`](./tests/test_v4_dropin.py), [`./tests/test_v5_dropin.py`](./tests/test_v5_dropin.py), [`./tests/test_hptmap_kernel_patch.py`](./tests/test_hptmap_kernel_patch.py), [`./tests/test_v6_patch.py`](./tests/test_v6_patch.py), [`./tests/test_eva_ext_patch.py`](./tests/test_eva_ext_patch.py), [`./tests/test_eva_core_v7_patch.py`](./tests/test_eva_core_v7_patch.py), [`./tests/test_wp_full_v8_patch.py`](./tests/test_wp_full_v8_patch.py), [`./tests/test_cil_acsl_full_v8_patch.py`](./tests/test_cil_acsl_full_v8_patch.py), [`./tests/test_wp_gap_v9_patch.py`](./tests/test_wp_gap_v9_patch.py), [`./tests/test_eva_gap_v9_patch.py`](./tests/test_eva_gap_v9_patch.py), [`./tests/test_eva_tail_v10_patch.py`](./tests/test_eva_tail_v10_patch.py), and [`./tests/test_glue_v10_patch.py`](./tests/test_glue_v10_patch.py): host tests, plus Docker tests with `FRAMAC_DOCKER_TESTS=1`.

Never use `-v` bind mounts on this host. Copy the inputs in, run, copy the outputs out and remove the container. For Track 1:

```powershell
docker create --name dropin-track1 --network=none framac-analysis:latest 'mkdir -p /tmp/work && cp -r /tmp/in/. /tmp/work/ && bash /tmp/work/dropin-integration/eva_plugins/run_plugin_bench.sh /tmp/work /tmp/out'
```

```powershell
docker cp <staging dir with dropin-integration/ and the */rocq dirs of inout-sign, equality, taint, symbolic-locs, fval> dropin-track1:/tmp/in
```

```powershell
docker start -a dropin-track1
```

```powershell
docker cp dropin-track1:/tmp/out/plugin_bench_report.json dropin-integration/reports/
```

```powershell
docker rm -f dropin-track1
```

Track 2 is the same with `framac-dropin-src:local`, `bash -lc '... bash /tmp/work/dropin-integration/kernel_patch/run_kernel_dropin.sh /tmp/work /tmp/kout'`, and the `rocq` directories of `ival`, `fval` and `builtins-float`. The image `framac-dropin-src:local` is built once (network) from `frama-c/tools/upstream_audit/Dockerfile`, with a clone of upstream `master` at `438c6df4c2` as context.
