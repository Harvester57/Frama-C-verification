# Additive Full WP, Qed, Region, and Alias Wiring (`wp_full_v8_patch`, Drop-In v8a)

This directory extends the 46-core verified Frama-C stack (`kernel_patch` + `engine_patch` + [`../non_eva_patch/README.md`](../non_eva_patch/README.md) + [`../v4_patch/README.md`](../v4_patch/README.md) + [`../v5_patch/README.md`](../v5_patch/README.md) + [`../hptmap_kernel_patch/README.md`](../hptmap_kernel_patch/README.md) + [`../v6_patch/README.md`](../v6_patch/README.md) + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md)) by wiring **44 remaining unwired live defects** from `WpQed_core` (`23` issues), `WpVc_core` (`6` issues), and `WpRegionWhy3_core` (`15` issues) directly into `src/lib/qed/`, `plugins/wp/`, `plugins/region/`, and `plugins/alias/` (`38` files across `4` pairwise-disjoint sub-patches), reusing the already-compiled `frama-c.verified_non_eva_cores` library with zero new extracted OCaml files or Dune libraries. A 45th issue (`#229`) is fixed by upstream's own change to `plugins/wp/src/TacOverflow.ml`, which the layer carries unchanged and which calls no extracted code.

The 10-layer unified Frama-C binary (`35.0~~dev`, `framac-dropin-src:local`, commit `438c6df4c2`, single rebuild + install in `52.545s`) eliminates **45/45 targeted live defects** (`#154`--`#161`, `#163`, `#166`--`#179`, `#219`, `#220`, `#227`--`#230`, `#234`, `#283`--`#297`, plus newly discovered `#420` and `#421`; `#229` through upstream's own fix, which calls no extracted code) with `0` crashes, `0` control regressions (`45/45` paired sound controls passing), `9/9` existing `non_eva_patch` WP cases passing (`0` regressions), `33/33` existing `v4_patch` `WpBackend` cases passing (`0` regressions), and **`0` unexpected upstream `ptests` regressions** across `19` WP, Region, and Alias suites (`482/500` byte-identical + `16` classified `soundness_fix` + `2` classified `precision`).

All earlier drop-in layers, `src/kernel/`, `src/lib/dune`, `plugins/eva/`, and `share/libc/` remain 100% read-only and untouched.

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./apply_wp_full_v8_patch.sh`](./apply_wp_full_v8_patch.sh) | Applies the 4 pairwise file-disjoint sub-patches additively on top of the 46-core stack, reusing `frama-c.verified_non_eva_cores` |
| [`./patches/wp_qed_full.patch`](./patches/wp_qed_full.patch) | Wires `Wp_qed_core_rocq` (`23` issues: `#154`--`#161`, `#163`, `#166`--`#179`, plus `#421`) into `src/lib/qed/{dune,term.ml}`, `plugins/wp/src/{Cmath,Cint,Cfloat,CodeSemantics,MemLoader,MemTyped,MemAddr,MemVar,cfgWP}.ml`, and `plugins/wp/share/why3/frama_c_wp/cfloat.mlw` (`12` files) |
| [`./patches/wp_vc_full.patch`](./patches/wp_vc_full.patch) | Wires `Wp_vc_core_rocq` (`6` issues: `#219`, `#220`, `#227`, `#228`, `#230`, `#234`) into `plugins/wp/src/{cfgCalculus.ml,cfgInfos.ml,cfgInfos.mli,Conditions.ml,Conditions.mli,Filtering.ml,LogicCompiler.ml,TacCongruence.ml,TacHavoc.ml}` (`9` files), and replaces `plugins/wp/src/TacOverflow.ml` by upstream's own fix of `#229` (upstream commit `bc11f96c56`, `[wp] fix the Lower case of the Wp.overflow tactic`), which calls no extracted code |
| [`./patches/wp_region_memval.patch`](./patches/wp_region_memval.patch) | Wires `Wp_region_why3_core_rocq` (`9` issues: `#283`--`#291`, plus `#420`) into `plugins/region/src/{dune,memory.ml,code.ml,annot.ml,guards.ml,ranges.ml,fields.ml}` and `plugins/wp/src/{Factory.ml,MemRegion.mli,MemRegion.ml,RegionAnalysis.ml,MemVal.ml,MemZeroAlias.ml,MemBytes.ml}` (`14` files) |
| [`./patches/alias_full.patch`](./patches/alias_full.patch) | Wires `Wp_region_why3_core_rocq` (`6` issues: `#292`--`#297`) into `plugins/alias/src/{dune,abstract_state.ml}` (`2` files) |
| [`./wp_full_v8_report.py`](./wp_full_v8_report.py) | Validates composition/disjointness/hygiene, replays all `45` live defect/control pairs (CLI + OCaml API probe), compares upstream `ptests` byte-for-byte, aggregates `non_eva_patch` and `v4_patch` non-regression results, and writes [`./wp_full_v8_dropin_report.json`](./wp_full_v8_dropin_report.json) |
| [`./run_wp_full_v8_dropin.sh`](./run_wp_full_v8_dropin.sh) | Strictly offline (`--network=none`) end-to-end 10-layer validation runner inside `framac-dropin-src:local` |
| [`./reproducers/`](./reproducers/) | Complete suite of live CLI reproducers, paired controls, WP proof sessions, and [`./reproducers/wp_qed_api_probe.ml`](./reproducers/wp_qed_api_probe.ml) for all `45` issues |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit root-cause classification of all `18` upstream `ptests` diffs (`16` `soundness_fix`, `2` `precision`, `0` unexpected regressions) |
| [`./wp_full_v8_dropin_report.json`](./wp_full_v8_dropin_report.json) | Full offline verification report (`passed: true`, 10-layer rebuild + install `52.545s`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Complete live-data Rocq hook traceability matrix, reused core hygiene counts, newly tracked issues `#420`/`#421`, and residual TCB audit |

## Live Defect Verification Summary (10-Layer Unified Binary)

All `45` live defects and `45` paired sound controls were verified offline inside `framac-dropin-src:local` (`--network=none`, `-wp-cache none`) in [`./wp_full_v8_dropin_report.json`](./wp_full_v8_dropin_report.json) (10-layer rebuild + install in `52.545s`):

| Core | Stage | Issues Wired | Native Repro | Patched Fixed | Paired Controls | Crashes |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: |
| `WpQed_core` | [`../../wp-qed-verified/README.md`](../../wp-qed-verified/README.md) | 23 issues (`#154`--`#161`, `#163`, `#166`--`#179`, plus `#421`) | `23/23` | `23/23` | `23/23` | `0` |
| `WpVc_core` | [`../../wp-vc-verified/README.md`](../../wp-vc-verified/README.md) | 6 issues (`#219`, `#220`, `#227`, `#228`, `#230`, `#234`) | `6/6` | `6/6` | `6/6` | `0` |
| None (upstream's own fix, no extracted code) | [`./patches/wp_vc_full.patch`](./patches/wp_vc_full.patch), section `TacOverflow.ml` | 1 issue (`#229`) | `1/1` | `1/1` | `1/1` | `0` |
| `WpRegionWhy3_core` | [`../../wp-region-why3-verified/README.md`](../../wp-region-why3-verified/README.md) | 15 issues (`#283`--`#297`, plus `#420`) | `15/15` | `15/15` | `15/15` | `0` |
| **Total (`wp_full_v8_patch`)** | **3 verified WP/Region/Alias cores, and upstream's fix of 1 issue** | **45 remaining unwired issues** | **`45/45`** | **`45/45`** | **`45/45`** | **`0`** |

## Upstream `ptests` & Earlier-Layer Non-Regression

- **Existing `non_eva_patch` WP cases (`#162`/`#164`, `#165`, `#221`, `#231`--`#233`, `#235`, `#282`):** **`9/9` passed** (`0` failures, `0` crashes).
- **Existing `v4_patch` `WpBackend` cases (`#299`--`#310`):** **`33/33` passed** (`19/19` defects + `14/14` controls, `0` failures, `0` crashes).
- **Upstream WP, Region, and Alias `ptests` (`19` runnable suites, `500` tests total):** **`482/500` byte-for-byte identical** to native Frama-C, **`16` classified `soundness_fix`**, **`2` classified `precision`**, and **`0` unexpected regressions**:
  - `plugins/wp/tests/wp_acsl`: `102/105` identical, `1` `soundness_fix` (`opaque_struct.0`), `2` `precision` (`terminates_call_options.{0,1}`), `0` unexpected
  - `plugins/wp/tests/wp_bts`: `46/46` identical, `0` unexpected
  - `plugins/wp/tests/wp_bytes`: `12/12` identical, `0` unexpected
  - `plugins/wp/tests/wp_gallery`: `11/11` identical, `0` unexpected
  - `plugins/wp/tests/wp_hoare`: `19/20` identical, `1` `soundness_fix` (`dispatch_var2.0`), `0` unexpected
  - `plugins/wp/tests/wp_plugin`: `102/104` identical, `2` `soundness_fix` (`compound_assigns.{1,4}`), `0` unexpected
  - `plugins/wp/tests/wp_region`: `7/7` identical, `0` unexpected
  - `plugins/wp/tests/wp_store`: `4/4` identical, `0` unexpected
  - `plugins/wp/tests/wp_tip`: `9/10` identical, `1` `soundness_fix` (`split.0`), `0` unexpected
  - `plugins/wp/tests/wp_typed`: `59/64` identical, `5` `soundness_fix` (`bug_9.{0,1}`, `cast_fits.{0,1}`, `loader.0`), `0` unexpected
  - `plugins/wp/tests/wp_usage`: `20/20` identical, `0` unexpected
  - `plugins/region/tests/code`: `9/11` identical, `2` `soundness_fix` (`assigns.0`, `garbled.0`), `0` unexpected
  - `plugins/region/tests/datamodels`: `3/3` identical, `0` unexpected
  - `plugins/region/tests/guards`: `18/19` identical, `1` `soundness_fix` (`separated.0`), `0` unexpected
  - `plugins/region/tests/region`: `4/4` identical, `0` unexpected
  - `plugins/alias/tests/basic`: `25/26` identical, `1` `soundness_fix` (`loop.0`), `0` unexpected
  - `plugins/alias/tests/fixed_bugs`: `16/16` identical, `0` unexpected
  - `plugins/alias/tests/offsets`: `14/14` identical, `0` unexpected
  - `plugins/alias/tests/real_world`: `2/4` identical, `2` `soundness_fix` (`example1.0`, `example2.0`), `0` unexpected

## Reproducing Offline

Run [`./run_wp_full_v8_dropin.sh`](./run_wp_full_v8_dropin.sh) inside an ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive). Host QA tests live in [`../tests/test_wp_full_v8_patch.py`](../tests/test_wp_full_v8_patch.py).
