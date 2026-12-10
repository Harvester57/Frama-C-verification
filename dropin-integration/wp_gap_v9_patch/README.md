# Additive WP Gap Wiring (`wp_gap_v9_patch`, Drop-In v9a)

This directory extends the 11-layer 46-core verified Frama-C stack (`kernel_patch` + `engine_patch` + [`../non_eva_patch/README.md`](../non_eva_patch/README.md) + [`../v4_patch/README.md`](../v4_patch/README.md) + [`../v5_patch/README.md`](../v5_patch/README.md) + [`../hptmap_kernel_patch/README.md`](../hptmap_kernel_patch/README.md) + [`../v6_patch/README.md`](../v6_patch/README.md) + [`../eva_ext_patch/README.md`](../eva_ext_patch/README.md) + [`../eva_core_v7_patch/README.md`](../eva_core_v7_patch/README.md) + [`../wp_full_v8_patch/README.md`](../wp_full_v8_patch/README.md) + [`../cil_acsl_full_v8_patch/README.md`](../cil_acsl_full_v8_patch/README.md)) by wiring `WpGap_core` (Stage 49, [`../../wp-gap-verified/README.md`](../../wp-gap-verified/README.md)) into `plugins/wp/src/` as a standalone Dune library `frama-c.verified_wp_gap_cores` (`12` files across `4` pairwise-disjoint sub-patches).

The 12-layer unified Frama-C binary (`35.0~~dev`, `framac-dropin-src:local`, commit `438c6df4c2`, single rebuild + install in `51.903s`) eliminates **9/9 targeted live Stage 49 defects** (`#422`--`#429` plus `#288` default `Typed` root cause) with `0` crashes, `9/9` paired controls passing, `45/45` `wp_full_v8_patch` non-regression cases passing (`0` crashes), `9/9` `non_eva_patch` WP non-regression cases passing (`0` failures), and **`0` unexpected upstream `ptests` regressions** across `15` runnable WP and Region suites (`414/440` byte-identical + `22` classified `soundness_fix` + `4` classified `precision`).

All edits are strictly restricted to `plugins/wp/src/` (`src/lib/dune`, `src/lib/arithmetic/`, `src/kernel/`, `plugins/eva/`, and `share/libc/` remain 100% untouched, with zero overlap against `eva_gap_v9_patch`).

## Architecture & Files

| File | Role |
| :--- | :--- |
| [`./apply_wp_gap_v9_patch.sh`](./apply_wp_gap_v9_patch.sh) | Creates `src/verified_wp_gap_cores/` with read-only copies of `wp_gap_core_rocq.{ml,mli}` and `zarith_shim.ml`, installs [`./verified_wp_gap_cores.dune`](./verified_wp_gap_cores.dune), and applies the 4 pairwise-disjoint sub-patches |
| [`./verified_wp_gap_cores.dune`](./verified_wp_gap_cores.dune) | Dune library declaration for `frama-c.verified_wp_gap_cores` (`(libraries zarith)`) |
| [`./patches/wp_gap_dune.patch`](./patches/wp_gap_dune.patch) | Adds `frama-c.verified_wp_gap_cores` to `plugins/wp/src/dune` (`1` file) |
| [`./patches/wp_gap_memory.patch`](./patches/wp_gap_memory.patch) | Wires `#422` (`MemoryContext.ml`), `#427` (`RefUsage.ml`), and `#288` (`RefUsage.{ml,mli}`, `Factory.ml`, `MemVar.ml`) into `Wp_gap_core_rocq` (`5` files) |
| [`./patches/wp_gap_logic.patch`](./patches/wp_gap_logic.patch) | Wires `#423` (`Cvalues.ml`), `#424` (`LogicSemantics.ml`), `#425` (`TacBitrange.ml`), `#426` (`wpRTE.ml`), and `#427` call-site formal-address handling (`LogicSemantics.ml`) into `Wp_gap_core_rocq` (`4` files) |
| [`./patches/wp_gap_import_driver.patch`](./patches/wp_gap_import_driver.patch) | Wires `#428` (`Why3Import.ml`) and `#429` (`driver.ml`) into `Wp_gap_core_rocq` (`2` files) |
| [`./wp_gap_v9_report.py`](./wp_gap_v9_report.py) | Static composition/hygiene checker, live 9-defect/9-control replay driver, upstream `ptests` comparator, and report builder for [`./wp_gap_v9_dropin_report.json`](./wp_gap_v9_dropin_report.json) |
| [`./run_wp_gap_v9_dropin.sh`](./run_wp_gap_v9_dropin.sh) | Strictly offline (`--network=none`) end-to-end 12-layer validation runner inside `framac-dropin-src:local` |
| [`./reproducers/`](./reproducers/) | Complete suite of live CLI reproducers, paired controls, Why3 theories, driver files, and WP proof sessions for all `9` issues |
| [`./ptests_classification.json`](./ptests_classification.json) | Explicit root-cause classification of all `26` upstream WP/Region `ptests` diffs (`22` `soundness_fix`, `4` `precision`, `0` unexpected regressions) |
| [`./wp_gap_v9_dropin_report.json`](./wp_gap_v9_dropin_report.json) | Full offline verification report (`passed: true`, 12-layer rebuild + install `51.903s`) |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Live-data Rocq hook traceability matrix, extracted core hygiene audit, and residual TCB assumptions |

## Live Defect Verification Summary (12-Layer Unified Binary)

All `9` Stage 49 live defects and `9` paired controls were verified offline inside `framac-dropin-src:local` (`--network=none`, `-wp-cache none`) in [`./wp_gap_v9_dropin_report.json`](./wp_gap_v9_dropin_report.json):

| Issue | Defect ID | Class | Sub-Patch | Native Repro | Patched Fixed | Paired Control | Crashes |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: |
| `#422` | `bug_caveat_nullable_missing_sep` | soundness | `wp_gap_memory` | Pass | Pass | Pass | `0` |
| `#423` | `bug_wp_subset_union` | soundness | `wp_gap_logic` | Pass | Pass | Pass | `0` |
| `#424` | `bug_wp_pointer_comparable` | soundness | `wp_gap_logic` | Pass | Pass | Pass | `0` |
| `#425` | `bug_tac_bitrange_land_any` | soundness | `wp_gap_logic` | Pass | Pass | Pass | `0` |
| `#426` | `bug_wprte_special_float_status` | soundness | `wp_gap_logic` | Pass | Pass | Pass | `0` |
| `#427` | `bug_refusage_param_byaddr` | crash | `wp_gap_memory` | Pass | Pass | Pass | `0` |
| `#428` | `bug_why3import_recursive_ddata` | crash | `wp_gap_import_driver` | Pass | Pass | Pass | `0` |
| `#429` | `bug_driver_boolean_kind` | bug | `wp_gap_import_driver` | Pass | Pass | Pass | `0` |
| `#288` | `bug_wp_from_nothing_typed` | soundness | `wp_gap_memory` | Pass | Pass | Pass | `0` |
| **Total** | **9 Stage 49 defects (`WpGap_core`)** | | **4 sub-patches** | **`9/9`** | **`9/9`** | **`9/9`** | **`0`** |

## Upstream `ptests` & Earlier-Layer Non-Regression

- **`wp_full_v8_patch` non-regression:** **`45/45` fixed**, **`45/45` paired controls passing**, **`0` crashes**.
- **`non_eva_patch` WP non-regression:** **`9/9` passed**, **`0` failures**.
- **Upstream WP and Region `ptests` (`15` runnable suites, `440` tests total):** **`414/440` byte-for-byte identical** to vanilla Frama-C, **`22` classified `soundness_fix`** (`13` from preceding layers + `9` from `wp_gap_v9_patch`), **`4` classified `precision`** (`2` from `v6_patch` + `2` from `#288`), and **`0` unexpected regressions**:
  - `plugins/wp/tests/wp_acsl`: `101/105` identical, `2` `soundness_fix` (`opaque_struct.0`, `pointer_comparable.0`), `2` `precision` (`terminates_call_options.{0,1}`), `0` unexpected
  - `plugins/wp/tests/wp_bts`: `46/46` identical, `0` unexpected
  - `plugins/wp/tests/wp_bytes`: `12/12` identical, `0` unexpected
  - `plugins/wp/tests/wp_gallery`: `11/11` identical, `0` unexpected
  - `plugins/wp/tests/wp_hoare`: `16/20` identical, `4` `soundness_fix` (`alias_escapes_hypotheses.{0,1}`, `dispatch_var2.0`, `memory_hypotheses_checking.0`), `0` unexpected
  - `plugins/wp/tests/wp_plugin`: `100/104` identical, `4` `soundness_fix` (`compound_assigns.{1,4}`, `nullable.0`, `nullable_ext.0`), `0` unexpected
  - `plugins/wp/tests/wp_region`: `7/7` identical, `0` unexpected
  - `plugins/wp/tests/wp_store`: `4/4` identical, `0` unexpected
  - `plugins/wp/tests/wp_tip`: `9/10` identical, `1` `soundness_fix` (`split.0`), `0` unexpected
  - `plugins/wp/tests/wp_typed`: `55/64` identical, `7` `soundness_fix` (`bug_9.{0,1}`, `cast_fits.{0,1}`, `loader.0`, `user_init.{0,1}`), `2` `precision` (`array_initialized.1`, `unit_string.0`), `0` unexpected
  - `plugins/wp/tests/wp_usage`: `19/20` identical, `1` `soundness_fix` (`code_spec.0`), `0` unexpected
  - `plugins/region/tests/code`: `9/11` identical, `2` `soundness_fix` (`assigns.0`, `garbled.0`), `0` unexpected
  - `plugins/region/tests/datamodels`: `3/3` identical, `0` unexpected
  - `plugins/region/tests/guards`: `18/19` identical, `1` `soundness_fix` (`separated.0`), `0` unexpected
  - `plugins/region/tests/region`: `4/4` identical, `0` unexpected

## Reproducing Offline

Run [`./run_wp_gap_v9_dropin.sh`](./run_wp_gap_v9_dropin.sh) inside an ephemeral `--network=none` `framac-dropin-src:local` container using `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (never `-v` host bind mounts on OneDrive).
