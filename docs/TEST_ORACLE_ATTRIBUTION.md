# Test-Oracle Attribution

This document covers what the fork's patch layers change in the output of Frama-C's own test suites, and what explains each change. It is Step 7 of Phase 3 of [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md).

Everything between the generated markers is rendered by [`../tools/ledger/render_docs.py`](../tools/ledger/render_docs.py) from two records:

- [`../ledger/ablation.json`](../ledger/ablation.json) (Tier 1), written by [`../tools/ledger/ablation.py`](../tools/ledger/ablation.py);
- [`../ledger/ablation_tier2.json`](../ledger/ablation_tier2.json) (Tier 2), written by [`../tools/ledger/ablation_tier2.py`](../tools/ledger/ablation_tier2.py).

Both tools write their record from runs in offline containers.

## How to read it

- **Layer level (Tier 1).** Each step applies one more layer to the upstream base, builds, and runs the suites. An output that differs between two steps was changed by the later step's layer. This is measured for every output: result logs, generated outputs (`gen_*.c`, `.dot`, `.csv` files of the oracle directories) and cram tests.
- **Former lists.** Each layer used to keep a hand-written list (`ptests_classification.json`) of the cases its patch changes, naming the issue it credited. Those lists, as they stood at the Tier 1 record's source commit, are called the former lists here. A case that a former list names is credited. Its issue numbers remain the list's claim.
- **Issue level (Tier 2).** Tier 2 selects each issue credited with enough changed cases. Its hunks are located through the hook rows of [`../ledger/hooks.json`](../ledger/hooks.json) and reverted on the last step, then the credited cases are run again. A case that goes back to the upstream output is explained by that issue's hunks. When another issue's row also claims one of the hunks, the issue is recorded as attributed at the layer level only (entangled hunks) and is not run.
- **Classification files.** `dropin-integration/<layer>/ptests_classification.json` is now written from these records by [`../tools/ledger/attribution.py`](../tools/ledger/attribution.py); its `rules` field defines each field. The category of an entry is one of:
  - the impact the ledger computes for the credited issues (`ledger/defects/`, from the package cases of Phase 3);
  - "not computed";
  - "unattributed", when no former list names the case.

## Tier 1: the layers one at a time

<!-- BEGIN GENERATED: oracle-run (python tools/ledger/render_docs.py) -->
Taken on `2026-12-15` in `framac-dropin-src:local` (`sha256:4df42b12398b`, Frama-C `438c6df4c2`). The fork's `verified-main` (`88bc8c268c`) was rebuilt on its upstream base `861727a356` one layer at a time, with the layer files of this repository at `4215c74c58`, and `72` upstream test suites ran at every step. Left out: `plugins/wp/tests/wp_manual` (its only test, manual.i, is DONTRUN outside config_qualif, so the default config defines no ptests_config alias there and dune exits 1 when it is named).

Step 0, the upstream base, is checked against its own oracles: `6,632` result logs, `0` differing, and `269` generated outputs, `0` differing (`18` files of the oracle directories are not written by the run).

| Step | Layer | Status | Plug-ins installed | Build (s) | ptests (s) | Oracles ptests reports | Failed commands |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 0 | `upstream-861727a356` | ran | `35` | `33.8` | `105.5` | `0` | `0` |
| 1 | `kernel_patch` | ran | `35` | `42.7` | `99.5` | `3` | `0` |
| 2 | `engine_patch` | ran | `35` | `26.7` | `106.1` | `8` | `0` |
| 3 | `non_eva_patch` | ran | `35` | `43.4` | `107.6` | `43` | `0` |
| 4 | `v4_patch` | ran | `35` | `46.5` | `101.5` | `72` | `0` |
| 5 | `v5_patch` | ran | `35` | `44.1` | `102.3` | `171` | `0` |
| 6 | `hptmap_kernel_patch` | ran | `35` | `43.5` | `395.2` | `171` | `0` |
| 7 | `v6_patch` | ran | `35` | `46.4` | `381.9` | `288` | `0` |
| 8 | `eva_ext_patch` | ran | `35` | `29.2` | `380.6` | `314` | `0` |
| 9 | `eva_core_v7_patch` | ran | `35` | `27.9` | `397.1` | `322` | `0` |
| 10 | `wp_full_v8_patch` | ran | `35` | `13.0` | `37.9` | `337` | `0` |
| 11 | `cil_acsl_full_v8_patch` | ran | `35` | `11.3` | `402.6` | `345` | `1` |
| 12 | `wp_gap_v9_patch` | ran | `35` | `14.2` | `395.6` | `356` | `1` |
| 13 | `eva_gap_v9_patch` | ran | `35` | `44.1` | `448.9` | `358` | `1` |
| 14 | `eva_tail_v10_patch` | ran | `35` | `28.5` | `374.5` | `358` | `1` |
| 15 | `glue_v10_patch` | ran | `35` | `10.5` | `353.4` | `358` | `1` |
| 16 | `kernel_v11_patch` | ran | `35` | `9.7` | `327.8` | `358` | `1` |
| 17 | `eva_domains` | ran | `36` | `9.4` | `14.2` | `358` | `1` |

The times are those of this one run. The steps share one dune build directory, so a test whose inputs a step leaves unchanged is not run again: a time does not measure a layer.
<!-- END GENERATED: oracle-run -->

## What each layer changes

<!-- BEGIN GENERATED: oracle-layers (python tools/ledger/render_docs.py) -->
Each row counts the entries of the layer's classification file (linked), which list every case with an output that changes at the layer's step. `engine_patch` had no former list: its harness keeps its own expectations in `reproducers/expect.json`, which is not changed. `eva_domains` has no directory here. `unified_patch` has no step: its patch is the union of the layers up to `v4_patch`, and its file lists only its former entries.

| Step | Layer | Cases changed here | Former list: this layer | Only another layer | None | Former entries with no change here | Generated outputs with no case |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | [`kernel_patch`](../dropin-integration/kernel_patch/ptests_classification.json) | `3` | `3` | `0` | `0` | `0` | `0` |
| 2 | [`engine_patch`](../dropin-integration/engine_patch/ptests_classification.json) (no former list) | `5` | `0` | `5` | `0` |  | `0` |
| 3 | [`non_eva_patch`](../dropin-integration/non_eva_patch/ptests_classification.json) | `34` | `6` | `23` | `5` | `0` | `0` |
| 4 | [`v4_patch`](../dropin-integration/v4_patch/ptests_classification.json) | `31` | `27` | `2` | `2` | `2` | `0` |
| 5 | [`v5_patch`](../dropin-integration/v5_patch/ptests_classification.json) | `88` | `37` | `3` | `45` | `2` | `0` |
| 6 | [`hptmap_kernel_patch`](../dropin-integration/hptmap_kernel_patch/ptests_classification.json) | `0` | `0` | `0` | `0` | `0` | `0` |
| 7 | [`v6_patch`](../dropin-integration/v6_patch/ptests_classification.json) | `119` | `76` | `16` | `27` | `18` | `6` |
| 8 | [`eva_ext_patch`](../dropin-integration/eva_ext_patch/ptests_classification.json) | `30` | `25` | `3` | `2` | `34` | `1` |
| 9 | [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/ptests_classification.json) | `9` | `7` | `2` | `0` | `71` | `1` |
| 10 | [`wp_full_v8_patch`](../dropin-integration/wp_full_v8_patch/ptests_classification.json) | `15` | `15` | `0` | `0` | `3` | `0` |
| 11 | [`cil_acsl_full_v8_patch`](../dropin-integration/cil_acsl_full_v8_patch/ptests_classification.json) | `9` | `2` | `1` | `6` | `50` | `0` |
| 12 | [`wp_gap_v9_patch`](../dropin-integration/wp_gap_v9_patch/ptests_classification.json) | `11` | `11` | `0` | `0` | `15` | `0` |
| 13 | [`eva_gap_v9_patch`](../dropin-integration/eva_gap_v9_patch/ptests_classification.json) | `4` | `4` | `0` | `0` | `95` | `5` |
| 14 | [`eva_tail_v10_patch`](../dropin-integration/eva_tail_v10_patch/ptests_classification.json) | `0` | `0` | `0` | `0` | `79` | `0` |
| 15 | [`glue_v10_patch`](../dropin-integration/glue_v10_patch/ptests_classification.json) | `2` | `1` | `1` | `0` | `60` | `0` |
| 16 | [`kernel_v11_patch`](../dropin-integration/kernel_v11_patch/ptests_classification.json) | `6` | `5` | `0` | `1` | `0` | `0` |
| 17 | `eva_domains` (no former list) | `0` | `0` | `0` | `0` |  | `0` |
|  | [`unified_patch`](../dropin-integration/unified_patch/ptests_classification.json) |  |  |  |  | `17` |  |
|  | [`wp_rte_ks_v12_patch`](../dropin-integration/wp_rte_ks_v12_patch/ptests_classification.json) (no former list) |  |  |  |  |  |  |
|  | [`s1_abstract_interp_v13_patch`](../dropin-integration/s1_abstract_interp_v13_patch/ptests_classification.json) (no former list) |  |  |  |  |  |  |
|  | [`s2_eva_domains_v14_patch`](../dropin-integration/s2_eva_domains_v14_patch/ptests_classification.json) (no former list) |  |  |  |  |  |  |
|  | [`s3_kernel_non_eva_v15_patch`](../dropin-integration/s3_kernel_non_eva_v15_patch/ptests_classification.json) (no former list) |  |  |  |  |  |  |
|  | [`s4_eva_ext_gap_v16_patch`](../dropin-integration/s4_eva_ext_gap_v16_patch/ptests_classification.json) (no former list) |  |  |  |  |  |  |

With every layer applied, `272` cases have result logs that differ from the upstream base; `242` of them are named by a former list and `30` by none. `87` generated outputs differ: `26` belong to a case that a former list names, `54` to a case that none names, and `7` to no case. `0` cram test differs, named by `0` former list.
<!-- END GENERATED: oracle-layers -->

## Tier 2: issues reverted one at a time

<!-- BEGIN GENERATED: oracle-tier2 (python tools/ledger/render_docs.py) -->
Taken on `2026-12-14` in the same image, on the last Tier 1 step (tree `fd1a63b90c`). An issue is selected when its former entries credit it with at least `5` cases that differ at the last step. Its hunks are found through the rows of [`../ledger/hooks.json`](../ledger/hooks.json), and it is run only when no other issue's row claims one of them; the rules are in the record.

The control run of the last step's tree, on the union of the suites run, installed `36` plug-ins; `0` of its `1,025` outputs differ from those of Tier 1's last step.

| Issue | Credited cases | Status | Hunks reverted | Back | Kept | Other | Collateral | With |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| #243 | `17` | layer-attributed (entangled hunks) |  |  |  |  |  | #205, #206, #207, #208 |
| #412 | `14` | layer-attributed (entangled hunks) |  |  |  |  |  | #410, #411, #413 |
| #402 | `13` | layer-attributed (entangled hunks) |  |  |  |  |  | #409 |
| #397 | `9` | layer-attributed (entangled hunks) |  |  |  |  |  | #407 |
| #399 | `9` | layer-attributed (entangled hunks) |  |  |  |  |  | #401, #403, #407 |
| #401 | `9` | layer-attributed (entangled hunks) |  |  |  |  |  | #396, #398, #399 |
| #127 | `8` | run | `2` | `7` | `1` | `0` | `0` |  |
| #288 | `8` | layer-attributed (entangled hunks) |  |  |  |  |  | #287 |
| #262 | `7` | run | `2` | `6` | `0` | `1` | `8` |  |
| #48 | `5` | run | `5` | `4` | `0` | `1` | `0` | kept, added by a layer: `plugins/eva/src/utils/engine_taint_hooks.ml` |
| #100 | `5` | layer-attributed (entangled hunks) |  |  |  |  |  | #97, #101; kept, added by a layer: `plugins/eva/src/utils/eva_ext_mthread.ml` |
| #182 | `5` | run | `4` | `0` | `5` | `0` | `0` |  |
| #260 | `5` | run | `9` | `0` | `1` | `4` | `5` |  |
| #314 | `5` | layer-attributed (entangled hunks) |  |  |  |  |  | #312 |
| #387 | `5` | run | `8` | `5` | `0` | `0` | `0` |  |
| #410 | `5` | layer-attributed (entangled hunks) |  |  |  |  |  | #412, #413, #415 |
<!-- END GENERATED: oracle-tier2 -->

## Unattributed changes

Every output below differs from the upstream base once every layer is applied, and no former list names its case.

<!-- BEGIN GENERATED: oracle-unattributed (python tools/ledger/render_docs.py) -->
Of these outputs, `3` go back to the upstream output when one issue's hunks are reverted in Tier 2; they are attributed by that revert and listed first. The others are unattributed.

#### Uncredited outputs that a Tier 2 revert brings back

| Output | Issue reverted |
| :--- | :--- |
| `plugins/e-acsl/tests/inductive/gen_add.0.c` | #262 |
| `plugins/e-acsl/tests/inductive/gen_even.0.c` | #262 |
| `plugins/e-acsl/tests/inductive/gen_iFM_esys.0.c` | #262 |

#### Result logs that no former list credits

| Case | Changed at |
| :--- | :--- |
| `plugins/acsl-importer/tests/basic/unroll_loops.12` | `cil_acsl_full_v8_patch` |
| `plugins/acsl-importer/tests/basic/unroll_loops.7` | `cil_acsl_full_v8_patch` |
| `plugins/acsl-importer/tests/basic/unroll_loops.8` | `cil_acsl_full_v8_patch` |
| `plugins/acsl-importer/tests/basic/unroll_loops.9` | `cil_acsl_full_v8_patch` |
| `plugins/constant_propagation/tests/constant_propagation/const_globals.0` | `cil_acsl_full_v8_patch` |
| `plugins/e-acsl/tests/bts/bts2192.0` | `v6_patch` |
| `plugins/e-acsl/tests/bts/bts2252.0` | `v6_patch` |
| `plugins/e-acsl/tests/bts/bts2386.0` | `cil_acsl_full_v8_patch` |
| `plugins/e-acsl/tests/bts/issue-eacsl-40.0` | `v6_patch` |
| `plugins/e-acsl/tests/builtin/strcat.0` | `v6_patch` |
| `plugins/e-acsl/tests/builtin/strcmp.0` | `v6_patch` |
| `plugins/e-acsl/tests/builtin/strcpy.0` | `v6_patch` |
| `plugins/e-acsl/tests/builtin/strlen.0` | `v6_patch` |
| `plugins/e-acsl/tests/concurrency/parallel_threads.0` | `v6_patch` |
| `plugins/e-acsl/tests/concurrency/sequential_threads.0` | `v6_patch` |
| `plugins/e-acsl/tests/concurrency/threads_debug.0` | `v6_patch` |
| `plugins/e-acsl/tests/concurrency/threads_safe_locations.0` | `v6_patch` |
| `plugins/e-acsl/tests/constructs/quantif.0` | `v6_patch` |
| `plugins/e-acsl/tests/memory/hidden_malloc.0` | `v6_patch` |
| `plugins/e-acsl/tests/memory/mainargs.0` | `v6_patch` |
| `plugins/e-acsl/tests/memory/memalign.0` | `v6_patch` |
| `plugins/e-acsl/tests/temporal/t_dpointer.0` | `eva_ext_patch` |
| `plugins/e-acsl/tests/temporal/t_fun_lib.0` | `v6_patch` |
| `plugins/e-acsl/tests/temporal/t_getenv.0` | `v6_patch` |
| `plugins/slicing/tests/slicing/unravel-variance.0` | `v6_patch` |
| `plugins/slicing/tests/slicing/unravel-variance.1` | `v6_patch` |
| `plugins/slicing/tests/slicing/unravel-variance.2` | `v6_patch` |
| `plugins/slicing/tests/slicing/unravel-variance.3` | `v6_patch` |
| `plugins/slicing/tests/slicing/unravel-variance.4` | `v6_patch` |
| `tests/libc/stdio_c.0` | `eva_ext_patch` |

#### Generated outputs whose case no former list credits

| Output | Case | Case's logs differ | Changed at |
| :--- | :--- | :--- | :--- |
| `plugins/e-acsl/tests/arith/gen_arith.0.c` | `plugins/e-acsl/tests/arith/arith.0` | no | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/arith/gen_arith.1.c` | `plugins/e-acsl/tests/arith/arith.1` | no | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/arith/gen_bitwise.0.c` | `plugins/e-acsl/tests/arith/bitwise.0` | no | `kernel_v11_patch` |
| `plugins/e-acsl/tests/arith/gen_cast.0.c` | `plugins/e-acsl/tests/arith/cast.0` | no | `v6_patch` |
| `plugins/e-acsl/tests/arith/gen_comparison.0.c` | `plugins/e-acsl/tests/arith/comparison.0` | no | `v4_patch` |
| `plugins/e-acsl/tests/arith/gen_comparison.1.c` | `plugins/e-acsl/tests/arith/comparison.1` | no | `v4_patch` |
| `plugins/e-acsl/tests/arith/gen_extended_quantifiers.0.c` | `plugins/e-acsl/tests/arith/extended_quantifiers.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/arith/gen_extended_quantifiers.1.c` | `plugins/e-acsl/tests/arith/extended_quantifiers.1` | no | `v5_patch` |
| `plugins/e-acsl/tests/arith/gen_let.1.c` | `plugins/e-acsl/tests/arith/let.1` | no | `v5_patch` |
| `plugins/e-acsl/tests/arith/gen_longlong.0.c` | `plugins/e-acsl/tests/arith/longlong.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/bts/gen_bts2252.0.c` | `plugins/e-acsl/tests/bts/bts2252.0` | yes | `v6_patch` |
| `plugins/e-acsl/tests/bts/gen_bts2386.0.c` | `plugins/e-acsl/tests/bts/bts2386.0` | yes | `cil_acsl_full_v8_patch` |
| `plugins/e-acsl/tests/bts/gen_issue-eacsl-177.0.c` | `plugins/e-acsl/tests/bts/issue-eacsl-177.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/builtin/gen_strcat.0.c` | `plugins/e-acsl/tests/builtin/strcat.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/builtin/gen_strcmp.0.c` | `plugins/e-acsl/tests/builtin/strcmp.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/builtin/gen_strcpy.0.c` | `plugins/e-acsl/tests/builtin/strcpy.0` | yes | `v6_patch` |
| `plugins/e-acsl/tests/builtin/gen_strlen.0.c` | `plugins/e-acsl/tests/builtin/strlen.0` | yes | `v6_patch` |
| `plugins/e-acsl/tests/concurrency/gen_parallel_threads.0.c` | `plugins/e-acsl/tests/concurrency/parallel_threads.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/concurrency/gen_sequential_threads.0.c` | `plugins/e-acsl/tests/concurrency/sequential_threads.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/concurrency/gen_threads_debug.0.c` | `plugins/e-acsl/tests/concurrency/threads_debug.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/concurrency/gen_threads_safe_locations.0.c` | `plugins/e-acsl/tests/concurrency/threads_safe_locations.0` | yes | `v6_patch` |
| `plugins/e-acsl/tests/constructs/gen_at.0.c` | `plugins/e-acsl/tests/constructs/at.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/constructs/gen_functions.1.c` | `plugins/e-acsl/tests/constructs/functions.1` | no | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/constructs/gen_printed_data.0.c` | `plugins/e-acsl/tests/constructs/printed_data.0` | no | `v6_patch` |
| `plugins/e-acsl/tests/constructs/gen_quantif.0.c` | `plugins/e-acsl/tests/constructs/quantif.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/inductive/gen_contrived.0.c` | `plugins/e-acsl/tests/inductive/contrived.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/inductive/gen_fibo.0.c` | `plugins/e-acsl/tests/inductive/fibo.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/inductive/gen_sign.0.c` | `plugins/e-acsl/tests/inductive/sign.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/libc/gen_mem.0.c` | `plugins/e-acsl/tests/libc/mem.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_call.0.c` | `plugins/e-acsl/tests/memory/call.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_freeable.0.c` | `plugins/e-acsl/tests/memory/freeable.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_hidden_malloc.0.c` | `plugins/e-acsl/tests/memory/hidden_malloc.0` | yes | `v6_patch` |
| `plugins/e-acsl/tests/memory/gen_initialized.0.c` | `plugins/e-acsl/tests/memory/initialized.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_local_var.0.c` | `plugins/e-acsl/tests/memory/local_var.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_mainargs.0.c` | `plugins/e-acsl/tests/memory/mainargs.0` | yes | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_memalign.0.c` | `plugins/e-acsl/tests/memory/memalign.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/memory/gen_memsize.0.c` | `plugins/e-acsl/tests/memory/memsize.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_ptr_init.0.c` | `plugins/e-acsl/tests/memory/ptr_init.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_valid.0.c` | `plugins/e-acsl/tests/memory/valid.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_valid_alias.0.c` | `plugins/e-acsl/tests/memory/valid_alias.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/memory/gen_vector.0.c` | `plugins/e-acsl/tests/memory/vector.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_dpointer.0.c` | `plugins/e-acsl/tests/temporal/t_dpointer.0` | yes | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_fun_lib.0.c` | `plugins/e-acsl/tests/temporal/t_fun_lib.0` | yes | `v5_patch`, `v6_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_fun_ptr.0.c` | `plugins/e-acsl/tests/temporal/t_fun_ptr.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_getenv.0.c` | `plugins/e-acsl/tests/temporal/t_getenv.0` | yes | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_global_init.0.c` | `plugins/e-acsl/tests/temporal/t_global_init.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_local_init.0.c` | `plugins/e-acsl/tests/temporal/t_local_init.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_malloc-asan.0.c` | `plugins/e-acsl/tests/temporal/t_malloc-asan.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_malloc.0.c` | `plugins/e-acsl/tests/temporal/t_malloc.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_memcpy.0.c` | `plugins/e-acsl/tests/temporal/t_memcpy.0` | no | `v5_patch` |
| `plugins/e-acsl/tests/temporal/gen_t_struct.0.c` | `plugins/e-acsl/tests/temporal/t_struct.0` | no | `v5_patch` |

#### Generated outputs whose name gives no case

| Output | Changed at |
| :--- | :--- |
| `plugins/eva/tests/mthread/ccfg_cfg.0.dot` | `v6_patch`, `eva_gap_v9_patch` |
| `plugins/eva/tests/mthread/one_var_multiple_threads_cfg.0.dot` | `v6_patch`, `eva_gap_v9_patch` |
| `plugins/eva/tests/mthread/philo_cfg.0.dot` | `v6_patch`, `eva_ext_patch`, `eva_gap_v9_patch` |
| `plugins/eva/tests/mthread/simple_cfg.1.dot` | `v6_patch`, `eva_gap_v9_patch` |
| `plugins/eva/tests/mthread/utf8_names_cfg.0.dot` | `v6_patch`, `eva_gap_v9_patch` |
| `plugins/eva/tests/value/red_alarms.csv` | `eva_core_v7_patch` |
| `plugins/report/tests/report/csv.csv` | `v6_patch` |

#### Cram tests that no former list credits

| Test | Changed at |
| :--- | :--- |

#### Credited cases that a Tier 2 revert did not bring back

| Issue | Case | Result |
| :--- | :--- | :--- |
| #127 | `plugins/eva/tests/secure_flow/malloc3.0` | kept |
| #262 | `plugins/e-acsl/tests/inductive/count.0` | other |
| #48 | `plugins/eva/tests/value/taint.0` | other |
| #182 | `plugins/e-acsl/tests/acsl-rte/rte.0` | kept |
| #182 | `plugins/e-acsl/tests/arith/let.0` | kept |
| #182 | `plugins/e-acsl/tests/arith/rationals.0` | kept |
| #182 | `plugins/e-acsl/tests/bts/issue-eacsl-172.0` | kept |
| #182 | `plugins/e-acsl/tests/constructs/let.0` | kept |
| #260 | `plugins/e-acsl/tests/bts/issue69.0` | kept |
| #260 | `plugins/e-acsl/tests/constructs/functions.0` | other |
| #260 | `plugins/e-acsl/tests/inductive/count.0` | other |
| #260 | `plugins/e-acsl/tests/inductive/gcd.0` | other |
| #260 | `plugins/e-acsl/tests/inductive/sum.0` | other |
<!-- END GENERATED: oracle-unattributed -->

## Where a former list and the measurement disagree

<!-- BEGIN GENERATED: oracle-mismatch (python tools/ledger/render_docs.py) -->
#### Cases changed at a step whose own layer's list does not name them

Another layer's former list names each of these cases; the step that changes it is the one listed first.

| Layer | Case | Outputs changed there | Named by |
| :--- | :--- | :--- | :--- |
| `engine_patch` | `plugins/eva/tests/secure_flow/loop3.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch`, `glue_v10_patch` |
| `engine_patch` | `plugins/eva/tests/secure_flow/loop4.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch`, `glue_v10_patch` |
| `engine_patch` | `plugins/eva/tests/secure_flow/loop5.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch`, `glue_v10_patch` |
| `engine_patch` | `plugins/eva/tests/secure_flow/malloc3.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch`, `glue_v10_patch` |
| `engine_patch` | `plugins/eva/tests/value/taint.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/aorai/tests/ya/test_factorial.0` | log | `v5_patch` |
| `non_eva_patch` | `plugins/e-acsl/tests/arith/neg_rte_int.0` | log, `plugins/e-acsl/tests/arith/gen_neg_rte_int.0.c` | `v5_patch` |
| `non_eva_patch` | `plugins/eva/tests/builtins/memchr.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/builtins/memset.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/builtins/strchr.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/builtins/strlen.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/builtins/strnlen2.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/builtins/wcslen.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/float/const.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/float/conv.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/float/div.0` | log | `v6_patch`, `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/alias.5` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/cast.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/deep_conditionals.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/local.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/overflow_cast_float_int.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/ptr_relation.1` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/ptr_relation.2` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `plugins/eva/tests/value/small_conditionals.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `non_eva_patch` | `tests/libc/float_gcc_builtins.3` | log | `v6_patch` |
| `non_eva_patch` | `tests/libc/float_gcc_builtins.4` | log | `v6_patch` |
| `non_eva_patch` | `tests/spec/abrupt.0` | log | `v4_patch`, `v6_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `glue_v10_patch` |
| `non_eva_patch` | `tests/spec/bts0283.0` | log | `v4_patch`, `v6_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `glue_v10_patch` |
| `v4_patch` | `plugins/eva/tests/value/alias.5` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `v4_patch` | `plugins/wp/tests/wp_tip/split.0` | log | `non_eva_patch`, `wp_full_v8_patch`, `wp_gap_v9_patch`, `glue_v10_patch` |
| `v5_patch` | `plugins/e-acsl/tests/format/printf.0` | `plugins/e-acsl/tests/format/gen_printf.0.c` | `v6_patch` |
| `v5_patch` | `plugins/e-acsl/tests/libc/str.0` | `plugins/e-acsl/tests/libc/gen_str.0.c` | `v6_patch` |
| `v5_patch` | `tests/spec/statement_behavior.0` | log | `v6_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `glue_v10_patch` |
| `v6_patch` | `plugins/e-acsl/tests/acsl-rte/rte.0` | `plugins/e-acsl/tests/acsl-rte/gen_rte.0.c` | `v5_patch` |
| `v6_patch` | `plugins/e-acsl/tests/arith/neg_rte_int.0` | `plugins/e-acsl/tests/arith/gen_neg_rte_int.0.c` | `v5_patch` |
| `v6_patch` | `plugins/e-acsl/tests/arith/rationals.0` | `plugins/e-acsl/tests/arith/gen_rationals.0.c` | `v5_patch` |
| `v6_patch` | `plugins/e-acsl/tests/bts/issue-eacsl-172.0` | `plugins/e-acsl/tests/bts/gen_issue-eacsl-172.0.c` | `v5_patch` |
| `v6_patch` | `plugins/e-acsl/tests/constructs/functions.0` | `plugins/e-acsl/tests/constructs/gen_functions.0.c` | `v5_patch` |
| `v6_patch` | `plugins/e-acsl/tests/constructs/let.0` | `plugins/e-acsl/tests/constructs/gen_let.0.c` | `v5_patch` |
| `v6_patch` | `plugins/eva/tests/numerors/numerors.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `v6_patch` | `plugins/eva/tests/value/equality.0` | log | `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `v6_patch` | `plugins/eva/tests/value/gauges.0` | log | `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `v6_patch` | `plugins/eva/tests/value/multi_taint.0` | log | `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `v6_patch` | `plugins/eva/tests/value/overflow_cast_float_int.0` | log | `eva_ext_patch`, `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `v6_patch` | `plugins/eva/tests/value/summary.3` | log | `eva_core_v7_patch`, `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `eva_tail_v10_patch` |
| `v6_patch` | `plugins/rte/tests/basic/float_to_int.0` | log | `non_eva_patch`, `glue_v10_patch` |
| `v6_patch` | `plugins/rte/tests/basic/precond.0` | log | `glue_v10_patch` |
| `v6_patch` | `plugins/rte/tests/manual/float.0` | log | `non_eva_patch`, `glue_v10_patch` |
| `v6_patch` | `tests/misc/booleans.0` | log | `cil_acsl_full_v8_patch`, `eva_gap_v9_patch` |
| `eva_ext_patch` | `plugins/e-acsl/tests/format/printf.0` | log | `v6_patch` |
| `eva_ext_patch` | `tests/libc/string_c.0` | log | `v6_patch` |
| `eva_ext_patch` | `tests/spec/behavior_assert.0` | log | `cil_acsl_full_v8_patch`, `eva_gap_v9_patch`, `glue_v10_patch` |
| `eva_core_v7_patch` | `plugins/pdg/tests/pdg/top_pdg_input.0` | log | `glue_v10_patch` |
| `eva_core_v7_patch` | `tests/misc/help-messages.8` | log | `cil_acsl_full_v8_patch`, `eva_gap_v9_patch` |
| `cil_acsl_full_v8_patch` | `plugins/impact/tests/impact/loop2.0` | log | `v4_patch` |
| `glue_v10_patch` | `plugins/e-acsl/tests/arith/rationals.0` | `plugins/e-acsl/tests/arith/gen_rationals.0.c` | `v5_patch` |

#### Former entries whose case no step changes

| Layer | Case | Issues |
| :--- | :--- | :--- |
| `v6_patch` | `tests/pretty_printing/annotations.0` | #222 |
| `cil_acsl_full_v8_patch` | `tests/pretty_printing/annotations.0` | #222 |
| `eva_gap_v9_patch` | `tests/pretty_printing/annotations.0` | #222 |

Of the other former entries with no change at their own step, `285` name a case that changes at a step whose list also names it (a list that repeats earlier layers' entries), and `158` name a case that changes only at steps whose lists do not name it; each such case is in the first table.
<!-- END GENERATED: oracle-mismatch -->

## Recorded for follow-up

The runs above found the following. Phase 3 does not fix them.

<!-- BEGIN GENERATED: oracle-follow-up (python tools/ledger/render_docs.py) -->
| Recorded at the last step | Since |
| :--- | :--- |
| command of `plugins/e-acsl/tests/bts/bts2386.0` fails | `cil_acsl_full_v8_patch` |
| the build writes `plugins/wp/share/why3/frama_c_wp/membytes_be.mlw` | `non_eva_patch` |
| the build writes `plugins/wp/share/why3/frama_c_wp/membytes_le.mlw` | `non_eva_patch` |
<!-- END GENERATED: oracle-follow-up -->

- **Fork regressions.** Three tests break on the fork but pass on the upstream base. They are behaviours of the fork's layers, not defects of stock Frama-C:
  - the command of `plugins/e-acsl/tests/bts/bts2386.0` fails;
  - the command of `tests/pretty_printing/annotations.0` fails;
  - the cram test `tests/misc/machdep.t` stops on the unbound logic variable `__FC_EFAULT` of the patched `signal.h`, under a custom machdep.
- **Test time.** The ptests time rises at `hptmap_kernel_patch`, a step that changes no output (see the Tier 1 table). This is not investigated; it is recorded for step S1 of Phase 4 of the plan.
- **Fork assessment.** The fork's own assessment (`verified/scripts/run_fork_assessment.py`) names `plugins/wp/tests/wp_manual`, whose only test does not run in the default configuration.
- **Generated files.** The build writes the two `membytes` Why3 files listed above, and `verified-main` does not commit them.
