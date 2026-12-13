<!-- BEGIN GENERATED: catalog-header (python tools/ledger/render_docs.py) -->
# Frama-C Defect Catalog

Back to [repository overview](../README.md).

`461` rows, `411` citing a GitHub issue (`411` distinct issues). Rows cover the fifty stages, drop-in integration ([`../dropin-integration/`](../dropin-integration/README.md)) and `wp-why3-proofcheck` ([`../wp-why3-proofcheck/`](../wp-why3-proofcheck/README.md)). The failure class of a row is this project's own label. The tables are descriptions written by hand; what the ledger has on record for the rows of the stage reports is in [Evidence on record](#evidence-on-record).
<!-- END GENERATED: catalog-header -->

<!-- BEGIN GENERATED: catalog-evidence (python tools/ledger/render_docs.py) -->
## Evidence on record

The tables further down are descriptions written by hand; their column headers name the Frama-C version each was written against, and nothing in them is recomputed. This section is generated from [`../ledger/defects/`](../ledger/defects) by [`../tools/ledger/render_docs.py`](../tools/ledger/render_docs.py). It grades the rows that the stages' differential reports list (`<stage>/diff/diff_report.json`) and, for an issue that no report lists, the rows written from a case of the package runs: `490` rows in `49` stages, `1` of them from a case. A report row and a catalog row are the same defect only where the catalog row quotes the row's identifier.

The runs behind this section used stock Frama-C `35.0~~dev (Bromine)` in an offline container, on `2026-12-12`. The image keeps a source tree; that its `frama-c` was built from that tree is not something a run shows.

| Tier | What is on record | Rows |
| :--- | :--- | ---: |
| `cli` | The ledger ran the row's reproducer and its control as the stage commits them. Each ran to an answer and met every committed check, at least one of them being an output the reproducer must show. This is the only tier counted as confirmed | `117` |
| `probe` | The stage's differential script was replayed and passed, the report in the tree is the one that run wrote, the script gave no source file to `frama-c`, and it computes the mark of the row in a file that was read. The ledger read no output of the run | `10` |
| none | Everything else, by state in the table of each stage below | `363` |

`42` rows have an impact (soundness, crash, precision) and a reachability, computed from the runs of [`../ledger/package_runs.json`](../ledger/package_runs.json) for their issue by the rules of the alignment plan. For every other row the class shown is the label its stage gave it.

The mark of a `probe` row is a comparison made by its stage's own script, which the ledger did not check against an oracle of its own. What the script computes, as read in the file named:

- `Fval_core` ([`../fval-verified/diff/diff_probe.ml`](../fval-verified/diff/diff_probe.ml)): `check_bug` calls the kernel's `Fval` function on one input per row, tests that the result is well formed and tests it against a check written in the probe; a call that raises counts as not sound, and that is what the rows `bug_fval_backward_add` and `bug_fval_backward_sub` record. The mark is that the kernel's result fails and that the extracted core's result passes, and the script passes only when the mark holds for every row.
- `Ival_core` ([`../ival-verified/diff/diff_probe.ml`](../ival-verified/diff/diff_probe.ml)): `check_bug` calls the kernel's `Int_interval` function on one input per row, tests that the result is well formed and tests it against a check written in the probe; a call that raises counts as not sound. The mark is that the kernel's result fails and that the results of both extracted cores pass, and the script passes only when the mark holds for every row.
- `Offsetmap_core` ([`../offsetmap-verified/diff/diff_probe.ml`](../offsetmap-verified/diff/diff_probe.ml)): Each row has a comparison of its own on what the kernel's `Cvalue.V_Offsetmap` or `V_Or_Uninitialized` function returns. `bug_paste_slice_bottom` records an exception raised by the kernel function; `bug_v_or_uninit_widen` and `bug_update_itv_isotropic` judge the kernel's result with the inclusion test of the stage's own extracted core. The script passes only when the mark holds for every row.

### Records of a run

Two kinds of record are per row, and they are counted apart. A call of the stage's script is given to a row by the file it names: by the name alone where the script ran that name in one directory, and from a folder the row names where it ran it in several.

| Record | Rows |
| :--- | ---: |
| A command line run by the ledger on the stock image, its output read against what the stage commits | `158` |
| A call of `frama-c` made by the stage's own script on a file that only the row names; the ledger saw it run and read nothing | `271` |
| At least one of the two | `288` |
| Both | `141` |
| Neither of the two | `202` |

The ledger ran `424` command lines of `13` stages: `351` have an output check committed by their stage, `1` have exit checks only and `72` have no committed check. The recorder saw `4,525` calls of `frama-c` in the replays of `48` stages; `697` name a source file that exactly one row names and `3,828` do not. `3` stages made calls and none on a source file; the file in which the script computes the marks was read for `3` of them. `5` calls have no end on record: the limit of time of their caller killed the recorder, and the program with it (`0` of them could have run on behind their caller).

A third record is per stage: `483` rows belong to a stage whose script passed a recorded replay of its current inputs and wrote the report in the tree. That says the script ran; for a row it says only what the script computes about that row.

### Issues

`456` rows have a GitHub issue: the one their report names, else the one a reviewed entry of [`../ledger/defects.toml`](../ledger/defects.toml) gives, else the one cited by the single catalog row that names them, else the single issue whose body names their identifier or one of their source files, or, for a row written from a case, the case's issue; `34` rows have no issue. Of the `444` issues of the committed snapshot, `428` are reached by a row and `16` by none.

<details>
<summary>Issues of the snapshot that no row of the ledger names</summary>

[#1](https://github.com/Harvester57/Frama-C-verification/issues/1), [#2](https://github.com/Harvester57/Frama-C-verification/issues/2), [#3](https://github.com/Harvester57/Frama-C-verification/issues/3), [#5](https://github.com/Harvester57/Frama-C-verification/issues/5), [#6](https://github.com/Harvester57/Frama-C-verification/issues/6), [#7](https://github.com/Harvester57/Frama-C-verification/issues/7), [#23](https://github.com/Harvester57/Frama-C-verification/issues/23), [#180](https://github.com/Harvester57/Frama-C-verification/issues/180), [#181](https://github.com/Harvester57/Frama-C-verification/issues/181), [#298](https://github.com/Harvester57/Frama-C-verification/issues/298), [#420](https://github.com/Harvester57/Frama-C-verification/issues/420), [#421](https://github.com/Harvester57/Frama-C-verification/issues/421), [#440](https://github.com/Harvester57/Frama-C-verification/issues/440), [#441](https://github.com/Harvester57/Frama-C-verification/issues/441), [#442](https://github.com/Harvester57/Frama-C-verification/issues/442), [#444](https://github.com/Harvester57/Frama-C-verification/issues/444)

</details>

### By stage

| # | Core | Rows | With an issue | `cli` | `probe` | No tier | Run by the ledger | Call of the stage script |
| :-: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Ival_core` | 3 | 0 | 0 | 3 | 0 | 0 | 0 |
| 2 | `Fval_core` | 3 | 1 | 0 | 3 | 0 | 0 | 0 |
| 3 | `Offsetmap_core` | 4 | 0 | 0 | 4 | 0 | 0 | 0 |
| 4 | `Cvalue_core` | 8 | 2 | 0 | 0 | 8 | 0 | 0 |
| 5 | `Octagons_core` | 3 | 2 | 0 | 0 | 3 | 0 | 0 |
| 6 | `Model_core` | 18 | 7 | 0 | 0 | 18 | 0 | 0 |
| 7 | `Engine_core` | 2 | 1 | 0 | 0 | 2 | 0 | 1 |
| 8 | `Gauges_core` | 2 | 2 | 0 | 0 | 2 | 0 | 2 |
| 9 | `RichEngine_core` | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10 | `Equality_core` | 4 | 4 | 0 | 0 | 4 | 0 | 4 |
| 11 | `Multidim_core` | 10 | 8 | 0 | 0 | 10 | 10 | 10 |
| 12 | `MemExec_core` | 3 | 3 | 0 | 0 | 3 | 0 | 0 |
| 13 | `MultidimGlue_core` | 10 | 8 | 0 | 0 | 10 | 0 | 10 |
| 14 | `BitwiseOffsm_core` | 8 | 8 | 0 | 0 | 8 | 0 | 0 |
| 15 | `SubdividedEval_core` | 1 | 1 | 0 | 0 | 1 | 0 | 1 |
| 16 | `Taint_core` | 8 | 8 | 0 | 0 | 8 | 0 | 8 |
| 17 | `BuiltinsMem_core` | 8 | 8 | 0 | 0 | 8 | 0 | 0 |
| 18 | `SymbolicLocs_core` | 5 | 5 | 0 | 0 | 5 | 0 | 5 |
| 19 | `LogicEval_core` | 13 | 13 | 0 | 0 | 13 | 0 | 13 |
| 20 | `InitScoping_core` | 6 | 6 | 0 | 0 | 6 | 0 | 0 |
| 21 | `Partitioning_core` | 4 | 4 | 0 | 0 | 4 | 0 | 4 |
| 22 | `Traces_core` | 10 | 10 | 0 | 0 | 10 | 0 | 6 |
| 23 | `Mthread_core` | 9 | 9 | 0 | 0 | 9 | 0 | 9 |
| 24 | `DomainProduct_core` | 2 | 2 | 0 | 0 | 2 | 0 | 0 |
| 25 | `BuiltinsFloat_core` | 5 | 5 | 0 | 0 | 5 | 0 | 0 |
| 26 | `EvalTransfer_core` | 3 | 3 | 0 | 0 | 3 | 3 | 3 |
| 27 | `InoutSign_core` | 4 | 4 | 0 | 0 | 4 | 0 | 4 |
| 28 | `ApronGlue_core` | 5 | 5 | 0 | 0 | 5 | 0 | 0 |
| 29 | `LogicEvalExt_core` | 7 | 7 | 0 | 0 | 7 | 0 | 7 |
| 30 | `Numerors_core` | 12 | 12 | 0 | 0 | 12 | 0 | 0 |
| 31 | `EvaInfra_core` | 14 | 14 | 0 | 0 | 14 | 0 | 0 |
| 32 | `WpQed_core` | 34 | 34 | 0 | 0 | 34 | 0 | 24 |
| 33 | `Eacsl_core` | 10 | 10 | 0 | 0 | 10 | 0 | 10 |
| 34 | `Cil_core` | 13 | 13 | 0 | 0 | 13 | 0 | 12 |
| 35 | `Rte_core` | 6 | 6 | 0 | 0 | 6 | 0 | 6 |
| 36 | `EvaGlue_core` | 8 | 8 | 0 | 0 | 8 | 7 | 0 |
| 37 | `KernelSpec_core` | 11 | 9 | 0 | 0 | 11 | 9 | 10 |
| 38 | `WpVc_core` | 12 | 12 | 12 | 0 | 0 | 12 | 12 |
| 39 | `WpRegionWhy3_core` | 16 | 16 | 16 | 0 | 0 | 16 | 16 |
| 40 | `AcslTyping_core` | 7 | 7 | 7 | 0 | 0 | 7 | 7 |
| 41 | `CilTransform_core` | 11 | 11 | 0 | 0 | 11 | 0 | 0 |
| 42 | `WpBackend_core` | 12 | 12 | 11 | 0 | 1 | 12 | 12 |
| 43 | `FromPdgSlicing_core` | 20 | 20 | 14 | 0 | 6 | 17 | 20 |
| 44 | `EacslExt_core` | 28 | 28 | 0 | 0 | 28 | 0 | 0 |
| 45 | `Parser_core` | 11 | 11 | 11 | 0 | 0 | 11 | 11 |
| 46 | `SpecializedPlugins_core` | 36 | 36 | 0 | 0 | 36 | 0 | 0 |
| 47 | `Hptmap_core` | 4 | 4 | 0 | 0 | 4 | 0 | 0 |
| 48 | `KernelStdlibAux_core` | 38 | 38 | 31 | 0 | 7 | 38 | 35 |
| 49 | `WpGap_core` | 9 | 9 | 8 | 0 | 1 | 9 | 9 |
| 50 | `EvaGap_core` | 10 | 10 | 7 | 0 | 3 | 7 | 0 |

### Rows

<details>
<summary><code>Ival_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_backward_mult_int_left` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |
| `bug_c_rem` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |
| `bug_complement_under` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |

</details>

<details>
<summary><code>Fval_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_fval_backward_add` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |
| `bug_fval_backward_cast` | [#4](https://github.com/Harvester57/Frama-C-verification/issues/4) | none | `probe` | stage script replayed; the mark of the row is computed by that run |
| `bug_fval_backward_sub` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |

</details>

<details>
<summary><code>Offsetmap_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_paste_slice_bottom` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |
| `bug_update_itv_isotropic` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |
| `bug_update_under_overlap` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |
| `bug_v_or_uninit_widen` | none | none | `probe` | stage script replayed; the mark of the row is computed by that run |

</details>

<details>
<summary><code>Cvalue_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_cvalue_backward_binop_float` | none | crash | none | names no reproducer |
| `bug_cvalue_cast_int_to_float_inverse_int` | none | crash | none | names no reproducer |
| `bug_cvalue_cast_int_to_int_float` | none | crash | none | names no reproducer |
| `bug_cvalue_forward_assume_pointer_float` | [#20](https://github.com/Harvester57/Frama-C-verification/issues/20) | soundness_alarm_defect | none | names no reproducer |
| `bug_cvalue_forward_binop_int_float` | none | crash | none | names no reproducer |
| `bug_cvalue_merge_distinct_bits_float` | none | crash | none | names no reproducer |
| `bug_int_val_forward_comp` | none | precision_defect | none | names no reproducer |
| `bug_ival_narrow_zero_neg_zero` | [#8](https://github.com/Harvester57/Frama-C-verification/issues/8) | soundness_lattice_violation | none | names no reproducer |

</details>

<details>
<summary><code>Octagons_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_octagon_eval_ne_missing` | none | none | none | names no reproducer |
| `bug_octagon_minuspp_unscaled` | [#10](https://github.com/Harvester57/Frama-C-verification/issues/10) | none | none | names no reproducer |
| `bug_octagon_self_indirect_sub_delta` | [#9](https://github.com/Harvester57/Frama-C-verification/issues/9) | none | none | names no reproducer |

</details>

<details>
<summary><code>Model_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_base_offset_for_validity_bitfield_false` | none | crash | none | names no reproducer |
| `bug_lmap_add_binding_exact_multibase` | [#14](https://github.com/Harvester57/Frama-C-verification/issues/14) | soundness | none | names no reproducer |
| `bug_lmap_bitwise_add_binding_loc_exact_imprecise` | [#15](https://github.com/Harvester57/Frama-C-verification/issues/15) | soundness | none | names no reproducer |
| `bug_lmap_bitwise_bottom_top_zone` | none | precision_defect | none | names no reproducer |
| `bug_lmap_bitwise_is_included_fast_path` | [#13](https://github.com/Harvester57/Frama-C-verification/issues/13) | soundness | none | names no reproducer |
| `bug_lmap_merge_into_top` | [#16](https://github.com/Harvester57/Frama-C-verification/issues/16) | soundness | none | names no reproducer |
| `bug_lmap_paste_all_invalid_unchanged` | [#443](https://github.com/Harvester57/Frama-C-verification/issues/443) | precision_defect | none | names no reproducer |
| `bug_lmap_paste_size0_garbled_dst` | [#17](https://github.com/Harvester57/Frama-C-verification/issues/17) | soundness | none | names no reproducer |
| `bug_lmap_write_empty_base` | none | precision_defect | none | names no reproducer |
| `bug_locations_overlaps_partial_prefix` | [#12](https://github.com/Harvester57/Frama-C-verification/issues/12) | soundness | none | names no reproducer |
| `bug_memory_zone_of_bases_extra_bit` | none | precision_defect | none | names no reproducer |
| `design_bits_to_bytes_under_unaligned` | none | design_assumption | none | names no reproducer |
| `design_cvalue_missing_var_is_bottom` | none | design_assumption | none | names no reproducer |
| `design_lmap_narrow_allocated_bottom` | none | design_assumption | none | names no reproducer |
| `precond_cvalue_reduce_imprecise_loc` | none | precondition | none | names no reproducer |
| `precond_lmap_bitwise_invalid_base` | none | precondition | none | names no reproducer |
| `precond_lmap_replace_base_size_mismatch` | none | precondition | none | names no reproducer |
| `precond_lmap_widen_not_included` | none | precondition | none | names no reproducer |

</details>

<details>
<summary><code>Engine_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_alarmset_combine_noncanonical` | none | precision_defect | none | names a reproducer that cannot be run as written |
| `bug_stale_status_after_tuning_revert` | [#11](https://github.com/Harvester57/Frama-C-verification/issues/11) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>Gauges_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_gauges_absolute_pointer_wrap` | [#19](https://github.com/Harvester57/Frama-C-verification/issues/19) | soundness_outside_iso_c | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_gauges_pointer_narrow_cast` | [#18](https://github.com/Harvester57/Frama-C-verification/issues/18) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

`RichEngine_core`: its report's defect list is empty.

<details>
<summary><code>Equality_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_addr_field_stale` | [#21](https://github.com/Harvester57/Frama-C-verification/issues/21) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_addr_index_stale` | [#21](https://github.com/Harvester57/Frama-C-verification/issues/21) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_rec_unscope_modified_zone` | [#22](https://github.com/Harvester57/Frama-C-verification/issues/22) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_startof_stale` | [#21](https://github.com/Harvester57/Frama-C-verification/issues/21) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>Multidim_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_multidim_copy_loses_referers` | [#25](https://github.com/Harvester57/Frama-C-verification/issues/25) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_linearity_addrof` | [#30](https://github.com/Harvester57/Frama-C-verification/issues/30) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_memexec_stale_bounds` | [#31](https://github.com/Harvester57/Frama-C-verification/issues/31) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_oracle_addrof_crash` | none | crash | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_partition_empty_crash` | none | crash | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_pointer_index_range` | [#29](https://github.com/Harvester57/Frama-C-verification/issues/29) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_scope_drops_referers` | [#28](https://github.com/Harvester57/Frama-C-verification/issues/28) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_union_padding` | [#24](https://github.com/Harvester57/Frama-C-verification/issues/24) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_unsigned_wrap_bound` | [#26](https://github.com/Harvester57/Frama-C-verification/issues/26) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_multidim_unsigned_wrap_incr` | [#27](https://github.com/Harvester57/Frama-C-verification/issues/27) | soundness | none | run by the ledger; the stage commits no expected output for it |

</details>

<details>
<summary><code>MemExec_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_oct_rec_finalize` | [#32](https://github.com/Harvester57/Frama-C-verification/issues/32) | none | none | names no reproducer |
| `live_taint_memexec_acsl` | [#34](https://github.com/Harvester57/Frama-C-verification/issues/34) | none | none | names no reproducer |
| `live_taint_rec_unscope` | [#33](https://github.com/Harvester57/Frama-C-verification/issues/33) | none | none | names no reproducer |

</details>

<details>
<summary><code>MultidimGlue_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_multidim_copy_loses_referers` | [#25](https://github.com/Harvester57/Frama-C-verification/issues/25) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_linearity_addrof` | [#30](https://github.com/Harvester57/Frama-C-verification/issues/30) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_memexec_stale_bounds` | [#31](https://github.com/Harvester57/Frama-C-verification/issues/31) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_oracle_addrof_crash` | none | crash | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_partition_empty_crash` | none | crash | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_pointer_index_range` | [#29](https://github.com/Harvester57/Frama-C-verification/issues/29) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_scope_drops_referers` | [#28](https://github.com/Harvester57/Frama-C-verification/issues/28) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_union_padding` | [#24](https://github.com/Harvester57/Frama-C-verification/issues/24) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_unsigned_wrap_bound` | [#26](https://github.com/Harvester57/Frama-C-verification/issues/26) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_multidim_unsigned_wrap_incr` | [#27](https://github.com/Harvester57/Frama-C-verification/issues/27) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>BitwiseOffsm_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `offsm_bnot_float_crash` | [#38](https://github.com/Harvester57/Frama-C-verification/issues/38) | none | none | names no reproducer |
| `offsm_cast_signed_uninit_botvalue` | [#37](https://github.com/Harvester57/Frama-C-verification/issues/37) | none | none | names no reproducer |
| `offsm_domain_store_size0_garbled_dst` | [#17](https://github.com/Harvester57/Frama-C-verification/issues/17) | none | none | names no reproducer |
| `offsm_domain_store_top_size_crash` | [#40](https://github.com/Harvester57/Frama-C-verification/issues/40) | none | none | names no reproducer |
| `offsm_merge_list_negative_rem` | [#35](https://github.com/Harvester57/Frama-C-verification/issues/35) | none | none | names no reproducer |
| `offsm_merge_list_size_mismatch_crash` | [#39](https://github.com/Harvester57/Frama-C-verification/issues/39) | none | none | names no reproducer |
| `offsm_read_bit_uninit_to_zero` | [#36](https://github.com/Harvester57/Frama-C-verification/issues/36) | none | none | names no reproducer |
| `offsm_shift_cast_no_strengthen` | [#41](https://github.com/Harvester57/Frama-C-verification/issues/41) | none | none | names no reproducer |

</details>

<details>
<summary><code>SubdividedEval_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_subdiv_volatile_lvalue_unsound` | [#42](https://github.com/Harvester57/Frama-C-verification/issues/42) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>Taint_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_taint_auto_taint_arg_only_first_byte` | [#47](https://github.com/Harvester57/Frama-C-verification/issues/47) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_taint_is_included_ignores_assume_stmts` | [#43](https://github.com/Harvester57/Frama-C-verification/issues/43) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_taint_logic_assign_drops_control_and_lhs_taint` | [#45](https://github.com/Harvester57/Frama-C-verification/issues/45) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_taint_logic_assign_misclassifies_indirect_as_direct` | [#46](https://github.com/Harvester57/Frama-C-verification/issues/46) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_taint_memexec_acsl_taint_dropped` | [#34](https://github.com/Harvester57/Frama-C-verification/issues/34) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_taint_recursive_unscope_drops_caller_taint` | [#33](https://github.com/Harvester57/Frama-C-verification/issues/33) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_taint_slevel_one_sided_branch_drops_taint` | [#48](https://github.com/Harvester57/Frama-C-verification/issues/48) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_taint_start_call_ignores_callee_fnptr` | [#44](https://github.com/Harvester57/Frama-C-verification/issues/44) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>BuiltinsMem_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_calloc_reallocarray_off_by_one_max_bytes` | [#56](https://github.com/Harvester57/Frama-C-verification/issues/56) | crash_and_soundness | none | names no reproducer |
| `bug_is_base_aligned_div_by_zero` | [#50](https://github.com/Harvester57/Frama-C-verification/issues/50) | crash | none | names no reproducer |
| `bug_memset_imprecise_extra_oob_bottom` | [#49](https://github.com/Harvester57/Frama-C-verification/issues/49) | soundness | none | names no reproducer |
| `bug_realloc_imprecise_loses_data` | [#55](https://github.com/Harvester57/Frama-C-verification/issues/55) | soundness | none | names no reproducer |
| `bug_string_read_exact_char_truncate` | [#51](https://github.com/Harvester57/Frama-C-verification/issues/51) | soundness | none | names no reproducer |
| `bug_string_return_pointer_null_overwrite` | [#52](https://github.com/Harvester57/Frama-C-verification/issues/52) | soundness | none | names no reproducer |
| `bug_string_return_top_crash` | [#53](https://github.com/Harvester57/Frama-C-verification/issues/53) | crash | none | names no reproducer |
| `bug_vla_free_strong_on_weak_base` | [#54](https://github.com/Harvester57/Frama-C-verification/issues/54) | soundness | none | names no reproducer |

</details>

<details>
<summary><code>SymbolicLocs_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_free_dangling` | [#59](https://github.com/Harvester57/Frama-C-verification/issues/59) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_memexec_merge_crash` | [#58](https://github.com/Harvester57/Frama-C-verification/issues/58) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_memexec_stale_reuse` | [#57](https://github.com/Harvester57/Frama-C-verification/issues/57) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_recursive_finalize_stale` | [#60](https://github.com/Harvester57/Frama-C-verification/issues/60) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_recursive_start_stale` | [#61](https://github.com/Harvester57/Frama-C-verification/issues/61) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>LogicEval_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_block_length_etype_crash` | [#88](https://github.com/Harvester57/Frama-C-verification/issues/88) | crash | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_bnot_unsigned_etype` | [#82](https://github.com/Harvester57/Frama-C-verification/issues/82) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_bool_cast_noop` | [#87](https://github.com/Harvester57/Frama-C-verification/issues/87) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_comprehension_under_separated` | [#94](https://github.com/Harvester57/Frama-C-verification/issues/94) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_float_to_int_cast_range` | [#89](https://github.com/Harvester57/Frama-C-verification/issues/89) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_inactive_behavior_invalid` | [#93](https://github.com/Harvester57/Frama-C-verification/issues/93) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_integer_var_real_narrow_crash` | [#90](https://github.com/Harvester57/Frama-C-verification/issues/90) | crash | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_nexists_positive_reduce` | [#83](https://github.com/Harvester57/Frama-C-verification/issues/83) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_not_aligned_reduce` | [#84](https://github.com/Harvester57/Frama-C-verification/issues/84) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_not_initialized_aggregate` | [#86](https://github.com/Harvester57/Frama-C-verification/issues/86) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_subset_maybe_empty` | [#85](https://github.com/Harvester57/Frama-C-verification/issues/85) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_valid_const_empty` | [#91](https://github.com/Harvester57/Frama-C-verification/issues/91) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_valid_label_ignored` | [#92](https://github.com/Harvester57/Frama-C-verification/issues/92) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>InitScoping_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_cvalue_init_float_ignores_special_float` | [#65](https://github.com/Harvester57/Frama-C-verification/issues/65) | soundness | none | names no reproducer |
| `bug_lib_entry_fc_mutable_strinit_crash` | [#64](https://github.com/Harvester57/Frama-C-verification/issues/64) | crash | none | names no reproducer |
| `bug_lib_entry_union_const_overwrite` | [#63](https://github.com/Harvester57/Frama-C-verification/issues/63) | soundness | none | names no reproducer |
| `bug_memset_drops_clobbered_locals` | [#67](https://github.com/Harvester57/Frama-C-verification/issues/67) | soundness | none | names no reproducer |
| `bug_recursion_clob_base_rename` | [#66](https://github.com/Harvester57/Frama-C-verification/issues/66) | soundness | none | names no reproducer |
| `bug_union_volatile_init` | [#62](https://github.com/Harvester57/Frama-C-verification/issues/62) | soundness | none | names no reproducer |

</details>

<details>
<summary><code>Partitioning_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_find_next_branches_cycle_diverge` | [#70](https://github.com/Harvester57/Frama-C-verification/issues/70) | non_termination | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_hierarchical_convergence_stale_index` | [#68](https://github.com/Harvester57/Frama-C-verification/issues/68) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_skip_annot_loop_head_never_widens` | [#69](https://github.com/Harvester57/Frama-C-verification/issues/69) | non_termination | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_widen_hint_non_c_lval_crash` | [#71](https://github.com/Harvester57/Frama-C-verification/issues/71) | crash | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>Traces_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `traces_backward_epsilon_path` | [#81](https://github.com/Harvester57/Frama-C-verification/issues/81) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `traces_base_is_included_drops_branch` | [#72](https://github.com/Harvester57/Frama-C-verification/issues/72) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `traces_copy_edges_empty_exit_not_found` | [#78](https://github.com/Harvester57/Frama-C-verification/issues/78) | none | none | names a reproducer that cannot be run as written |
| `traces_is_included_top_false` | [#73](https://github.com/Harvester57/Frama-C-verification/issues/73) | none | none | names a reproducer that cannot be run as written |
| `traces_join_not_same_origin_crash` | [#75](https://github.com/Harvester57/Frama-C-verification/issues/75) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `traces_post_analysis_bottom_top_crash` | [#80](https://github.com/Harvester57/Frama-C-verification/issues/80) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `traces_rec_call_scope_shadowing` | [#77](https://github.com/Harvester57/Frama-C-verification/issues/77) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `traces_top_loop_ops_crash` | [#79](https://github.com/Harvester57/Frama-C-verification/issues/79) | none | none | names a reproducer that cannot be run as written |
| `traces_unify_loop_rec_divergence` | [#76](https://github.com/Harvester57/Frama-C-verification/issues/76) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `traces_unroll_open_join_corrupts_trace` | [#74](https://github.com/Harvester57/Frama-C-verification/issues/74) | none | none | names a reproducer that cannot be run as written |

</details>

<details>
<summary><code>Mthread_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_cfg_context_state_after_hides_call_arg_race` | [#102](https://github.com/Harvester57/Frama-C-verification/issues/102) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_imprecise_thread_create_start_ignored` | [#103](https://github.com/Harvester57/Frama-C-verification/issues/103) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_interference_is_included_ignores_access` | [#98](https://github.com/Harvester57/Frama-C-verification/issues/98) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_local_stack_ptr_shared_ignored` | [#100](https://github.com/Harvester57/Frama-C-verification/issues/100) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_self_replicated_thread_no_interference` | [#97](https://github.com/Harvester57/Frama-C-verification/issues/97) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_unlock_error_keeps_locked` | [#96](https://github.com/Harvester57/Frama-C-verification/issues/96) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_unlock_missing_domain_interference_injection` | [#101](https://github.com/Harvester57/Frama-C-verification/issues/101) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_weak_update_strong_lock_suspend` | [#95](https://github.com/Harvester57/Frama-C-verification/issues/95) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_write_only_shared_var_dropped` | [#99](https://github.com/Harvester57/Frama-C-verification/issues/99) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>DomainProduct_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_cvalue_mode_scope` | [#105](https://github.com/Harvester57/Frama-C-verification/issues/105) | none | none | names no reproducer |
| `live_taint_mode_havoc` | [#104](https://github.com/Harvester57/Frama-C-verification/issues/104) | none | none | names no reproducer |

</details>

<details>
<summary><code>BuiltinsFloat_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_ieee754_elementary_threshold` | [#108](https://github.com/Harvester57/Frama-C-verification/issues/108) | none | none | names no reproducer |
| `live_ieee754_exactness_on_reals` | [#109](https://github.com/Harvester57/Frama-C-verification/issues/109) | none | none | names no reproducer |
| `live_pow_nan_special_values` | [#106](https://github.com/Harvester57/Frama-C-verification/issues/106) | none | none | names no reproducer |
| `live_split_level_overflow` | [#107](https://github.com/Harvester57/Frama-C-verification/issues/107) | none | none | names no reproducer |
| `live_watch_outside_fatal` | [#110](https://github.com/Harvester57/Frama-C-verification/issues/110) | none | none | names no reproducer |

</details>

<details>
<summary><code>EvalTransfer_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_asm_written_formal` | [#112](https://github.com/Harvester57/Frama-C-verification/issues/112) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_eq_bitfield_trunc` | [#111](https://github.com/Harvester57/Frama-C-verification/issues/111) | soundness | none | run by the ledger; the stage commits no expected output for it |
| `bug_f2u128_overflow` | [#113](https://github.com/Harvester57/Frama-C-verification/issues/113) | crash | none | run by the ledger; the stage commits no expected output for it |

</details>

<details>
<summary><code>InoutSign_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_hcexprs_signed_zero` | [#117](https://github.com/Harvester57/Frama-C-verification/issues/117) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_inout_call_args` | [#114](https://github.com/Harvester57/Frama-C-verification/issues/114) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_inout_entry_initializers` | [#116](https://github.com/Harvester57/Frama-C-verification/issues/116) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_inout_recursive_copies` | [#115](https://github.com/Harvester57/Frama-C-verification/issues/115) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>ApronGlue_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `DEF-APRON-01` | [#118](https://github.com/Harvester57/Frama-C-verification/issues/118) | soundness | none | names no reproducer |
| `DEF-APRON-02` | [#119](https://github.com/Harvester57/Frama-C-verification/issues/119) | soundness | none | names no reproducer |
| `DEF-APRON-03` | [#120](https://github.com/Harvester57/Frama-C-verification/issues/120) | soundness | none | names no reproducer |
| `DEF-APRON-04` | [#121](https://github.com/Harvester57/Frama-C-verification/issues/121) | crash | none | names no reproducer |
| `DEF-APRON-05` | [#122](https://github.com/Harvester57/Frama-C-verification/issues/122) | crash_contract | none | names no reproducer |

</details>

<details>
<summary><code>LogicEvalExt_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_extremum_real_empty_range_crash` | [#128](https://github.com/Harvester57/Frama-C-verification/issues/128) | crash | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_for_behavior_annot_raw_status` | [#126](https://github.com/Harvester57/Frama-C-verification/issues/126) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_freeable_ignores_free` | [#127](https://github.com/Harvester57/Frama-C-verification/issues/127) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_from_verify_under_assigns_zone` | [#123](https://github.com/Harvester57/Frama-C-verification/issues/123) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_offsm_under_interval_misaligned` | [#129](https://github.com/Harvester57/Frama-C-verification/issues/129) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_per_behavior_unknown_assumes_active` | [#125](https://github.com/Harvester57/Frama-C-verification/issues/125) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `live_use_spec_post_valid_without_hyps` | [#124](https://github.com/Harvester57/Frama-C-verification/issues/124) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>Numerors_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `live_backward_compare_on_reals` | [#132](https://github.com/Harvester57/Frama-C-verification/issues/132) | none | none | names no reproducer |
| `live_backward_compare_on_reals_ne` | [#132](https://github.com/Harvester57/Frama-C-verification/issues/132) | none | none | names no reproducer |
| `live_cast_singleton_real_rounding` | [#138](https://github.com/Harvester57/Frama-C-verification/issues/138) | none | none | names no reproducer |
| `live_double_interval_real_bounds` | [#136](https://github.com/Harvester57/Frama-C-verification/issues/136) | none | none | names no reproducer |
| `live_elementary_log2_zero` | [#130](https://github.com/Harvester57/Frama-C-verification/issues/130) | none | none | names no reproducer |
| `live_int_to_float_cast_exact` | [#133](https://github.com/Harvester57/Frama-C-verification/issues/133) | none | none | names no reproducer |
| `live_pow2_scaling_underflow` | [#131](https://github.com/Harvester57/Frama-C-verification/issues/131) | none | none | names no reproducer |
| `live_represents_double_rounding` | [#137](https://github.com/Harvester57/Frama-C-verification/issues/137) | none | none | names no reproducer |
| `live_sqrt_absolute_scale` | [#135](https://github.com/Harvester57/Frama-C-verification/issues/135) | none | none | names no reproducer |
| `live_sqrt_infinite_bound_hang` | [#134](https://github.com/Harvester57/Frama-C-verification/issues/134) | none | none | names no reproducer |
| `live_sqrt_relative_top_hang` | [#134](https://github.com/Harvester57/Frama-C-verification/issues/134) | none | none | names no reproducer |
| `live_sterbenz_zero_endpoint` | [#139](https://github.com/Harvester57/Frama-C-verification/issues/139) | none | none | names no reproducer |

</details>

<details>
<summary><code>EvaInfra_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `build_field_typedef_crash` | [#142](https://github.com/Harvester57/Frama-C-verification/issues/142) | none | none | names no reproducer |
| `builtins_misc_assert_struct` | [#153](https://github.com/Harvester57/Frama-C-verification/issues/153) | none | none | names no reproducer |
| `builtins_result_drops_clobbered` | [#151](https://github.com/Harvester57/Frama-C-verification/issues/151) | none | none | names no reproducer |
| `builtins_typedef_fn_and_extra_args` | [#152](https://github.com/Harvester57/Frama-C-verification/issues/152) | none | none | names no reproducer |
| `const_fold_land_and_double_round` | [#141](https://github.com/Harvester57/Frama-C-verification/issues/141) | none | none | names no reproducer |
| `cvalue_queries_backward_aggregate_padding` | [#147](https://github.com/Harvester57/Frama-C-verification/issues/147) | none | none | names no reproducer |
| `eva_annotations_cases_collision` | [#146](https://github.com/Harvester57/Frama-C-verification/issues/146) | none | none | names no reproducer |
| `eva_results_roundtrip_dead_to_valid` | [#148](https://github.com/Harvester57/Frama-C-verification/issues/148) | none | none | names no reproducer |
| `eval_typ_bitfield_and_funptr_crash` | [#144](https://github.com/Harvester57/Frama-C-verification/issues/144) | none | none | names no reproducer |
| `eval_typ_need_cast_pointer_alarms` | [#143](https://github.com/Harvester57/Frama-C-verification/issues/143) | none | none | names no reproducer |
| `normalize_condition_nan` | [#140](https://github.com/Harvester57/Frama-C-verification/issues/140) | none | none | names no reproducer |
| `red_statuses_kglobal_and_at_label` | [#150](https://github.com/Harvester57/Frama-C-verification/issues/150) | none | none | names no reproducer |
| `results_queries_bottom_empty_top_callee` | [#149](https://github.com/Harvester57/Frama-C-verification/issues/149) | none | none | names no reproducer |
| `widen_dynamic_top_crash` | [#145](https://github.com/Harvester57/Frama-C-verification/issues/145) | none | none | names no reproducer |

</details>

<details>
<summary><code>WpQed_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `arith_pow_neg_zero` | [#157](https://github.com/Harvester57/Frama-C-verification/issues/157) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_cfloat_neg_zero_fold` | [#162](https://github.com/Harvester57/Frama-C-verification/issues/162) | soundness | none | names no reproducer |
| `bug_cfloat_round_of_real_uncond` | [#163](https://github.com/Harvester57/Frama-C-verification/issues/163) | soundness | none | names no reproducer |
| `bug_cint_bittest_neg_k` | [#159](https://github.com/Harvester57/Frama-C-verification/issues/159) | soundness | none | names no reproducer |
| `bug_cint_lsl_cmp_nonzero` | [#158](https://github.com/Harvester57/Frama-C-verification/issues/158) | soundness | none | names no reproducer |
| `bug_cint_lsl_cst_unconstrained_shift` | [#160](https://github.com/Harvester57/Frama-C-verification/issues/160) | soundness | none | names no reproducer |
| `bug_cint_shift_overflow_crash` | [#161](https://github.com/Harvester57/Frama-C-verification/issues/161) | crash | none | names no reproducer |
| `bug_memaddr_int_of_addr_trunc` | [#179](https://github.com/Harvester57/Frama-C-verification/issues/179) | soundness | none | names no reproducer |
| `bug_qed_acst_aset_eq` | [#154](https://github.com/Harvester57/Frama-C-verification/issues/154) | soundness | none | names no reproducer |
| `bug_qed_acst_subst_alpha` | [#156](https://github.com/Harvester57/Frama-C-verification/issues/156) | soundness | none | names no reproducer |
| `bug_qed_consequence_or_imply` | [#155](https://github.com/Harvester57/Frama-C-verification/issues/155) | soundness | none | names no reproducer |
| `bw_lsl_cmp_nonzero` | [#158](https://github.com/Harvester57/Frama-C-verification/issues/158) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bw_lsl_cst_neg_shift` | [#160](https://github.com/Harvester57/Frama-C-verification/issues/160) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bw_shift_overflow_crash` | [#161](https://github.com/Harvester57/Frama-C-verification/issues/161) | crash | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_bool_if_why3_error` | [#167](https://github.com/Harvester57/Frama-C-verification/issues/167) | why3_type_error | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_cfloat_mlw_nan_false` | [#164](https://github.com/Harvester57/Frama-C-verification/issues/164) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_cfloat_mlw_neg0_false` | [#164](https://github.com/Harvester57/Frama-C-verification/issues/164) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_cfloat_mlw_overflow_false` | [#164](https://github.com/Harvester57/Frama-C-verification/issues/164) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_cfloat_mlw_sign_nan_false` | [#165](https://github.com/Harvester57/Frama-C-verification/issues/165) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_neg_zero_div` | [#162](https://github.com/Harvester57/Frama-C-verification/issues/162) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_neg_zero_mul` | [#162](https://github.com/Harvester57/Frama-C-verification/issues/162) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `flt_round_rtz_overflow` | [#166](https://github.com/Harvester57/Frama-C-verification/issues/166) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_2d_array_reversal` | [#168](https://github.com/Harvester57/Frama-C-verification/issues/168) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_addr_range_drop_offset` | [#171](https://github.com/Harvester57/Frama-C-verification/issues/171) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_array_oob_framed_false` | [#169](https://github.com/Harvester57/Frama-C-verification/issues/169) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_chunk_rank_u128_f32` | [#170](https://github.com/Harvester57/Frama-C-verification/issues/170) | why3_type_error | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_layout_fits_ptr_ptr` | [#177](https://github.com/Harvester57/Frama-C-verification/issues/177) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_layout_fits_tail_pad` | [#177](https://github.com/Harvester57/Frama-C-verification/issues/177) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_ref_always_init_false` | [#174](https://github.com/Harvester57/Frama-C-verification/issues/174) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_typed_cast_type_pun` | [#178](https://github.com/Harvester57/Frama-C-verification/issues/178) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_typed_obj_drops_len` | [#175](https://github.com/Harvester57/Frama-C-verification/issues/175) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_var_2d_range_check` | [#172](https://github.com/Harvester57/Frama-C-verification/issues/172) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_var_const_local_valid` | [#176](https://github.com/Harvester57/Frama-C-verification/issues/176) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `mem_var_loc_compare_lt` | [#173](https://github.com/Harvester57/Frama-C-verification/issues/173) | soundness | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>Eacsl_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_exists_conjunct_dropped` | [#191](https://github.com/Harvester57/Frama-C-verification/issues/191) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_float_literal_trunc` | [#182](https://github.com/Harvester57/Frama-C-verification/issues/182) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_initialized_empty_range` | [#183](https://github.com/Harvester57/Frama-C-verification/issues/183) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_quantif_guard_stale_bound` | [#186](https://github.com/Harvester57/Frama-C-verification/issues/186) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_range_size_stale_n2` | [#185](https://github.com/Harvester57/Frama-C-verification/issues/185) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_real_cast_arith_crash` | [#187](https://github.com/Harvester57/Frama-C-verification/issues/187) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_rem_int_min_overflow` | [#189](https://github.com/Harvester57/Frama-C-verification/issues/189) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_runtime_shadow_misaligned` | [#190](https://github.com/Harvester57/Frama-C-verification/issues/190) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_tif_register_unguarded` | [#184](https://github.com/Harvester57/Frama-C-verification/issues/184) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_ull_bitfield_gmp_crash` | [#188](https://github.com/Harvester57/Frama-C-verification/issues/188) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>Cil_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_const_subst_volatile` | [#204](https://github.com/Harvester57/Frama-C-verification/issues/204) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_const_subst_zero_fallback` | [#203](https://github.com/Harvester57/Frama-C-verification/issues/203) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_constexpr_lnot_logic_rejected` | [#208](https://github.com/Harvester57/Frama-C-verification/issues/208) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_constfold_absorb_ub` | [#200](https://github.com/Harvester57/Frama-C-verification/issues/200) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_constfold_int_to_float_double_round` | [#201](https://github.com/Harvester57/Frama-C-verification/issues/201) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_constfold_logical_unnormalized` | [#210](https://github.com/Harvester57/Frama-C-verification/issues/210) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_constfold_overflow_wrap` | [#199](https://github.com/Harvester57/Frama-C-verification/issues/199) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_desig_brace_reinit_stale` | [#205](https://github.com/Harvester57/Frama-C-verification/issues/205) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_hexfloat_single_double_round` | [#202](https://github.com/Harvester57/Frama-C-verification/issues/202) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_packed_zero_width_bitfield_layout` | [#209](https://github.com/Harvester57/Frama-C-verification/issues/209) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_sizeof_vla_call_rejected` | [#207](https://github.com/Harvester57/Frama-C-verification/issues/207) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_union_multi_designator_rejected` | [#206](https://github.com/Harvester57/Frama-C-verification/issues/206) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `package-211-wchar` | [#211](https://github.com/Harvester57/Frama-C-verification/issues/211) | none | none | can be run as written; not run |

</details>

<details>
<summary><code>Rte_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_f2i_enum_dst` | [#193](https://github.com/Harvester57/Frama-C-verification/issues/193) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_f2i_real_arith_pred` | [#194](https://github.com/Harvester57/Frama-C-verification/issues/194) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_f2i_typedef_dst` | [#192](https://github.com/Harvester57/Frama-C-verification/issues/192) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_shift_trivial_false_invalid` | [#196](https://github.com/Harvester57/Frama-C-verification/issues/196) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_shift_trivial_zoverflow_crash` | [#197](https://github.com/Harvester57/Frama-C-verification/issues/197) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_zero_length_var_unguarded` | [#195](https://github.com/Harvester57/Frama-C-verification/issues/195) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>EvaGlue_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_59_free_dangling` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | none | none | run by the ledger; the stage commits no expected output for it |
| `bug_eq_free` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | none | none | run by the ledger; the stage commits no expected output for it |
| `bug_eq_inconsistent_bottom` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | none | none | run by the ledger; the stage commits no expected output for it |
| `bug_eq_scope` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | none | none | run by the ledger; the stage commits no expected output for it |
| `bug_help_unknown_option` | [#218](https://github.com/Harvester57/Frama-C-verification/issues/218) | none | none | names a reproducer that cannot be run as written |
| `bug_precision3` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | none | none | run by the ledger; the stage commits no expected output for it |
| `bug_precision_then_override` | [#216](https://github.com/Harvester57/Frama-C-verification/issues/216) | none | none | run by the ledger; the stage commits no expected output for it |
| `bug_shift_lhs_message_direction` | [#217](https://github.com/Harvester57/Frama-C-verification/issues/217) | none | none | run by the ledger; the stage commits no expected output for it |

</details>

<details>
<summary><code>KernelSpec_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_callsite_fptr_proxy` | [#214](https://github.com/Harvester57/Frama-C-verification/issues/214) | bug | none | run by the ledger; the stage commits no expected output for it |
| `bug_classify_invalid_under_hyp` | [#213](https://github.com/Harvester57/Frama-C-verification/issues/213) | bug | none | run by the ledger; the stage commits no expected output for it |
| `bug_cycle_memo_order` | [#212](https://github.com/Harvester57/Frama-C-verification/issues/212) | bug | none | run by the ledger; the stage commits no expected output for it |
| `bug_false_reachable_dead` | [#215](https://github.com/Harvester57/Frama-C-verification/issues/215) | bug | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `bug_ghost_builtin_write` | [#222](https://github.com/Harvester57/Frama-C-verification/issues/222) | bug | none | run by the ledger; the stage commits no expected output for it |
| `bug_ghost_nonterm_call` | [#223](https://github.com/Harvester57/Frama-C-verification/issues/223) | bug | none | run by the ledger; the stage commits no expected output for it |
| `bug_reduc_congruence_negative` | [#226](https://github.com/Harvester57/Frama-C-verification/issues/226) | bug | none | run by the ledger; the stage commits no expected output for it |
| `bug_reduc_float_bound_inward` | [#225](https://github.com/Harvester57/Frama-C-verification/issues/225) | bug | none | run by the ledger; the stage commits no expected output for it |
| `bug_reduc_nan_false` | [#224](https://github.com/Harvester57/Frama-C-verification/issues/224) | bug | none | names a reproducer that cannot be run as written |
| `design_asm_memory_clobber` | none | design | none | run by the ledger; the stage commits no expected output for it |
| `design_infer_assigns_ptr_to_ptr` | none | design | none | run by the ledger; the stage commits no expected output for it |

</details>

<details>
<summary><code>WpVc_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_filter_branch_condition` | [#227](https://github.com/Harvester57/Frama-C-verification/issues/227) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_guarded_assigns_havoc` | [#219](https://github.com/Harvester57/Frama-C-verification/issues/219) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_indirect_call_dead_exit` | [#220](https://github.com/Harvester57/Frama-C-verification/issues/220) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_rec_logic_label_permutation` | [#228](https://github.com/Harvester57/Frama-C-verification/issues/228) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_switch_case_int64_crash` | [#221](https://github.com/Harvester57/Frama-C-verification/issues/221) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_cnf_xor` | [#233](https://github.com/Harvester57/Frama-C-verification/issues/233) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_compute_if_split` | [#231](https://github.com/Harvester57/Frama-C-verification/issues/231) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_congruence_div` | [#230](https://github.com/Harvester57/Frama-C-verification/issues/230) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_lemma_circular` | [#235](https://github.com/Harvester57/Frama-C-verification/issues/235) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_overflow_lower` | [#229](https://github.com/Harvester57/Frama-C-verification/issues/229) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_separated_empty` | [#234](https://github.com/Harvester57/Frama-C-verification/issues/234) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_split_xor` | [#232](https://github.com/Harvester57/Frama-C-verification/issues/232) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |

</details>

<details>
<summary><code>WpRegionWhy3_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_alias_crashes` | [#292](https://github.com/Harvester57/Frama-C-verification/issues/292) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_alias_first_member_cast` | [#297](https://github.com/Harvester57/Frama-C-verification/issues/297) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_alias_global_summary` | [#295](https://github.com/Harvester57/Frama-C-verification/issues/295) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_alias_loop_fixpoint` | [#296](https://github.com/Harvester57/Frama-C-verification/issues/296) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_alias_struct_copy` | [#293](https://github.com/Harvester57/Frama-C-verification/issues/293) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_alias_union_fields` | [#294](https://github.com/Harvester57/Frama-C-verification/issues/294) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_membytes_memcpy_length` | [#282](https://github.com/Harvester57/Frama-C-verification/issues/282) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_memval_may_must` | [#289](https://github.com/Harvester57/Frama-C-verification/issues/289) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_region_bytecopy_pointer` | [#287](https://github.com/Harvester57/Frama-C-verification/issues/287) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_region_crashes` | [#290](https://github.com/Harvester57/Frama-C-verification/issues/290) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_region_field_included` | [#283](https://github.com/Harvester57/Frama-C-verification/issues/283) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_region_formals_separated` | [#284](https://github.com/Harvester57/Frama-C-verification/issues/284) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_region_global_init` | [#285](https://github.com/Harvester57/Frama-C-verification/issues/285) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_region_uintptr_roundtrip` | [#286](https://github.com/Harvester57/Frama-C-verification/issues/286) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_wp_from_nothing` | [#288](https://github.com/Harvester57/Frama-C-verification/issues/288) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_zeroalias_array_crash` | [#291](https://github.com/Harvester57/Frama-C-verification/issues/291) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |

</details>

<details>
<summary><code>AcslTyping_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_constfold_div_mod_euclid` | [#238](https://github.com/Harvester57/Frama-C-verification/issues/238) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_inductive_positivity_ite_xor` | [#241](https://github.com/Harvester57/Frama-C-verification/issues/241) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_numeric_coerce_bool_cast` | [#240](https://github.com/Harvester57/Frama-C-verification/issues/240) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_numeric_coerce_inexact_literal` | [#236](https://github.com/Harvester57/Frama-C-verification/issues/236) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_ptr_minus_incompatible` | [#242](https://github.com/Harvester57/Frama-C-verification/issues/242) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_pxor_true` | [#237](https://github.com/Harvester57/Frama-C-verification/issues/237) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_same_behavior_allocation` | [#239](https://github.com/Harvester57/Frama-C-verification/issues/239) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |

</details>

<details>
<summary><code>CilTransform_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_bool_call_collapse` | [#244](https://github.com/Harvester57/Frama-C-verification/issues/244) | soundness | none | names a reproducer that cannot be run as written |
| `bug_cond_assign_tresult` | [#243](https://github.com/Harvester57/Frama-C-verification/issues/243) | soundness | none | names a reproducer that cannot be run as written |
| `bug_inline_pre_label` | [#247](https://github.com/Harvester57/Frama-C-verification/issues/247) | soundness | none | names a reproducer that cannot be run as written |
| `bug_inline_requires_dropped` | [#253](https://github.com/Harvester57/Frama-C-verification/issues/253) | soundness | none | names a reproducer that cannot be run as written |
| `bug_simplify_cfg_default` | [#245](https://github.com/Harvester57/Frama-C-verification/issues/245) | soundness | none | names a reproducer that cannot be run as written |
| `bug_special_float_merge_assigns` | [#249](https://github.com/Harvester57/Frama-C-verification/issues/249) | soundness | none | names a reproducer that cannot be run as written |
| `bug_special_float_negated_requires` | [#248](https://github.com/Harvester57/Frama-C-verification/issues/248) | soundness | none | names a reproducer that cannot be run as written |
| `bug_ulevel_copy_name_capture` | [#251](https://github.com/Harvester57/Frama-C-verification/issues/251) | printed code | none | names a reproducer that cannot be run as written |
| `bug_ulevel_goto_loop_label` | [#252](https://github.com/Harvester57/Frama-C-verification/issues/252) | printed code | none | names a reproducer that cannot be run as written |
| `bug_ulevel_invariant_residual_only` | [#250](https://github.com/Harvester57/Frama-C-verification/issues/250) | soundness | none | names a reproducer that cannot be run as written |
| `bug_ulevel_residual_loopentry` | [#246](https://github.com/Harvester57/Frama-C-verification/issues/246) | soundness | none | names a reproducer that cannot be run as written |

</details>

<details>
<summary><code>WpBackend_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_cfg_asm_goto_edges` | [#308](https://github.com/Harvester57/Frama-C-verification/issues/308) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_cfg_goto_cycle_terminates` | [#309](https://github.com/Harvester57/Frama-C-verification/issues/309) | none | none | names a reproducer that cannot be run as written |
| `bug_cfg_init_constructor` | [#310](https://github.com/Harvester57/Frama-C-verification/issues/310) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_cfloat_hex_literal` | [#305](https://github.com/Harvester57/Frama-C-verification/issues/305) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_logic_overload_collision` | [#301](https://github.com/Harvester57/Frama-C-verification/issues/301) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_multi_behavior_shared_proof` | [#306](https://github.com/Harvester57/Frama-C-verification/issues/306) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_session_script_json_crash` | [#307](https://github.com/Harvester57/Frama-C-verification/issues/307) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_nested_step_global` | [#299](https://github.com/Harvester57/Frama-C-verification/issues/299) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_split_forall_if` | [#300](https://github.com/Harvester57/Frama-C-verification/issues/300) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_why3_builtin_theory_clash` | [#302](https://github.com/Harvester57/Frama-C-verification/issues/302) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_why3_trigger_set_typo` | [#303](https://github.com/Harvester57/Frama-C-verification/issues/303) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_why3_trigger_unbound_var` | [#304](https://github.com/Harvester57/Frama-C-verification/issues/304) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |

</details>

<details>
<summary><code>FromPdgSlicing_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `FPS-01` | [#311](https://github.com/Harvester57/Frama-C-verification/issues/311) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-02` | [#312](https://github.com/Harvester57/Frama-C-verification/issues/312) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-03` | [#313](https://github.com/Harvester57/Frama-C-verification/issues/313) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-04` | [#314](https://github.com/Harvester57/Frama-C-verification/issues/314) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-05` | [#315](https://github.com/Harvester57/Frama-C-verification/issues/315) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-06` | [#316](https://github.com/Harvester57/Frama-C-verification/issues/316) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-07` | [#317](https://github.com/Harvester57/Frama-C-verification/issues/317) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-08` | [#318](https://github.com/Harvester57/Frama-C-verification/issues/318) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-09` | [#319](https://github.com/Harvester57/Frama-C-verification/issues/319) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-10` | [#320](https://github.com/Harvester57/Frama-C-verification/issues/320) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `FPS-11` | [#321](https://github.com/Harvester57/Frama-C-verification/issues/321) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |
| `FPS-12` | [#322](https://github.com/Harvester57/Frama-C-verification/issues/322) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-13` | [#323](https://github.com/Harvester57/Frama-C-verification/issues/323) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-14` | [#324](https://github.com/Harvester57/Frama-C-verification/issues/324) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-15` | [#325](https://github.com/Harvester57/Frama-C-verification/issues/325) | none | none | run by the ledger; its checks are only on what the output must not contain |
| `FPS-16` | [#326](https://github.com/Harvester57/Frama-C-verification/issues/326) | none | none | run by the ledger; its checks are only on what the output must not contain |
| `FPS-17` | [#327](https://github.com/Harvester57/Frama-C-verification/issues/327) | none | none | run by the ledger; its checks are only on what the output must not contain |
| `FPS-18` | [#328](https://github.com/Harvester57/Frama-C-verification/issues/328) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-19` | [#329](https://github.com/Harvester57/Frama-C-verification/issues/329) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `FPS-20` | [#330](https://github.com/Harvester57/Frama-C-verification/issues/330) | none | none | its file was given to `frama-c` by the stage script; no committed expected output |

</details>

<details>
<summary><code>EacslExt_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_at_gmp_memo_stale` | [#257](https://github.com/Harvester57/Frama-C-verification/issues/257) | none | none | names no reproducer |
| `bug_at_multivar_transpose` | [#256](https://github.com/Harvester57/Frama-C-verification/issues/256) | none | none | names no reproducer |
| `bug_at_pred_struct_eq` | [#255](https://github.com/Harvester57/Frama-C-verification/issues/255) | none | none | names no reproducer |
| `bug_bittree_init_no_bounds` | [#275](https://github.com/Harvester57/Frama-C-verification/issues/275) | none | none | names no reproducer |
| `bug_bittree_safeloc_missing` | [#276](https://github.com/Harvester57/Frama-C-verification/issues/276) | none | none | names no reproducer |
| `bug_call_full_init_before` | [#259](https://github.com/Harvester57/Frama-C-verification/issues/259) | none | none | names no reproducer |
| `bug_continue_switch_leak` | [#258](https://github.com/Harvester57/Frama-C-verification/issues/258) | none | none | names no reproducer |
| `bug_contract_partial_count` | [#254](https://github.com/Harvester57/Frama-C-verification/issues/254) | none | none | names no reproducer |
| `bug_freeable_safeloc` | [#273](https://github.com/Harvester57/Frama-C-verification/issues/273) | none | none | names no reproducer |
| `bug_global_const_mark_ro` | [#268](https://github.com/Harvester57/Frama-C-verification/issues/268) | none | none | names no reproducer |
| `bug_inductive_div_invert` | [#261](https://github.com/Harvester57/Frama-C-verification/issues/261) | none | none | names no reproducer |
| `bug_inductive_hyp_order` | [#262](https://github.com/Harvester57/Frama-C-verification/issues/262) | none | none | names no reproducer |
| `bug_interlang_strip_coerce` | [#265](https://github.com/Harvester57/Frama-C-verification/issues/265) | none | none | names no reproducer |
| `bug_libc_memcpy_init` | [#278](https://github.com/Harvester57/Frama-C-verification/issues/278) | none | none | names no reproducer |
| `bug_libc_strncat_non_nul` | [#279](https://github.com/Harvester57/Frama-C-verification/issues/279) | none | none | names no reproducer |
| `bug_logic_array_gmp_only` | [#264](https://github.com/Harvester57/Frama-C-verification/issues/264) | none | none | names no reproducer |
| `bug_logic_fn_memo_ival` | [#260](https://github.com/Harvester57/Frama-C-verification/issues/260) | none | none | names no reproducer |
| `bug_logic_norm_skip_fun` | [#263](https://github.com/Harvester57/Frama-C-verification/issues/263) | none | none | names no reproducer |
| `bug_mtracking_main_contract` | [#267](https://github.com/Harvester57/Frama-C-verification/issues/267) | none | none | names no reproducer |
| `bug_mtracking_rec_memo` | [#266](https://github.com/Harvester57/Frama-C-verification/issues/266) | none | none | names no reproducer |
| `bug_object_pointer_spec` | [#277](https://github.com/Harvester57/Frama-C-verification/issues/277) | none | none | names no reproducer |
| `bug_patricia_lookup_uninit` | [#274](https://github.com/Harvester57/Frama-C-verification/issues/274) | none | none | names no reproducer |
| `bug_rte_array_cmp_skip` | [#269](https://github.com/Harvester57/Frama-C-verification/issues/269) | none | none | names no reproducer |
| `bug_stdio_zero_flag_argno` | [#280](https://github.com/Harvester57/Frama-C-verification/issues/280) | none | none | names no reproducer |
| `bug_string_memcmp_overlap` | [#281](https://github.com/Harvester57/Frama-C-verification/issues/281) | none | none | names no reproducer |
| `bug_temporal_fp_launder` | [#272](https://github.com/Harvester57/Frama-C-verification/issues/272) | none | none | names no reproducer |
| `bug_temporal_lifo_vla` | [#271](https://github.com/Harvester57/Frama-C-verification/issues/271) | none | none | names no reproducer |
| `bug_temporal_one_past_end` | [#270](https://github.com/Harvester57/Frama-C-verification/issues/270) | none | none | names no reproducer |

</details>

<details>
<summary><code>Parser_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_clexer_comment_eat` | [#331](https://github.com/Harvester57/Frama-C-verification/issues/331) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_clexer_wide_hex_escape` | [#332](https://github.com/Harvester57/Frama-C-verification/issues/332) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_cparser_param_typedef` | [#333](https://github.com/Harvester57/Frama-C-verification/issues/333) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_cparser_spec_drop_misattach` | [#334](https://github.com/Harvester57/Frama-C-verification/issues/334) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_lexerhack_context_desync` | [#335](https://github.com/Harvester57/Frama-C-verification/issues/335) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_logic_lexer_check_merge_stack` | [#339](https://github.com/Harvester57/Frama-C-verification/issues/339) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_logic_lexer_hex_oct_ucn` | [#338](https://github.com/Harvester57/Frama-C-verification/issues/338) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_logic_parser_loop_ext_drop` | [#340](https://github.com/Harvester57/Frama-C-verification/issues/340) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_logic_parser_unary_plus` | [#341](https://github.com/Harvester57/Frama-C-verification/issues/341) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_logic_preprocess_oneline_inject` | [#336](https://github.com/Harvester57/Frama-C-verification/issues/336) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_logic_preprocess_sentinels_linedrop` | [#337](https://github.com/Harvester57/Frama-C-verification/issues/337) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |

</details>

<details>
<summary><code>SpecializedPlugins_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `SP-01` | [#342](https://github.com/Harvester57/Frama-C-verification/issues/342) | Soundness | none | names no reproducer |
| `SP-02` | [#343](https://github.com/Harvester57/Frama-C-verification/issues/343) | Soundness | none | names no reproducer |
| `SP-03` | [#344](https://github.com/Harvester57/Frama-C-verification/issues/344) | Soundness | none | names no reproducer |
| `SP-04` | [#345](https://github.com/Harvester57/Frama-C-verification/issues/345) | Soundness | none | names no reproducer |
| `SP-05` | [#346](https://github.com/Harvester57/Frama-C-verification/issues/346) | Soundness | none | names no reproducer |
| `SP-06` | [#347](https://github.com/Harvester57/Frama-C-verification/issues/347) | Soundness | none | names no reproducer |
| `SP-07` | [#348](https://github.com/Harvester57/Frama-C-verification/issues/348) | Soundness | none | names no reproducer |
| `SP-08` | [#349](https://github.com/Harvester57/Frama-C-verification/issues/349) | Soundness | none | names no reproducer |
| `SP-09` | [#350](https://github.com/Harvester57/Frama-C-verification/issues/350) | Soundness / Crash | none | names no reproducer |
| `SP-10` | [#351](https://github.com/Harvester57/Frama-C-verification/issues/351) | Soundness | none | names no reproducer |
| `SP-11` | [#352](https://github.com/Harvester57/Frama-C-verification/issues/352) | Soundness | none | names no reproducer |
| `SP-12` | [#353](https://github.com/Harvester57/Frama-C-verification/issues/353) | Soundness | none | names no reproducer |
| `SP-13` | [#354](https://github.com/Harvester57/Frama-C-verification/issues/354) | Soundness | none | names no reproducer |
| `SP-14` | [#355](https://github.com/Harvester57/Frama-C-verification/issues/355) | Soundness / Crash | none | names no reproducer |
| `SP-15` | [#356](https://github.com/Harvester57/Frama-C-verification/issues/356) | Soundness | none | names no reproducer |
| `SP-16` | [#357](https://github.com/Harvester57/Frama-C-verification/issues/357) | Soundness | none | names no reproducer |
| `SP-17` | [#358](https://github.com/Harvester57/Frama-C-verification/issues/358) | Crash / Hang | none | names no reproducer |
| `SP-18` | [#359](https://github.com/Harvester57/Frama-C-verification/issues/359) | Soundness | none | names no reproducer |
| `SP-19` | [#360](https://github.com/Harvester57/Frama-C-verification/issues/360) | Soundness | none | names no reproducer |
| `SP-20` | [#361](https://github.com/Harvester57/Frama-C-verification/issues/361) | Soundness | none | names no reproducer |
| `SP-21` | [#362](https://github.com/Harvester57/Frama-C-verification/issues/362) | Soundness | none | names no reproducer |
| `SP-22` | [#363](https://github.com/Harvester57/Frama-C-verification/issues/363) | Soundness / Crash | none | names no reproducer |
| `SP-23` | [#364](https://github.com/Harvester57/Frama-C-verification/issues/364) | Soundness / Spec | none | names no reproducer |
| `SP-24` | [#365](https://github.com/Harvester57/Frama-C-verification/issues/365) | Soundness | none | names no reproducer |
| `SP-25` | [#366](https://github.com/Harvester57/Frama-C-verification/issues/366) | Soundness | none | names no reproducer |
| `SP-26` | [#367](https://github.com/Harvester57/Frama-C-verification/issues/367) | Soundness | none | names no reproducer |
| `SP-27` | [#368](https://github.com/Harvester57/Frama-C-verification/issues/368) | Hang / Crash | none | names no reproducer |
| `SP-28` | [#369](https://github.com/Harvester57/Frama-C-verification/issues/369) | Soundness | none | names no reproducer |
| `SP-29` | [#370](https://github.com/Harvester57/Frama-C-verification/issues/370) | Soundness / Spec | none | names no reproducer |
| `SP-30` | [#371](https://github.com/Harvester57/Frama-C-verification/issues/371) | Soundness | none | names no reproducer |
| `SP-31` | [#372](https://github.com/Harvester57/Frama-C-verification/issues/372) | Soundness / Crash | none | names no reproducer |
| `SP-32` | [#373](https://github.com/Harvester57/Frama-C-verification/issues/373) | Soundness | none | names no reproducer |
| `SP-33` | [#374](https://github.com/Harvester57/Frama-C-verification/issues/374) | Soundness / Crash | none | names no reproducer |
| `SP-34` | [#375](https://github.com/Harvester57/Frama-C-verification/issues/375) | Soundness | none | names no reproducer |
| `SP-35` | [#376](https://github.com/Harvester57/Frama-C-verification/issues/376) | Soundness | none | names no reproducer |
| `SP-36` | [#377](https://github.com/Harvester57/Frama-C-verification/issues/377) | Soundness / Crash | none | names no reproducer |

</details>

<details>
<summary><code>Hptmap_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `HPT-01` | [#416](https://github.com/Harvester57/Frama-C-verification/issues/416) | none | none | names no reproducer |
| `HPT-02` | [#417](https://github.com/Harvester57/Frama-C-verification/issues/417) | none | none | names no reproducer |
| `HPT-03` | [#418](https://github.com/Harvester57/Frama-C-verification/issues/418) | none | none | names no reproducer |
| `HPT-04` | [#419](https://github.com/Harvester57/Frama-C-verification/issues/419) | none | none | names no reproducer |

</details>

<details>
<summary><code>KernelStdlibAux_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `KSA_ANA_01` | [#390](https://github.com/Harvester57/Frama-C-verification/issues/390) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_ANA_02` | [#391](https://github.com/Harvester57/Frama-C-verification/issues/391) | none | none | run by the ledger; its checks are only on what the output must not contain |
| `KSA_ANA_03` | [#392](https://github.com/Harvester57/Frama-C-verification/issues/392) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_ANA_04` | [#393](https://github.com/Harvester57/Frama-C-verification/issues/393) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_ANA_05` | [#394](https://github.com/Harvester57/Frama-C-verification/issues/394) | none | none | names a reproducer that cannot be run as written |
| `KSA_ANA_06` | [#395](https://github.com/Harvester57/Frama-C-verification/issues/395) | none | none | run by the ledger; its checks are only on what the output must not contain |
| `KSA_ATOMIC_01` | [#384](https://github.com/Harvester57/Frama-C-verification/issues/384) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_FENV_01` | [#383](https://github.com/Harvester57/Frama-C-verification/issues/383) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_LIBC_CORE_01` | [#396](https://github.com/Harvester57/Frama-C-verification/issues/396) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_LIBC_CORE_02` | [#397](https://github.com/Harvester57/Frama-C-verification/issues/397) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_LIBC_CORE_03` | [#398](https://github.com/Harvester57/Frama-C-verification/issues/398) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_LIBC_CORE_04` | [#399](https://github.com/Harvester57/Frama-C-verification/issues/399) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_LIBC_CORE_05` | [#401](https://github.com/Harvester57/Frama-C-verification/issues/401) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_LIBC_CORE_06` | [#403](https://github.com/Harvester57/Frama-C-verification/issues/403) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_LIBC_CORE_07` | [#405](https://github.com/Harvester57/Frama-C-verification/issues/405) | none | none | names a reproducer that cannot be run as written |
| `KSA_LIBC_CORE_08` | [#407](https://github.com/Harvester57/Frama-C-verification/issues/407) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_MATH_01` | [#378](https://github.com/Harvester57/Frama-C-verification/issues/378) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_MATH_02` | [#379](https://github.com/Harvester57/Frama-C-verification/issues/379) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_MATH_03` | [#380](https://github.com/Harvester57/Frama-C-verification/issues/380) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_MATH_04` | [#381](https://github.com/Harvester57/Frama-C-verification/issues/381) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_MATH_05` | [#382](https://github.com/Harvester57/Frama-C-verification/issues/382) | none | none | names a reproducer that cannot be run as written |
| `KSA_POSIX_01` | [#385](https://github.com/Harvester57/Frama-C-verification/issues/385) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_POSIX_02` | [#386](https://github.com/Harvester57/Frama-C-verification/issues/386) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_POSIX_03` | [#387](https://github.com/Harvester57/Frama-C-verification/issues/387) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_POSIX_04` | [#388](https://github.com/Harvester57/Frama-C-verification/issues/388) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_POSIX_05` | [#389](https://github.com/Harvester57/Frama-C-verification/issues/389) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_PRINT_01` | [#400](https://github.com/Harvester57/Frama-C-verification/issues/400) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_PRINT_02` | [#402](https://github.com/Harvester57/Frama-C-verification/issues/402) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_PRINT_03` | [#404](https://github.com/Harvester57/Frama-C-verification/issues/404) | none | none | run by the ledger; its checks are only on what the output must not contain |
| `KSA_PRINT_04` | [#406](https://github.com/Harvester57/Frama-C-verification/issues/406) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_PRINT_05` | [#408](https://github.com/Harvester57/Frama-C-verification/issues/408) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_PRINT_06` | [#409](https://github.com/Harvester57/Frama-C-verification/issues/409) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_VAR_01` | [#410](https://github.com/Harvester57/Frama-C-verification/issues/410) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_VAR_02` | [#411](https://github.com/Harvester57/Frama-C-verification/issues/411) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_VAR_03` | [#412](https://github.com/Harvester57/Frama-C-verification/issues/412) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_VAR_04` | [#413](https://github.com/Harvester57/Frama-C-verification/issues/413) | none | none | run by the ledger; the stage commits no expected output for it |
| `KSA_VAR_05` | [#414](https://github.com/Harvester57/Frama-C-verification/issues/414) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `KSA_VAR_06` | [#415](https://github.com/Harvester57/Frama-C-verification/issues/415) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |

</details>

<details>
<summary><code>WpGap_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_caveat_nullable_missing_sep` | [#422](https://github.com/Harvester57/Frama-C-verification/issues/422) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_driver_boolean_kind` | [#429](https://github.com/Harvester57/Frama-C-verification/issues/429) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_refusage_param_byaddr` | [#427](https://github.com/Harvester57/Frama-C-verification/issues/427) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_tac_bitrange_land_any` | [#425](https://github.com/Harvester57/Frama-C-verification/issues/425) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_why3import_recursive_ddata` | [#428](https://github.com/Harvester57/Frama-C-verification/issues/428) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_wp_from_nothing_typed` | [#288](https://github.com/Harvester57/Frama-C-verification/issues/288) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_wp_pointer_comparable` | [#424](https://github.com/Harvester57/Frama-C-verification/issues/424) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_wp_subset_union` | [#423](https://github.com/Harvester57/Frama-C-verification/issues/423) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_wprte_special_float_status` | [#426](https://github.com/Harvester57/Frama-C-verification/issues/426) | none | none | run by the ledger; its checks are only on what the output must not contain |

</details>

<details>
<summary><code>EvaGap_core</code></summary>

| Row | Issue | Label given by the stage | Tier | State |
| :--- | :--- | :--- | :--- | :--- |
| `bug_base_alignof_abs_bits` | [#430](https://github.com/Harvester57/Frama-C-verification/issues/430) | none | none | names a reproducer that cannot be run as written |
| `bug_convert_abs_adjacent_oob` | [#432](https://github.com/Harvester57/Frama-C-verification/issues/432) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_domain_mode_missing_pretty_crash` | [#438](https://github.com/Harvester57/Frama-C-verification/issues/438) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_final_empty_struct_nested_and_union` | [#431](https://github.com/Harvester57/Frama-C-verification/issues/431) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_inout_domain_volatile_and_overwrite` | [#436](https://github.com/Harvester57/Frama-C-verification/issues/436) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_int_set_complement_under_unclamped` | [#433](https://github.com/Harvester57/Frama-C-verification/issues/433) | none | none | names a reproducer that cannot be run as written |
| `bug_mthread_trylock_and_join` | [#434](https://github.com/Harvester57/Frama-C-verification/issues/434) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_rational_of_string_hex_and_zero_exp` | [#439](https://github.com/Harvester57/Frama-C-verification/issues/439) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_recursion_check_spec_skips_unknown_requires` | [#435](https://github.com/Harvester57/Frama-C-verification/issues/435) | none | `cli` | reproducer and control run by the ledger; each met an output its stage commits |
| `bug_simple_memory_remove_top_crash` | [#437](https://github.com/Harvester57/Frama-C-verification/issues/437) | none | none | names a reproducer that cannot be run as written |

</details>
<!-- END GENERATED: catalog-evidence -->

<!-- BEGIN GENERATED: catalog-rows (python tools/ledger/render_docs.py) -->
| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Ival_core` | `Int_interval.complement_under` | Soundness (unclamped bounds) | `complement_under 0 255 {-2}` | Returns `[-1..255]` (`-1 < 0`, outside target range) | Returns `[0..255]` |
| `Ival_core` | `Int_interval.c_rem` | Soundness (checks only `max2 = 0`) | `c_rem [1..10] [-10..0]` | Returns `Bottom` (misses `1 % (-3) = 1`) | Returns `[0..9]` |
| `Ival_core` | `Ival.backward_mult_int_left` | Soundness (wrong sign when `right` straddles `0`) | `backward_mult_int_left right=[-10..10] result=[1..10]` | Returns `Some [0..10]` (drops `x = -1` since `(-1)*(-1)=1`) | Returns `Some [-10..10]` |
| `Ival_core` | `Int_interval.{reduce_sign,link,subdivide}` (`int_interval.ml:788-803, 213-223, 779-786`, `#442`) | Soundness (inverted sign guards / expansion / gap fabrication / `min > max` on singletons) | `reduce_sign [-10..-5] true`, `link [0..10] [20..30]`, `subdivide [5..5]` | Expands to `[-10..-1]`, fabricates `15` in `[0..30]`, yields `([5..5], [6..5])` | Returns exact `[-10..-5]`, `[0..10]`, `None` |
| `Fval_core` | `Float_interval.backward_cast` (`Double -> Single`) | Soundness (drops `+/-inf`) | `backward_cast Double->Single [-inf..+inf]` | Returns `[-DBL_MAX..+DBL_MAX]` (drops `-inf` and `+inf`) | Returns `[-inf..+inf]` |
| `Fval_core` | `Float_interval.backward_add` | Fatal crash (`NaN` bound) | `left={-inf}`, `right=[1..2]`, `result=[-DBL_MAX..1]` | Crashes with `AbortFatal: Invalid bounds: -nan .. inf` | Returns `Bottom` cleanly |
| `Fval_core` | `Float_interval.backward_sub` | Fatal crash (`NaN` bound via negated `backward_add`) | `left=[1..2]`, `right={+inf}`, `result=[-DBL_MAX..1]` | Crashes with `AbortFatal: Invalid bounds: -nan .. inf` | Returns `Bottom` cleanly |
| `Fval_core` | `Fc_float.of_integer` -> `cast_int_to_float Single` (`fc_float.ml:54-56`, `#440`) | Soundness (binary64 -> binary32 double rounding) | `z = 9007200865353727` (`2^53 + 3*2^29 - 1`) | Singleton `{9007201402224640.0f}` (`0x5a000002`, excludes exact `(float)z`) | Exact single-rounded `{9007200328482816.0f}` (`0x5a000001`) |
| `Offsetmap_core` | `V_Offsetmap.paste_slice` (`offsetmap.ml:2022-2023`, `2019`) | Fatal crash (`Error_Bottom`) + `Invalid`/`size=0` mismatch | `paste_slice ~validity:(Known(0,31)) ~offsets:Ival.bottom` | Crashes with unhandled `Abstract_interp.Error_Bottom` (and returns `` `Value dst `` on `Invalid`/`size=0`) | Returns `Bottom` cleanly |
| `Offsetmap_core` | `V_Offsetmap.update_under` (`offsetmap.ml:1795, 1878-1889`) | Soundness (over-approximates on `Tr_offset.Overlap`) | `update_under ~validity:(Known(0,71)) ~offsets:[0..64]0%4 ~size:8 {1} dst` | Overwrites `[0..71]` with topified `[--..--]` (`Top_int`) | Leaves `dst` unchanged (`{0}`) |
| `Offsetmap_core` | `V_Or_Uninitialized.widen` (`cvalue.ml:714-715`) | Soundness (drops `t1` `uninit`/`esc` flags) | `widen (C_uninit_noesc {0}) (C_init_noesc {1})` | Returns `C_init_noesc {1}` (`is_included t1 w = false`) | Returns `uninit_noesc([0..--]0%1)` |
| `Offsetmap_core` | `V_Offsetmap.add` / `update_itv_with_rem` (`offsetmap.ml:1666, 1683`) | Soundness (off-by-one + weak isotropic shortcut) | 16-bit map `[4..11]->{255}`, weak write 8-bit `{0}` over `[0..15]` | Returns `{0; 255}` at offset `4` (drops concrete `240 = 0xF0`) | Topifies to `init_noesc(Top)` |
| `Cvalue_core` | `Int_val.forward_comp` (`int_val.ml:549`) | Precision (`intersects i2 i2` instead of `intersects i1 i2`) | `Req`/`Rneq` on disjoint `[0..20],0%2` and `[1..21],1%2` | `Req=Unknown, Rneq=Unknown` | `Req=False, Rneq=True` |
| `Cvalue_core` | `Ival.narrow` (`ival.ml`) | Soundness (lattice violation on signed zero) | `Ival.narrow {0} {-0.0}` | Returns `{-0.}` (violates `is_included (narrow a b) a`) | Returns `Bottom` |
| `Cvalue_core` | `Cvalue_forward.assume_pointer` (`cvalue_forward.ml`) | Soundness (spurious `NULL` collapse) | `assume_pointer({1.0})` (`0x3f800000`) | Returns `Unknown({0})` | Returns `TFalse` |
| `Cvalue_core` | `Ival.cast_int_to_float_inverse` (`ival.ml:260`) | Fatal crash (`Assert_failure`) | Integer `Ival.Set {5}` | Crashes with `Assert_failure` at `ival.ml:260` | Returns `None` |
| `Cvalue_core` | `Cvalue.V.merge_distinct_bits` (`ival.ml:424`) | Fatal crash (`Assert_failure`, type-punned float) | Merge `Ival.Float ({1.0})` with an integer | Crashes with `Assert_failure` at `ival.ml:424` | Returns `CVTop({},org=0)` |
| `Cvalue_core` | `Cvalue.V.cast_int_to_int` (`ival.ml:512`) | Fatal crash (`Assert_failure`, type-punned float) | `cast_int_to_int ~size:8 ~signed:false` on `Ival.Float ({1.0})` | Crashes with `Assert_failure` at `ival.ml:512` | Returns `{b0:[0..255],0%1}` |
| `Cvalue_core` | `Cvalue_forward.forward_binop_int` (`ival.ml:424`) | Fatal crash (`Assert_failure`, type-punned float) | `PlusA`/`MinusA`/`Div` on `Ival.Float ({1.0})` | Crashes with `Assert_failure` at `ival.ml:424` | Returns `CVTop({},org=0)` |
| `Cvalue_core` | `Cvalue_backward.backward_binop` (`cvalue_backward.ml:351`) | Fatal crash (`Assert_failure`, type-punned float) | `Eq`/`Ne`/`Lt`/`Le` with `Ival.Float` `res_value` | Crashes with `Assert_failure` at `cvalue_backward.ml:351` | Returns unreduced operands `Some({b0:[0..10],0%1}, {b0:[0..10],0%1})` |
| `Cvalue_core` | `Ival.widen` (`ival.ml:140`) | Fatal crash (`Assert_failure`, `14` sweep cases) | `widen([--..--],0%1, F32([1..1]))` | Crashes with `Assert_failure` at `ival.ml:140` | Returns `None` cleanly |
| `Cvalue_core` | `Ival.intersects` (`ival.ml:340-352`, `#444`) | Soundness (`==` short-circuit on `Bottom`/`NaN` + `{-0.0}/{+0.0}`) | `intersects (Float NaN) (Float NaN')`, `intersects bottom bottom`, `intersects {-0.0} {+0.0}` | Returns `false` on distinct `NaN`, `true` on `Bottom`, `true` on `{-0.0}/{+0.0}` | Exact concretization intersection (`true`, `false`, `false`) |
| `Octagons_core` | `assign_variable` (`octagons.ml:1745-1755`, `bug_octagon_self_indirect_sub_delta`) | Soundness (`sub_delta` before indirect-dependency check) | `a[a[0]] = a[a[0]] + 1` with `a = [0, 2, 0, 0]` | `0` alarms, `diff in {1}`, `check(diff==1)` VALID (concrete `diff == 2`) | Returns `Top` (contains `diff == 2`) |
| `Octagons_core` | `Rewriting.make_octagons` (`octagons.ml:446-449`, `bug_octagon_minuspp_unscaled`) | Soundness (`MinusPP` not scaled by `sizeof`) | `int *` pointers with `p - q == 1` | `0` alarms, reachable branch `(i==5, j==4)` marked dead, `check(reached==0)` VALID | Keeps `(p = 20, q = 16)` reachable and sound |
| `Octagons_core` | `Rewriting.evaluate_through_octagons` (`octagons.ml:520-529`, `bug_octagon_eval_ne_missing`) | Precision (`Ne` omitted) | `x != y` with `y = x + 1` | `ne in {0; 1}`, `check(ne==1)` unknown | Returns `OTrue` |
| `Model_core` | `Lmap.add_binding` (`lmap.ml:131-166`, `bug_lmap_add_binding_exact_multibase`) | Soundness (`~exact:true` kept on imprecise locations) | Write `5` at `{g32+0, l32+0}`, then read `l32` (concretely `1`) | `read l32 = {5}` | `read l32 = [1..5],0%1` |
| `Model_core` | `Locations.overlaps ~partial:true` (`addresses.ml:292`, `bug_locations_overlaps_partial_prefix`) | Soundness (sizes ignored) | Bits `0..7` vs bits `0..15` of `g32` | `false` (`5` sweep failures + `489` C99 `alias_check` failures) | `true` |
| `Model_core` | `Lmap.merge` (`lmap.ml:703-705`, `bug_lmap_merge_into_top`) | Soundness (`merge ~into:Top t` returns `t`) | `merge ~into:top empty_map` | Returns `empty_map` (`is_top=false`) | Returns `Top` |
| `Model_core` | `Lmap.paste_offsetmap` (`lmap.ml:496-506`, `bug_lmap_paste_size0_garbled_dst`) | Soundness (0-bit paste kills the state) | Paste a 0-bit offsetmap through garbled `Top({g32, g64})` | `reachable after paste = false` | State unchanged |
| `Model_core` | `Lmap_bitwise.is_included` (`lmap_bitwise.ml:323-331`, `bug_lmap_bitwise_is_included_fast_path`) | Soundness (fast path skips right-only bases) | `default = true`: `is_included empty {g32 = false}` | `true` (`24` sweep failures) | `false` |
| `Model_core` | `Lmap_bitwise.add_binding_loc` (`lmap_bitwise.ml:269-277`, `bug_lmap_bitwise_add_binding_loc_exact_imprecise`) | Soundness (strong write through imprecise locations) | Write `false` at `g64` bit offsets `{0, 32}` (8 bits) from all-`true` | `g64 bit0=false bit32=false` | Both bits stay `true` |
| `Model_core` | `Base.offset_for_validity ~bitfield:false` (`base.ml:358` -> `int_val.ml:77`, `bug_base_offset_for_validity_bitfield_false`) | Fatal crash (`Assert_failure`) | `Locations.valid_part ~bitfield:false` on validity `Known(1,6)`, 1-bit read | Crashes with `Assert_failure` at `int_val.ml:77` | Returns `ABBot/1` |
| `Model_core` | `Memory_zone.of_bases` (`memory_zone.ml:72`, `bug_memory_zone_of_bases_extra_bit`) | Precision (inclusive end bound) | `of_bases {g32}` (32-bit base) | `{b2:[0..32]}` | `{b2:[0..31]}` |
| `Model_core` | `Lmap_bitwise.find` / `add_binding` (`lmap_bitwise.ml:289`, `:265`, `bug_lmap_bitwise_bottom_top_zone`) | Precision (Bottom becomes reachable) | `find bottom Memory_zone.top` | Returns `true` (and `add_binding` returns Top) | Returns Bottom |
| `Model_core` | `Lmap.paste_offsetmap` (`lmap.ml:468-494`, `bug_lmap_paste_all_invalid_unchanged`, `#443`) | Precision (`had_non_bottom` set too early) | Paste at `g32 + 800` bits only | State unchanged (while `add_binding` returns Bottom) | Returns Bottom |
| `Model_core` | `Lmap.add_binding` on an `Empty` base (`lmap.ml:131-166`, `bug_lmap_write_empty_base`) | Precision (write with no valid target) | Write 8 bits into a base of validity `Empty` | `reachable=true` | Returns Bottom |

The `int_val.ml:549` precision defect was first surfaced by differential comparison on `Ival_core` (`forward_comp` cases where both verified tracks are strictly tighter) and is refuted in `Cvalue_core`'s unified `Ival` layer.

`Model_core`'s differential catalog also records documented design assumptions (`Cvalue.Model` treating a missing variable base as Bottom in `join`/`is_included`, `Lmap.narrow` cutting allocated bases to Bottom, and the weaker `Bits.to_bytes_under` contract) and documented precondition assertions (`Lmap.widen`, `reduce_*_binding` on imprecise locations, `Lmap_bitwise` with an explicitly bound invalid base, `replace_base` across base sizes). These are not rows of this catalog; see [`../model-verified/README.md`](../model-verified/README.md).

`Engine_core`'s differential probe records further rows (listed separately from the first table because they are of a different kind): the first lies in the kernel's property-status store, which `Engine_core` does not model (its negative witness is an abstract model of the likely cause), and the second is a non-canonical result at the `Alarmset` API level on which no analysis of the probe was found to depend (its negative witness is refuted against the specification that the verified `as_combine` satisfies):

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Engine_core` | Kernel property statuses after a tuning-parameter round trip (`bug_stale_status_after_tuning_revert`: `Emitter_with_properties.hash` hashed mutable `version`/`used` fields via `Caml_hashtbl.hash`; confirmed and fixed via `Usable_emitter.hash` in `dropin-integration/glue_v10_patch/`) | Soundness (stale "valid, but unreachable" status) | `frama-c -eva -main m1 repro_stale_status.c -then -eva-slevel 40 -then -eva-slevel 0 -then -main m2 -then -report` | `Assertions 1 valid 0 unknown 0 invalid 1 total` although the last analysis logs "assertion got status unknown" and the assertion fails concretely | `api_analyze` is pure; fixed live in `property_status.ml` (`0 valid, 1 unknown`) |
| `Engine_core` | `Alarmset.combine` (`alarmset.ml:124-128`, `bug_alarmset_combine_noncanonical`) | Precision (non-canonical result, API level) | `combine (set a True all) none` | `Just {{ Division_by_zero(0) -> valid }}`, `is_empty = false`, `equal none = false` (`212` sweep results) | `Just {}`, `api_as_is_empty = true` |

Its catalog also records design assumptions, documented preconditions and rejected candidates; see [`../engine-verified/README.md`](../engine-verified/README.md). Per [`../AGENTS.md`](../AGENTS.md), these findings are listed for later upstream packaging and no upstream report is created in this repository.

`Gauges_core`'s differential probe records further rows on the gauges domain (listed separately from the first table). Each is reproduced by a C program in [`../gauges-verified/diff/diff_report.json`](../gauges-verified/diff/diff_report.json) and refuted by negative witnesses on a transcription of the upstream code. The second row has category `soundness_outside_iso_c`: its reproducer performs arithmetic on a pointer built from an absolute address, which is undefined behaviour in ISO C (the sanitizer build reports it), so it is a defect only with respect to Eva's own wrapping semantics for absolute addresses:

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Gauges_core` | `fits_in_type` on pointer values, with the `CastE` case and `extract_lval` (`gauges_domain.ml:1031-1051`, `992-993`, `1241-1253`; `bug_gauges_pointer_narrow_cast`) | Soundness (a pointer cast to a narrower integer keeps its gauge) | `e = (unsigned char)(uintptr_t)p; u = e; if (u == (uintptr_t)p) ... else ...` with `p = a + 3` | With `-eva-domains gauges`: `0` alarms and the `else` branch, which the compiled program takes, is dead | The cast yields an unknown integer; both branches stay reachable |
| `Gauges_core` | Overflow shortcut of `fits_in_type` with `PlusPI` / `MinusPI` (`gauges_domain.ml:1035-1039`, `1011-1014`; `bug_gauges_absolute_pointer_wrap`) | Soundness outside ISO C (`soundness_outside_iso_c`) | `char *p = (char *)16;` decremented `300` times, then `(uintptr_t)p > 100` | With `-eva-domains gauges -warn-unsigned-overflow`: `0` alarms and every program point after the loop is dead | Absolute-address arithmetic wraps at pointer width; all points stay reachable |

Its Rocq catalog also records design-level findings and documented preconditions on the model, and the probe records rejected candidates; see [`../gauges-verified/README.md`](../gauges-verified/README.md). No upstream report is created in this repository for them either.

The rows of `Equality_core` follow. Their reproducers are in [`../equality-verified/diff/diff_report.json`](../equality-verified/diff/diff_report.json) and their Rocq refutations in [`../equality-verified/rocq/NegativeWitnesses.v`](../equality-verified/rocq/NegativeWitnesses.v):

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Equality_core` | `Equality.Set.remove` / `hcexprs.ml` (`bug_stale_addrof_kill`; `equality.ml:248-252`, `hcexprs.ml:64-67,136-137`) | Soundness (stale `AddrOf`/`StartOf` equalities survive `Modified` kills) | `p = &a[i]; i = i + 1; if (p == &a[i]) ...` (`repro_1_addr_index.c`, plus field/StartOf variants) | With `-eva-domains equality`: `0` alarms, reachable branch dead (`NON TERMINATING FUNCTION`) | Invalidates `&a[i]` / `&p->f` / `StartOf` on `Modified` kills |
| `Equality_core` | `Equality_domain` recursive `unscope` (`bug_recursive_unscope_diff`; `equality_domain.ml:261-265,282-288,501-515`) | Soundness (`Memory_zone.diff` drops caller-local writes before `finalize_call`) | Recursive call mutating caller local via pointer under `-eva-unroll-recursive-calls 2` (`repro_4_rec_unscope.c`) | With `-eva-domains equality`: `0` alarms, stale `x == y` kept across call, reachable branch dead | `eds_modified` stays monotonic across `KDeleted` |
| `Equality_core` | `Eva__Equality.Set.union` (`bug_union_partition_corrupt`; `equality.ml:320-330`) | Soundness (partition invariant corruption) | Transitive merge of overlapping classes (`9/200` random trials + deterministic witness) | Leaves stale smaller classes; violates `subset b (union a b)` and associativity | Single-pass canonical merge preserves pairwise disjointness |
| `Equality_core` | `Eva__Equality.Set.choose` (`bug_choose_empty_dep_only`; `equality.ml:359-360`) | Fatal crash (`Not_found` on `mem (choose s) s`) | Non-empty map with dependency-only lvalue (`b = a + 1`) | `choose` returns empty class (`cardinal = 0`); `mem` raises `Not_found` | Returns only non-trivial equivalence classes (`None` if none) |

The rows of `Multidim_core` follow. Their reproducers are in [`../multidim-verified/diff/live/`](../multidim-verified/diff/live/) and their Rocq refutation theorems in [`../multidim-verified/rocq/NegativeWitnesses.v`](../multidim-verified/rocq/NegativeWitnesses.v), some on the modelled core and the others on reduced models of the unmodelled Eva glue:

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Reproducer | Witness Basis |
| :--- | :--- | :--- | :--- | :--- |
| `Multidim_core` | `Typed_memory.raw` drops union padding (`bug_multidim_union_padding`; `typed_memory.ml:228`) | Soundness | [`union_padding.c`](../multidim-verified/diff/live/union_padding.c) | Modelled core (fixed in extracted `raw`) |
| `Multidim_core` | Structure copy loses bound referers (`bug_multidim_copy_loses_referers`; `cell_memory.ml:310-343,626-637`) | Soundness | [`copy_loses_referers.c`](../multidim-verified/diff/live/copy_loses_referers.c) | Reduced glue model (`NegativeWitnesses.v`) |
| `Multidim_core` | `Bound.of_exp` ignores unsigned wraparound (`bug_multidim_unsigned_wrap_bound`; `segmentation.ml:166-184,199-202,253-271`) | Soundness | [`unsigned_wrap_bound.c`](../multidim-verified/diff/live/unsigned_wrap_bound.c) | Modelled core (`guard_no_wrap` not yet exported) |
| `Multidim_core` | Bound increment ignores unsigned wraparound (`bug_multidim_unsigned_wrap_incr`; `cell_memory.ml:234-249`, `segmentation.ml:224-240`) | Soundness | [`unsigned_wrap_incr.c`](../multidim-verified/diff/live/unsigned_wrap_incr.c) | Modelled core (`guard_no_wrap` not yet exported) |
| `Multidim_core` | `eva_domain_scope` drops bound referer sets (`bug_multidim_scope_drops_referers`; `cell_memory.ml:212-217,741-747`) | Soundness | [`scope_drops_referers.c`](../multidim-verified/diff/live/scope_drops_referers.c) | Reduced glue model (`NegativeWitnesses.v`) |
| `Multidim_core` | Oracle aborts on `AddrOf` index bound (`bug_multidim_oracle_addrof_crash`; `cell_oracle.ml:42-45`, `segmentation.ml:139-140`) | Fatal crash (exit `4`) | [`oracle_addrof_crash.c`](../multidim-verified/diff/live/oracle_addrof_crash.c) | Reduced glue model (`NegativeWitnesses.v`) |
| `Multidim_core` | `Abstract_offset.add_index` skips inner-array range check (`bug_multidim_pointer_index_range`; `abstract_offset.ml:96-115`) | Soundness | [`pointer_index_range.c`](../multidim-verified/diff/live/pointer_index_range.c) | Modelled core (`add_index_checked` not yet exported) |
| `Multidim_core` | `Bound.linearity` stops at `AddrOf` (`bug_multidim_linearity_addrof`; `segmentation.ml:137-160,224-240`) | Soundness | [`linearity_addrof.c`](../multidim-verified/diff/live/linearity_addrof.c) | Reduced glue model (`NegativeWitnesses.v`) |
| `Multidim_core` | `array_partition` empty segmentation crash (`bug_multidim_partition_empty_crash`; `segmentation.ml:515-534`, `typed_memory.ml:531-537`) | Fatal crash (exit `125`) | [`partition_empty_crash.c`](../multidim-verified/diff/live/partition_empty_crash.c) | Modelled core (fixed in extracted `Segmentation`) |
| `Multidim_core` | Memexec replay leaves caller array bounds stale (`bug_multidim_memexec_stale_bounds`; `cell_memory.ml:446-452,774-780`) | Soundness | [`memexec_stale_bounds.c`](../multidim-verified/diff/live/memexec_stale_bounds.c) | Reduced glue model (`NegativeWitnesses.v`) |

`MultidimGlue_core` restates the glue and guard rows of the table above (`#25`-`#31` and `oracle_addrof_crash`) as negative witnesses on exported `MultidimGlue_core` operations (with a further design witness, `narrow_drops_referers`, in [`../multidim-glue-verified/rocq/NegativeWitnesses.v`](../multidim-glue-verified/rocq/NegativeWitnesses.v)) and replays their reproducers under `-eva-domains multidim-glue`. They are the same rows, listed once.

The rows of `MemExec_core` follow (GitHub issues `#32`-`#34`). Their reproducers are in [`../memexec-verified/diff/diff_report.json`](../memexec-verified/diff/diff_report.json) and their Rocq refutations in [`../memexec-verified/rocq/NegativeWitnesses.v`](../memexec-verified/rocq/NegativeWitnesses.v):

| Domain | Frama-C `34.0~beta` Defect | Failure Class | Concrete Witness | Frama-C `34.0~beta` Behavior | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `MemExec_core` | `Octagons.Domain.finalize_call` (`bug_octagons_recursive_finalize_modified`; `octagons.ml:1828-1830`, Issue `#32`) | Soundness (ignores `recursion` renaming on `post.modified`) | Recursive callee writes `*p = 10` through caller `&x` (`live_oct_rec_finalize`) | Retains stale octagon bound `x - y`; unsound `NON TERMINATING FUNCTION` / wrong values | Maps `\copy<x>` back through `rec_revert` and invalidates caller relations on `x` |
| `MemExec_core` | `Taint_domain` recursive `unscope` (`bug_taint_recursive_unscope_drops_caller_taint`; `taint_domain.ml:476-488,544-548,773-775`, Issue `#33`) | Soundness (`leave_scope` strips caller local taint on recursive exit) | Recursive call with tainted caller local (`live_taint_rec_unscope`) | Drops caller local variable taint upon recursive return | Restores `rec_withdrawal` taint from caller `pre` on exit |
| `MemExec_core` | `Mem_exec.store_computed_call` + `Taint_domain.filter` (`bug_taint_memexec_acsl_taint_dropped`; `mem_exec.ml:183,217-232`, `taint_domain.ml:787-805`, Issue `#34`) | Soundness (drops pure ACSL `/*@ taint g; */` outside C outputs) | Cached call with ACSL taint on global not written by C statements (`live_taint_memexec_acsl`) | Cached replay drops taint on `g` | Retains `ts_acsl_written` bases across `filter` and cache replay |

Stages 14-32 (`BitwiseOffsm_core` through `WpQed_core`) add the rows below (GitHub issues `#35`-`#179`). `#139` is reported against Frama-C `master`. `#17` is reproduced again in `BitwiseOffsm_core` and `#33`-`#34` in `Taint_core`; they are listed once above. The failure class of each row is in its table, and the totals by class are in the header of this document:

| Domain | Frama-C `34.0~beta` Defect | Failure Class | GitHub Issue | Verified Behavior |
| :--- | :--- | :--- | :--- | :--- |
| `BitwiseOffsm_core` | `Offsm_value.merge_list` negative `Rel` remainder (`offsm_value.ml`; `bug_offsm_merge_list_negative_rem`) | Soundness | `#35` | Normalizes split slice remainders modulo `s2` |
| `BitwiseOffsm_core` | `Offsm_value.read_bit` maps `UNINITIALIZED`/`ESCAPINGADDR` to `` `Zero `` (`bug_offsm_read_bit_uninit_to_zero`) | Soundness | `#36` | Preserves indeterminate bits as `BitZeroOne` |
| `BitwiseOffsm_core` | `Offsm_value.sign_bit` / `signed_default` synthesizes `BOTVALUE` on indeterminate sign bit (`bug_offsm_cast_signed_uninit_botvalue`) | Soundness | `#37` | Signed cast over indeterminate sign bit yields initialized `Top` |
| `BitwiseOffsm_core` | `Offsm_value.bnot` crashes (`Assert_failure` at `ival.ml:979`) on float slices (`bug_offsm_bnot_float_crash`) | Fatal crash | `#38` | Total bit-level `BNot` without crashing on float slices |
| `BitwiseOffsm_core` | `Offsm_value.merge_list` crashes (`Assert_failure` at `offsm_value.ml:160`) on mismatched widths (`bug_offsm_merge_list_size_mismatch_crash`) | Fatal crash | `#39` | Returns explicit `None` on width mismatch |
| `BitwiseOffsm_core` | `Offsm_domain.D.store` crashes (`Assert_failure` at `offsm_domain.ml:117`) on `` `Top `` size (`bug_offsm_domain_store_top_size_crash`) | Fatal crash | `#40` | Safe `STop` fallback in `bw_store` |
| `BitwiseOffsm_core` | `Offsm_value` reduced product omits `strengthen_v` on shifts and `forward_cast` (`bug_offsm_shift_cast_no_strengthen`) | Precision | `#41` | Calls `ov_strengthen_v` after shifts and casts |
| `SubdividedEval_core` | `Subdivided_evaluation.make_info_list` subdivides `volatile` lvalues (`subdivided_evaluation.ml:704-707`; `bug_subdiv_volatile_lvalue_unsound`) | Soundness | `#42` | `select_nonlinear_vars` rejects `volatile` lvalues |
| `Taint_core` | `LatticeSingleTaint.is_included` ignores `assume_stmts` and `tainted_call` (`taint_domain.ml:232-235`; `bug_taint_is_included_ignores_assume_stmts`) | Soundness | `#43` | Checks `assume_stmts` and `tainted_call` inclusion |
| `Taint_core` | `TransferSingleTaint.start_call` ignores tainted function-pointer callee (`taint_domain.ml:476-488`; `bug_taint_start_call_ignores_callee_fnptr`) | Soundness | `#44` | Propagates callee expression taint into `tainted_call` |
| `Taint_core` | `Domain.logic_assign_per_taint` ignores tainted control scope and LHS address deps (`taint_domain.ml:708-731`; `bug_taint_logic_assign_drops_control_and_lhs_taint`) | Soundness | `#45` | Preserves control scope and LHS address taint |
| `Taint_core` | `Domain.logic_assign_per_taint` merges indirect `\from` deps into `locs_data` only (`taint_domain.ml:708-731`; `bug_taint_logic_assign_misclassifies_indirect_as_direct`) | Soundness | `#46` | Preserves indirect taint classification |
| `Taint_core` | `TransferSingleTaint.arg_to_zone` under `-eva-taint-auto` taints only `sizeof(*arg)` bytes (`taint_domain.ml:506-513,552-589`; `bug_taint_auto_taint_arg_only_first_byte`) | Soundness | `#47` | Taints full buffer extent in `auto_taint_buf` |
| `Taint_core` | `Taint_domain` with `-eva-slevel` splits one-sided tainted branch and drops taint (`taint_domain.ml:417-436,444-459`; `bug_taint_slevel_one_sided_branch_drops_taint`) | Soundness | `#48` | Tracks control taint across all branch traces |
| `BuiltinsMem_core` | `frama_c_memset_imprecise` drops `Model.is_reachable` guard on out-of-bounds tail (`builtins_memory.ml:290-296`; `bug_memset_imprecise_extra_oob_bottom`) | Soundness | `#49` | Preserves reachable prefix when OOB tail is Bottom |
| `BuiltinsMem_core` | `Frama_C_is_base_aligned` raises uncaught `Division_by_zero` on 0 alignment (`builtins_memory.ml:584-585`; `bug_is_base_aligned_div_by_zero`) | Fatal crash | `#50` | Guards `alignment > 0` before remainder |
| `BuiltinsMem_core` | `Builtins_string.read_exact_char` truncates `offset <= max(from)`, dropping valid lengths/pointers (`builtins_string.ml:66-68`; `bug_string_read_exact_char_truncate`) | Soundness | `#51` | Rounds up to first matching offset `>= max(from)` |
| `BuiltinsMem_core` | `Builtins_string.return_pointer` overwrites `Base.null` via `V.add` instead of `V.join` (`builtins_string.ml:298`; `bug_string_return_pointer_null_overwrite`) | Soundness | `#52` | Joins `Base.null` matches with `NULL` |
| `BuiltinsMem_core` | `Builtins_string.return_top` re-raises `Error_Top` on `Cvalue.V.top` (`builtins_string.ml:302-305,382-383`; `bug_string_return_top_crash`) | Fatal crash | `#53` | Returns `V.top` cleanly without calling `fold_bases` |
| `BuiltinsMem_core` | `frama_c_vla_free` unconditionally calls `free_aux ~strong:true` on weak VLA bases (`builtins_malloc.ml:665`; `bug_vla_free_strong_on_weak_base`) | Soundness | `#54` | Performs weak free on weak VLA bases |
| `BuiltinsMem_core` | `realloc_imprecise_weakest` ignores old bases and loses data (`builtins_malloc.ml:806-810`; `bug_realloc_imprecise_loses_data`) | Soundness | `#55` | Preserves prior contents across imprecise `realloc` |
| `BuiltinsMem_core` | `calloc`/`reallocarray` `zero_to_max_bytes` uses `SIZE_MAX + 1` (`builtins_malloc.ml:502-503`; `bug_calloc_reallocarray_off_by_one_max_bytes`) | Soundness + Crash | `#56` | Clamps allocation bound to `SIZE_MAX` |
| `SymbolicLocs_core` | `Mem_exec` replay re-injects stale symbolic key (`symbolic_locs.ml:407-414,583-605`; `bug_memexec_stale_reuse`) | Soundness | `#57` | Conservative `sl_reuse` checks key zone and value bases |
| `SymbolicLocs_core` | `Mem_exec` replay crashes (`Assert_failure` at `symbolic_locs.ml:62`) when both states bind key (`bug_memexec_merge_crash`) | Fatal crash | `#58` | Total merge without `assert false` |
| `SymbolicLocs_core` | `free()` keeps keys whose value points into freed base (`symbolic_locs.ml:215-220`; `bug_free_dangling`) | Soundness | `#59` | Removes keys referencing freed base in zone or value |
| `SymbolicLocs_core` | `finalize_call` ignores recursion and keeps inner keys over caller locals (`symbolic_locs.ml:547`; `bug_recursive_finalize_stale`) | Soundness | `#60` | Base-level cleanup on recursive `sl_finalize_call` |
| `SymbolicLocs_core` | `start_recursive_call` removes keys by syntax only (`symbolic_locs.ml:343-349,538-545`; `bug_recursive_start_stale`) | Soundness | `#61` | Removes keys by zone/value base in `sl_start_call` |
| `LogicEval_core` | `eval_term` computes `~` on an integer term at stale unsigned operand `etype` (`eval_terms.ml:1115-1123,1191-1199,524-534`; `bnot_unsigned_etype`) | Soundness | `#82` | Uses mathematical signed bitwise complement (`-x - 1`) in `aeval` |
| `LogicEval_core` | `reduce_by_predicate` reduces by the positive body of a negated `\exists` (`eval_terms.ml:2388-2397`; `nexists_positive_reduce`) | Soundness | `#83` | Negates body / preserves reachable states in `reduce_nexists` |
| `LogicEval_core` | `reduce_by_predicate` ignores polarity of `\aligned` under `!\aligned` (`eval_terms.ml:2331-2347`; `not_aligned_reduce`) | Soundness | `#84` | Does not drop unaligned pointers under negative polarity |
| `LogicEval_core` | `\subset` treats may-be-empty flag as is-empty and returns `False` (`eval_terms.ml:2772-2788,1129-1176`; `subset_maybe_empty`) | Soundness | `#85` | Returns `SUnknown` when LHS range may be empty |
| `LogicEval_core` | Reduction by `!\initialized` on a half-initialized aggregate produces Bottom (`eval_terms.ml:2357-2377`, `eval_op.ml:70-117`; `not_initialized_aggregate`) | Soundness | `#86` | Preserves reachable partial-initialization states |
| `LogicEval_core` | Logic cast `(_Bool)e` treated as no-op on narrow unsigned types (`eval_terms.ml:1178-1189,548-563,567-591`; `bool_cast_noop`) | Soundness | `#87` | Normalizes non-zero values to `1` in `cast_bool` |
| `LogicEval_core` | `\block_length` gets C type `char*` and aborts integer-only operators (`eval_terms.ml:1322,524-534`, `cvalue_forward.ml:483-492`; `block_length_etype_crash`) | Fatal crash | `#88` | Assigns integer `etype` to `\block_length` |
| `LogicEval_core` | Logic cast from float to C integer silently drops out-of-range values (`eval_terms.ml:777-799`; `float_to_int_cast_range`) | Soundness | `#89` | Flags out-of-range float-to-int conversions without dropping them |
| `LogicEval_core` | Integer logic variable narrowed against a real crashes `Ival` (`eval_terms.ml:1881-1883,2124-2129`; `integer_var_real_narrow_crash`) | Fatal crash | `#90` | Keeps integer representation when narrowing by a real value |
| `LogicEval_core` | `\valid` on pointer to `const` returns `False` on empty ranges (`eval_terms.ml:2509-2512`; `valid_const_empty`) | Soundness | `#91` | Evaluates empty range to `STrue` before const check |
| `LogicEval_core` | `\valid{L}` / `\valid_read{L}` ignores label `L` and uses current state (`eval_terms.ml:2498-2501,2319-2326`; `valid_label_ignored`) | Soundness | `#92` | Evaluates base validity in the labeled environment `L` |
| `LogicEval_core` | Postcondition of behavior with unknown `assumes` emitted with raw `Invalid` status (`transfer_logic.ml:398-402,417-445,450-499`; `inactive_behavior_invalid`) | Soundness | `#93` | Weakens behavior clause status to `SUnknown` when `assumes` is unknown |
| `LogicEval_core` | Set comprehension keeps non-empty under-approximation; `\separated` returns `False` (`eval_terms.ml:1350-1357,2660-2695`; `comprehension_under_separated`) | Soundness | `#94` | Clears under-approximation when comprehension may be empty |
| `InitScoping_core` | `initialize_var_zero_or_volatile` skips volatile non-first union members (`initialization.ml:206-210,234`; `bug_union_volatile_init`) | Soundness | `#62` | Inspects all union members and overlays volatile bytes with `Top` |
| `InitScoping_core` | `initialize_var_lib_entry` pins `const` union member over mutable sibling (`initialization.ml:249-270,296-308`; `bug_lib_entry_union_const_overwrite`) | Soundness | `#63` | Checks full-object immutability before applying `const` initializer |
| `InitScoping_core` | `initialize_var_lib_entry` aborts (`Self.fatal`) on `const fc_mutable` `StrInit` (`initialization.ml:301-305,371-374`; `bug_lib_entry_fc_mutable_strinit_crash`) | Fatal crash | `#64` | Handles `fc_mutable` string arrays without fatal abort |
| `InitScoping_core` | `Cvalue_init.initialize_var_using_type` hardcodes `Fval.top_finite`, ignoring `-warn-special-float` (`cvalue_init.ml:108-112`; `bug_cvalue_init_float_ignores_special_float`) | Soundness | `#65` | Honors `SFAll`/`SFNoNan`/`SFFinite` special-float configuration |
| `InitScoping_core` | `finalize_call`/`finalize_recursive_call` fail to rename recursive copy bases in `post_clob` (`cvalue_domain.ml:179-196`; `bug_recursion_clob_base_rename`) | Soundness | `#66` | Reverts recursive copy bases in `clobbered_set` before `replace_base` |
| `InitScoping_core` | `frama_c_memset` hardcodes `c_clobbered = bottom`, dropping `ESCAPINGADDR` (`builtins_memory.ml:572`; `bug_memset_drops_clobbered_locals`) | Soundness | `#67` | Propagates clobbered local bases on `memset` |
| `Partitioning_core` | `Trace_partitioning.reset_store` under `-eva-hierarchical-convergence` wipes `store_partition` without clearing `store_index` (`bug_hierarchical_convergence_stale_index`) | Soundness | `#68` | Resets both partition store and index together |
| `Partitioning_core` | `flow_actions_v` disables rationing (`max_int`) on `Skip` with `//@ merge/split`, preventing WTO widening (`bug_skip_annot_loop_head_never_widens`) | Non-termination | `#69` | Preserves loop-head rationing across annotation `Skip` statements |
| `Partitioning_core` | `find_next_branches` has no visited set and hangs on `//@ split \cases` before an unconditional loop (`bug_find_next_branches_cycle_diverge`) | Non-termination | `#70` | Tracks visited CFG nodes to guarantee termination |
| `Partitioning_core` | `widen_hint_terms_of_terms` raises uncaught `Logic_to_c.No_conversion` on logic-term lvalues (`bug_widen_hint_non_c_lval_crash`) | Fatal crash | `#71` | Safely skips non-C widen-hint lvalues instead of crashing |
| `Traces_core` | `Loops.is_included` on `Base` ignores `g1` and `Traces.join` drops reachable branches (`traces_domain.ml:357-358,700-701`; `traces_base_is_included_drops_branch`) | Soundness | `#72` | Checks graph inclusion on `LBase` and preserves both branches in `join` |
| `Traces_core` | `Traces.is_included` omits `c2 == top` check and returns `false` on `Traces.top` (`traces_domain.ml:542,674-681`; `traces_is_included_top_false`) | Soundness | `#73` | Returns `true` whenever RHS is `TsTop` |
| `Traces_core` | `Loops.is_included`/`join_loops` on `UnrollLoop` vs `OpenLoop` corrupt traces and drop unrolled exits (`traces_domain.ml:376-377,504-509`; `traces_unroll_open_join_corrupts_trace`) | Soundness | `#74` | Checks loop graph inclusion and joins exits soundly |
| `Traces_core` | `Traces.join` raises `Assert_failure` (`not_same_origin`) under `-eva-domains-function` (`traces_domain.ml:703`; `traces_join_not_same_origin_crash`) | Fatal crash | `#75` | Total graph join without shared-origin assertion failure |
| `Traces_core` | `-eva-traces-unify-loop` diverges infinitely on recursive functions with loops (`traces_domain.ml:757-768,1223-1249`; `traces_unify_loop_rec_divergence`) | Non-termination | `#76` | Depth-bounded widening (`api_widen_bounded`) terminates cleanly |
| `Traces_core` | `start_call` emits `EnterScope` before `Assign` and `LeaveScope` is a no-op, shadowing recursive formals (`traces_domain.ml:1140-1154`; `traces_rec_call_scope_shadowing`) | Soundness | `#77` | Emits formal assignments in safe order (`api_start_call_safe`) |
| `Traces_core` | `copy_edges` raises uncaught `Not_found` when `leave_loop` exits an empty `OpenLoop` (`traces_domain.ml:646-672`; `traces_copy_edges_empty_exit_not_found`) | Fatal crash | `#78` | Binds loop start node cleanly during edge copy |
| `Traces_core` | `enter_loop` corrupts `Top` and `incr_loop_counter`/`leave_loop`/`widen` crash on `Top`/`Base` (`traces_domain.ml:757-768,1210-1255`; `traces_top_loop_ops_crash`) | Soundness + Crash | `#79` | Preserves `TsTop` and handles `LBase` totally across loop ops |
| `Traces_core` | `post_analysis` aborts (exit `4`) when `-eva-traces-dot`/`-project` hits `Bottom` or `Top` (`traces_domain.ml:1288-1299`; `traces_post_analysis_bottom_top_crash`) | Fatal crash | `#80` | Skips export gracefully on `TsBottom`/`TsTop` |
| `Traces_core` | `Graph.epsilon_path` `Node.compare <= 0` guard rejects backward-numbered `Msg "join"` edges (`traces_domain.ml:278-290`; `traces_backward_epsilon_path`) | Soundness | `#81` | Cycle-safe visited-set `epsilon_path` handles backward node IDs |
| `Mthread_core` | `Mt_register.Make.update` strong-updates every key of an imprecise mutex/thread set (`mt_register.ml:83-98,194-202`; `bug_weak_update_strong_lock_suspend`) | Soundness | `#95` | Applies weak update (`join`) on cardinality > 1 targets |
| `Mthread_core` | `Mt_domain.finalize_call` / `aux_mutex` retain stale `Locked` mutexes on error/imprecise unlock (`mt_domain.ml:269-270`, `mt_analysis_hooks.ml:676-696`; `bug_unlock_error_keeps_locked`) | Soundness | `#96` | Falls back to `Top` mutex status on error/imprecise unlock |
| `Mthread_core` | Self-replicated threads sharing a `Thread.t` never interfere with each other (`interferences.ml:307-318`, `mt_shared_vars.ml:559-568`; `bug_self_replicated_thread_no_interference`) | Soundness | `#97` | Multiplicity-aware self-interference on replicated threads |
| `Mthread_core` | `Interference.is_included` ignores access footprint, dropping newly discovered shared bases (`interferences.ml:42-43,131-132,228-237`; `bug_interference_is_included_ignores_access`) | Soundness | `#98` | Compares both values and access footprints in `interf_is_included` |
| `Mthread_core` | Default `-mt-write-races=false` omits write-only shared variables from interference injection (`mt_shared_vars.ml:587-591`; `bug_write_only_shared_var_dropped`) | Soundness | `#99` | Tracks both read-write and write-write shared bases |
| `Mthread_core` | `keep_globals_only`/`Base.is_global` ignores escaped stack-local variables passed to child threads (`interferences.ml:358`, `mt_shared_vars.ml:46,77`; `bug_local_stack_ptr_shared_ignored`) | Soundness | `#100` | Tracks escaped stack-local bases in shared-memory and interference sets |
| `Mthread_core` | Mutex unlock only syncs Cvalue and skips `Interferences.inject` on non-Cvalue domains (`mt_analysis_hooks.ml:692`, `interferences.ml:356-381`; `bug_unlock_missing_domain_interference_injection`) | Soundness | `#101` | Injects concurrent interferences across all domains on unlock |
| `Mthread_core` | `Mt_cfg.update_cfg_contexts` reads locked mutexes from `state_after` instead of `state_before` (`mt_cfg.ml:832-848`; `bug_cfg_context_state_after_hides_call_arg_race`) | Soundness | `#102` | Computes call-argument lockset from pre-call state |
| `Mthread_core` | `Mt_analysis_hooks` silently drops imprecise `thread_create` function pointers and `thread_start` IDs (`mt_analysis_hooks.ml:383,445`; `bug_imprecise_thread_create_start_ignored`) | Soundness | `#103` | Iterates all possible callee targets and thread IDs |
| `DomainProduct_core` | `Taint_domain.logic_assign None` keeps stale untainted facts under `Restrict` no-write (`domain_builder.ml:469-478`, `taint_domain.ml:732-734`; `bug_taint_mode_havoc`) | Soundness | `#104` | Havocs written locations to top taint under `Restrict` no-write |
| `DomainProduct_core` | `-eva-domains-function` accepts `cvalue`, causing false dead code (`f+r`) or fatal abort (`f+w`) (`abstractions.ml:779-798`, `domain_builder.ml:421-582`; `bug_cvalue_mode_scope`) | Soundness + Crash | `#105` | Rejects restricting `cvalue` per-function in `api_cfg_fixed` |
| `BuiltinsFloat_core` | `Float_interval.pow` drops C99 result `1` for `pow(NaN, y)` with `0 in y` and `pow(x, NaN)` with `1 in x` (`float_interval.ml:918-929`; `bug_pow_nan_special_values`) | Soundness | `#106` | Joins `[1, 1]` into `pow` result whenever special-value rule applies |
| `BuiltinsFloat_core` | `Frama_C_builtin_split` raises uncaught `Z.Overflow` for split level `>= 2^62` (`builtins_split.ml:159-171`; `bug_split_level_overflow`) | Fatal crash | `#107` | Compares split level in arbitrary-precision `Z` without `Z.to_int` |
| `BuiltinsFloat_core` | Numerors `IEEE754.machine_epsilon`/`machine_delta` compare with `ulp` instead of smallest normal (`IEEE754.ml:176-193`; `bug_ieee754_elementary_threshold`) | Soundness | `#108` | Compares against smallest normal `2^-1022` for subnormal rounding error |
| `BuiltinsFloat_core` | Numerors `IEEE754.is_linear_exact` checks Sterbenz/zero on real values instead of floats (`IEEE754.ml:381-394`; `bug_ieee754_exactness_on_reals`) | Soundness | `#109` | Checks exactness condition on the rounded floating-point operands |
| `BuiltinsFloat_core` | `Frama_C_watch_value`/`Frama_C_watch_cardinal` abort with internal fatal error on non-constant size/count (`builtins_watchpoint.ml:36-51`; `bug_watch_outside_fatal`) | Fatal crash | `#110` | Returns total error/skip result without crashing on non-constant args |
| `EvalTransfer_core` | Equality domain records bitfield assignments without truncation; `backward_eval` reduces RHS wrongly (`equality_domain.ml:386-400`, `evaluation.ml:1320-1337`; `bug_eq_bitfield_trunc`) | Soundness | `#111` | Guards equality recording against truncating bitfield stores |
| `EvalTransfer_core` | `written_formals` ignores `asm` outputs; `gather_reduced_arguments` reduces caller arg by overwritten formal (`backward_formals.ml:27-48`, `transfer_stmt.ml:337-374`; `bug_asm_written_formal`) | Soundness | `#112` | Includes `asm` outputs in `written_formals` before back-reduction |
| `EvalTransfer_core` | `truncate_float_bound` raises `Z.Overflow` on float-to-`unsigned __int128` cast (`evaluation.ml:727-745`; `bug_f2u128_overflow`) | Fatal crash | `#113` | Guards non-finite / out-of-range float bounds in `Z` |
| `InoutSign_core` | `Inout_domain.start_call`/`finalize_call` drop reads of call arguments and function pointer (`inout_domain.ml:232-236`; `bug_inout_call_args`) | Soundness | `#114` | Records call-argument and callee-expression read zones |
| `InoutSign_core` | `Inout_domain.finalize_call` ignores recursion substitution, leaking `\copy` bases into sure outputs (`inout_domain.ml:232-236`; `bug_inout_recursive_copies`) | Soundness | `#115` | Applies recursion base substitution to callee outputs and sure outputs |
| `InoutSign_core` | Non-constant global initializers become sure outputs and inputs of entry point (`inout_domain.ml:244-246`, `initialization.ml:106-114`; `bug_inout_entry_initializers`) | Soundness | `#116` | Starts entry point with clean inout state independent of global init |
| `InoutSign_core` | `Hcexprs` hash-conses `a * -0.` and `a * -(-0.)` via OCaml float `=`, proving true assertion invalid (`hcexprs.ml:24-56`, `eva_ast_types.ml:61-79`; `bug_hcexprs_signed_zero`) | Soundness | `#117` | Compares floating-point constants by exact IEEE-754 bit pattern |
| `ApronGlue_core` | `translate_expr` on `CastE` omits `coerce` on operand type, losing unsigned wraparound and unary negation (`apron_domain.ml:251-252`; `DEF-APRON-01`) | Soundness | `#118` | Coerces operand to source integer type before widening cast |
| `ApronGlue_core` | `start_call` omits `coerce` on call arguments, assigning out-of-range wrapped values to formals (`apron_domain.ml:636-637`; `DEF-APRON-02`) | Soundness | `#119` | Coerces actual arguments to formal integer type on call entry |
| `ApronGlue_core` | `truncate_interval` has inverted `SignedOverflow`/`UnsignedOverflow` guards, clamping wraparound intervals (`apron_domain.ml:289-307`; `DEF-APRON-03`) | Soundness | `#120` | Applies wraparound modular truncation when overflow alarms are disabled |
| `ApronGlue_core` | `reduce_apron_itv` injects `Ival.bottom` into `Main_values.Interval.t`, raising uncaught `Error_Bottom` (`apron_domain.ml:730-745,324`; `DEF-APRON-04`) | Fatal crash | `#121` | Guards bottom intervals cleanly without throwing `Error_Bottom` |
| `ApronGlue_core` | Unchecked Apron env mismatches in `is_included`/`widen`/`narrow`/`compare`, duplicate-var crash in `enter_scope`, non-antisymmetric `compare`, swapped `reduce` width check (`apron_domain.ml:146,375-411,535`; `DEF-APRON-05`) | Fatal crash | `#122` | Reconciles environments via LCE and deduplicates `enter_scope` variables |
| `LogicEvalExt_core` | `check_from` looks up From dependencies at under-approximated assigns zone, validating false `\from` (`logic_inout.ml:148-159,165-193`; `from_verify_under_assigns_zone`) | Soundness | `#123` | Checks From dependencies against over-approximated assigns zone |
| `LogicEvalExt_core` | Under `-eva-use-spec`, `emit_postcond_status` emits `ensures` statuses with no hypothesis, validating false postconditions (`transfer_logic.ml:54-56,81`; `use_spec_post_valid_without_hyps`) | Soundness | `#124` | Attaches specification hypotheses to emitted postcondition statuses |
| `LogicEvalExt_core` | `refine_active` treats `Unknown` `assumes` as active on per-behavior route, corrupting never-active behavior statuses (`transfer_logic.ml:398-401,478,529`; `per_behavior_unknown_assumes_active`) | Soundness | `#125` | Distinguishes `True` vs `Unknown` `assumes` on per-behavior evaluation |
| `LogicEvalExt_core` | `for_behavior` annotation emits raw status without behavior `assumes` guard (`transfer_logic.ml:553-587`; `for_behavior_annot_raw_status`) | Soundness | `#126` | Guards `for b:` annotation statuses by behavior activation predicate |
| `LogicEvalExt_core` | `\freeable` ignores prior `free`, reporting freed heap blocks as still freeable (`eval_terms.ml:2716-2718`, `builtins_malloc.ml:584-599`; `freeable_ignores_free`) | Soundness | `#127` | Tracks freed-base state in lifetime predicates so `\freeable` is false after `free` |
| `LogicEvalExt_core` | Real extremum over empty range crashes with `Assert_failure` (`eval_terms.ml:1665-1668`, `ival.ml:140`; `extremum_real_empty_range_crash`) | Fatal crash | `#128` | Returns `Bottom` cleanly on empty real extremum range |
| `LogicEvalExt_core` | Under-approximated offsetmap interval read ignores misalignment (`eval_op.ml:225-232`; `offsm_under_interval_misaligned`) | Soundness | `#129` | Checks exact alignment before returning under-approximated interval |
| `Numerors_core` | `IEEE754.elementary` calls `Rational.log2 0`, crashing with `Invalid_argument("0")` (`bug_elementary_log2_zero`) | Fatal crash | `#130` | Guards zero operand before computing `log2` error bound |
| `Numerors_core` | `IEEE754` mul/div skip rounding error of power-of-two scaling on subnormal results (`bug_pow2_scaling_underflow`) | Soundness | `#131` | Adds subnormal rounding error when power-of-two scaling underflows |
| `Numerors_core` | `IEEE754.backward_binop` reduces float comparisons on real values instead of floats (`bug_backward_compare_on_reals`) | Soundness | `#132` | Performs backward comparison reduction on the floating-point intervals |
| `Numerors_core` | `Reduce_Cast` gives non-representable int-to-float casts (`2^24+1`, `2^53+1`) zero error (`bug_int_to_float_cast_exact`) | Soundness | `#133` | Adds rounding error when integer exceeds significand precision |
| `Numerors_core` | `Rational.sqrt` loops forever on `+inf`, hanging Numerors after widened loops (`bug_sqrt_infinite_bound_hang`) | Non-termination | `#134` | Handles infinite upper bounds without iterating Newton `sqrt` |
| `Numerors_core` | `IEEE754.sqrt` scales propagated abs error by `x` instead of `sqrt(x)` under `none`/`relative` (`bug_sqrt_absolute_scale`) | Soundness | `#135` | Scales propagated error by `sqrt(x)` (or sound upper bound) |
| `Numerors_core` | Numerors `Frama_C_double_interval` uses real bounds and zeroes errors, excluding float bounds (`bug_double_interval_real_bounds`) | Soundness | `#136` | Preserves floating-point bounds and error envelope in `Frama_C_double_interval` |
| `Numerors_core` | `Rational.represents` double-rounds binary32 constants through binary64 (`bug_represents_double_rounding`) | Soundness | `#137` | Rounds binary32 constants directly without intermediate binary64 rounding |
| `Numerors_core` | Double-to-float cast of singleton rounds real value and drops accumulated abs error (`bug_cast_singleton_real_rounding`) | Soundness | `#138` | Propagates accumulated error across singleton double-to-float casts |
| `Numerors_core` | `sterbenz_lemma` (Frama-C `master` regression) treats zero interval endpoint as zero operand (`bug_sterbenz_zero_endpoint`) | Soundness (`master`) | `#139` | Requires singleton zero operand before declaring `l - r` exact |
| `EvaInfra_core` | `Eva_ast_builder.normalize_condition` inverts IEEE-754 float order relations, dropping `NaN` (`eva_ast_builder.ml:250-256`; `normalize_condition_nan`) | Soundness | `#140` | Preserves IEEE-754 `NaN` semantics without inverting float comparisons |
| `EvaInfra_core` | `Eva_ast_utils.const_fold` returns unnormalized/wrong-typed `LAnd`/`LOr` and double-rounds `int64 -> float` (`eva_ast_utils.ml:287,343-346`; `const_fold_land_and_double_round`) | Soundness | `#141` | Normalizes logical ops to `{0, 1}` and rounds `int64 -> float` directly |
| `EvaInfra_core` | `Eva_ast_builder.Build.field` crashes on typedef-ed structs; `Build.lval` violates qualifier congruence (`eva_ast_builder.ml:210-217,229-230`; `build_field_typedef_crash`) | Fatal crash | `#142` | Unrolls typedefs before struct field lookup and preserves qualifiers |
| `EvaInfra_core` | `Eval_typ.need_cast` elides pointer-alignment and int-to-pointer casts, suppressing alarms (`eval_typ.ml:180-188`; `eval_typ_need_cast_pointer_alarms`) | Soundness | `#143` | Retains casts affecting pointer alignment or int-to-pointer validity |
| `EvaInfra_core` | `Eval_typ.ik_attrs_range` crashes on `FRAMA_C_BITFIELD_SIZE(0)`; `refine_fun_ptr` raises `Assert_failure` (`eval_typ.ml:92-98,132-153`; `eval_typ_bitfield_and_funptr_crash`) | Fatal crash | `#144` | Handles zero-width bitfields and non-function pointers totally |
| `EvaInfra_core` | `Widen.dynamic_bases_of_lval` fails to catch `Error_Top` on dynamic `widen_hints` (`widen.ml:423-430`; `widen_dynamic_top_crash`) | Fatal crash | `#145` | Catches top-zone hints cleanly with sound fallback |
| `EvaInfra_core` | `Eva_annotations.SplitTermAnnotation` export/import collides string literal `\\cases` with `\cases` (`eva_annotations.ml:208-239`; `eva_annotations_cases_collision`) | Functional (codec) | `#146` | Uses injective tag encoding separating literals from `ConditionalCases` |
| `EvaInfra_core` | `Cvalue_queries.backward_location` evaluates aggregates with `conflate_bottom:true`, collapsing padded structs to `BOTTOM` (`cvalue_queries.ml:115-150`; `cvalue_queries_backward_aggregate_padding`) | Soundness | `#147` | Evaluates aggregate lvalues with `conflate_bottom:false` |
| `EvaInfra_core` | `Eva_results.get_results`/`set_results` drops `Property.IPReachable`, promoting Dead false assertions to Valid (`eva_results.ml:137-138,144-183`; `eva_results_roundtrip_dead_to_valid`) | Soundness | `#148` | Preserves `IPReachable` property hypotheses across results round-trip |
| `EvaInfra_core` | `Results.is_empty`/`is_bottom`/`consolidated`/`callee` return wrong answers and `by_callstack` crashes (`results.ml:121-125,256-266,494-498,591-601,753-755`; `results_queries_bottom_empty_top_callee`) | Soundness + Crash | `#149` | Distinguishes empty/bottom/top request states cleanly across queries |
| `EvaInfra_core` | `Red_statuses.is_red` returns false for invalid `Kglobal` initializer alarms and invalid `\at(_, L)` assertions (`red_statuses.ml:86-102`; `red_statuses_kglobal_and_at_label`) | Soundness | `#150` | Flags invalid `Kglobal` and `\at(_, L)` properties as red statuses |
| `EvaInfra_core` | `Builtins.process_result` drops `Locals_scoping.clobbered_set` for `Result` builtins, missing dangling alarms (`builtins.ml:259,273`; `builtins_result_drops_clobbered`) | Soundness | `#151` | Propagates `clobbered_set` across `Result` builtin returns |
| `EvaInfra_core` | `Builtins.inconsistent_builtin_typ` crashes on function typedefs; `compute_arguments` aborts on extra args (`builtins.ml:153-164,248-256,297-300`; `builtins_typedef_fn_and_extra_args`) | Fatal crash | `#152` | Unrolls function typedefs and checks extra-argument arity cleanly |
| `EvaInfra_core` | `Frama_C_assert` crashes on structs containing zero and silently reports true on uninitialized structs (`builtins_misc.ml:17-42`; `builtins_misc_assert_struct`) | Soundness + Crash | `#153` | Evaluates scalar/aggregate truthiness without crashing or ignoring uninit |
| `WpQed_core` | `Qed.Term` `eq_symb`/`neq_symb` rewrites `Aset(m, k, v) = Acst(_, v0)` to `v = v0 /\ m = Acst(_, v0)` (`qed/term.ml:1869-1870,1934-1935`; `bug_qed_acst_aset_eq`) | Soundness | `#154` | Preserves extensional array equality without dropping index-`k` overwrite |
| `WpQed_core` | `Qed.Term.consequence` calls `consequence_and` on `Or` and returns `False` on contradictory `Imply` premise (`qed/term.ml:1750-1770`; `bug_qed_consequence_or_imply`) | Soundness | `#155` | Filters disjunctions properly and returns `True` on contradictory `Imply` |
| `WpQed_core` | `Qed.Term` `lc_alpha`/`rebuild` omit recursing into `Acst(t, v)`, leaving variables unsubstituted (`qed/term.ml:2170,2256`; `bug_qed_acst_subst_alpha`) | Soundness | `#156` | Recurses into constant-array elements during substitution and closing |
| `WpQed_core` | `Wp.Cmath.builtin_pow` rewrites `pow(a, 0) -> 1` and `pow(a, 1) -> a` without `a > 0` guard (`wp/Cmath.ml:252-257`; `bug_cmath_pow_nonpos`) | Soundness | `#157` | Applies `pow` simplification only when `a > 0` is established |
| `WpQed_core` | `Wp.Cint.smp_cmp_with_lsl` treats `Sign_val.non_zero` as strictly positive, proving `((1 | x) << 1) <= ((1 | x) << 2)` (`wp/Cint.ml:715-720`; `bug_cint_lsl_cmp_nonzero`) | Soundness | `#158` | Checks strict `sign_gt_zero` (and reverses order for `sign_lt_zero`) |
| `WpQed_core` | `Wp.Cint.smp_bitk_positive` omits `k >= 0` guard, deriving congruence contradiction on `k = -1` (`wp/Cint.ml:449-496,816`; `bug_cint_bittest_neg_k`) | Soundness | `#159` | Guards every `bit_test` rewrite branch with `k >= 0` |
| `WpQed_core` | `Wp.Cint.smp_eq_with_lsl_cst` checks `is_negative` instead of `not is_positive`, proving `\forall k; (1 << k) != 0` (`wp/Cint.ml:690-699`; `bug_cint_lsl_cst_unconstrained_shift`) | Soundness | `#160` | Requires `sign_ge_zero e` before discharging `(a1 << e) == b1` |
| `WpQed_core` | `Wp.Cint.smp_shift` raises uncaught `Z.Overflow` on large constant shift counts (`wp/Cint.ml:538`; `bug_cint_shift_overflow_crash`) | Fatal crash | `#161` | Caps shift evaluation safely without raising `Z.Overflow` |
| `WpQed_core` | `Wp.Cfloat` collapses `-0.0` to `+0.0` in literals and constant folding, proving `1.0f / (-0.0f) == +inf` (`wp/Cfloat.ml:134,330,400-408`; `bug_cfloat_neg_zero_fold`) | Soundness | `#162` | Preserves signed zero via Flocq bit-level folding (`1.0f / (-0.0f) = -inf`) |
| `WpQed_core` | `Wp.Cfloat.round` unconditionally rewrites `to_f32(of_f32 b) -> b` without `is_finite` guard (`wp/Cfloat.ml:388-396`; `bug_cfloat_round_of_real_uncond`) | Soundness | `#163` | Guards `to_f32(of_f32 b)` on finite values and rejects `NaN`/`+/-inf` |
| `WpQed_core` | `cfloat.mlw` `to_f32`/`to_f64` overflow threshold and `f32_to_f64`/`f64_to_f32` axioms derive `False` on `NaN`, `-0.0`, and overflow gap (`cfloat.mlw:58-67,90-93`; `bug_cfloat_mlw_conv_overflow_inconsistent`) | Soundness | `#164` | Uses exact IEEE-754 RNE threshold `max_real + 1/2 ulp` and Flocq `Bconv` |
| `WpQed_core` | `cfloat.mlw` `sign_f32`/`sign_f64` 2-constructor axioms derive `False` on `NaN` (`cfloat.mlw:28,170-183`; `bug_cfloat_mlw_sign_nan_false`) | Soundness | `#165` | Returns `option fsign` (`None` on `NaN`) |
| `WpQed_core` | `cfloat.mlw` `round_float`/`round_double` overflow to `+inf` under `RTZ`/`RTN`/`RTP` (`cfloat.mlw:76-80`; `bug_cfloat_mlw_round_rtz_overflow`) | Soundness | `#166` | Clamps directed rounding (`RTZ`/`RTN`/`RTP`) to finite `+/-FLT_MAX` |
| `WpQed_core` | `CodeSemantics` emits ill-typed Why3 float-to-int/real comparison on C boolean float expressions `if(x)`/`!x` (`wp/CodeSemantics.ml:153-158,195,382`; `bug_cfloat_bool_if_why3_error`) | Fatal crash (Why3) | `#167` | Evaluates float truthiness via IEEE `fneq x (+0.0)` (`-0.0 -> false`, `NaN -> true`) |
| `WpQed_core` | Qed `getmatrix` reverses 2D array indices passed to `MemLoader` `set_builtin_get` (`qed/term.ml:2066-2071`, `wp/MemLoader.ml:285-311`; `bug_memloader_2d_index_reversal`) | Soundness | `#168` | Preserves row-major index order `k1 * cols + k2` |
| `WpQed_core` | `MemLoader` `set_builtin_get` rewrites out-of-bounds accesses unconditionally, contradicting `Array_*_framed` (`wp/MemLoader.ml:93-117,303-317`; `bug_memloader_oob_vs_framed`) | Soundness | `#169` | Guards `MemLoader` projection with `0 <= k < n` |
| `WpQed_core` | `MemTyped.Chunk.rank` collides `M_int UInt128`/`SInt128` with `M_f32`/`M_f64` (ranks 9 and 10) (`wp/MemTyped.ml:120-150,193-205`; `bug_memtyped_chunk_rank_u128_f32`) | Soundness + Crash | `#170` | Assigns injective ranks `0..15` to all 16 chunk kinds |
| `WpQed_core` | `MemAddr.range` drops base offset on semi-infinite ranges and mixes half-open/closed `Vset` bounds (`wp/MemAddr.ml:375-417`; `bug_memaddr_range_drop_offset`) | Soundness | `#171` | Adds `a_offset p` to semi-infinite bounds with consistent interval semantics |
| `WpQed_core` | `MemVar.range_check` multiplies outer array dim into inner bounds, proving OOB `\valid(a[2]+(0..11))` (`wp/MemVar.ml:694-712`; `bug_memvar_2d_range_check`) | Soundness | `#172` | Passes multiplier `1` when recursing into sub-array bounds |
| `WpQed_core` | `MemVar.loc_compare` returns `p_true` on distinct variables under `<`, proving `&x < &y && &y < &x` (`wp/MemVar.ml:626-639`; `bug_memvar_loc_compare_lt`) | Soundness | `#173` | Returns `CmpUnknown` for `<`/`<=` across distinct variables |
| `WpQed_core` | `Typed+ref` applies `always_initialized` to `CREF` formals, proving `\false` from `!\initialized(p)` (`wp/MemVar.ml:541,899`, `wp/Cvalues.ml:175`; `bug_memvar_cref_always_initialized`) | Soundness | `#174` | Tracks explicit pointee initialization `sinit_p` for `CREF` variables |
| `WpQed_core` | `MemTyped.s_valid` for `OBJ` (`\object_pointer`) drops range length `n` (`wp/MemTyped.ml:1061-1084`; `bug_memtyped_obj_drops_len`) | Soundness | `#175` | Checks full range `[offset, offset + n)` against allocation |
| `WpQed_core` | `MemVar.valid_base` omits `const` check on non-global vars, contradicting `MemTyped` negative bases (`wp/MemVar.ml:745-755`; `bug_memvar_const_local_valid`) | Soundness | `#176` | Rejects writable validity on `const` variables for globals and locals |
| `WpQed_core` | `MemTyped` `Layout.fits` ignores struct tail padding and conflates `T1**` with `T2**` in default `Typed` (`wp/MemTyped.ml:662,755-903`; `bug_memtyped_layout_fits_padding_ptr`) | Soundness | `#177` | Checks exact byte offsets, sizes, chunks, and pointed-to types |
| `WpQed_core` | `Typed+cast` (`MemTyped.Unsafe`) silently aliases disjoint chunks, proving `x == 1` after `*(unsigned*)&x = 2` (`wp/MemTyped.ml:933-937`; `bug_memtyped_cast_type_pun`) | Soundness | `#178` | Requires same-chunk compatibility or byte-level reinterpretation |
| `WpQed_core` | `MemAddr.phi_int_of_addr` rewrites `int_of_addr(addr_of_int(a)) -> a` without pointer-width truncation (`wp/MemAddr.ml:293-300`; `bug_memaddr_int_of_addr_trunc`) | Soundness | `#179` | Truncates integer-to-pointer conversions modulo `2^ptr_bits` |
| `Eacsl_core` | `translate_terms.ml:125-128` / `floating_point.ml:123-130` emits float literals with `%.12g`, so `f != 0.1f` passes for `f == 0.1f` (`bug_float_literal_trunc`, Frama-C `35.0~~dev`) | Soundness | `#182` | Emits exact IEEE-754 float literals that round-trip identically |
| `Eacsl_core` | Segment runtime `eacsl_initialized` has no `size == 0` case, so `!\initialized(&x + (1 .. 0))` passes (`e_acsl_segment_observation_model.c:222-235`; `bug_initialized_empty_range`, `35.0~~dev`) | Soundness | `#183` | Returns true vacuously for empty ranges (`size == 0`) |
| `Eacsl_core` | Conditional-term branch values registered outside guard: NULL deref, OOB read, or uncompilable `\let` (`translate_terms.ml:829-850`; `bug_tif_register_unguarded`, `35.0~~dev`) | UB introduced by E-ACSL | `#184` | Registers branch values only inside the active branch guard |
| `Eacsl_core` | Range size in `\valid(p + (n1 .. n2))` passes C-typed upper bound as `mpz_t` (`memory_translate.ml:206-227`; `bug_range_size_stale_n2`, `35.0~~dev`) | UB introduced by E-ACSL | `#185` | Promotes range-bound operands consistently before GMP arithmetic |
| `Eacsl_core` | Quantifier guard compares GMP counter against C-typed bound near `LLONG_MAX` (`loops.ml:326-346`; `bug_quantif_guard_stale_bound`, `35.0~~dev`) | UB and crash | `#186` | Types quantifier loop counter and bound under a unified promoted kind |
| `Eacsl_core` | Arithmetic on `(real)` cast of integer hits `assert (is_integral ...)` (`translate_terms.ml:541-559`; `bug_real_cast_arith_crash`, `35.0~~dev`) | Crash | `#187` | Dispatches real-typed arithmetic without integral-only assertion |
| `Eacsl_core` | `Gmp.init_set` takes address of `unsigned long long` bit-field (`gmp.ml:100-112`; `bug_ull_bitfield_gmp_crash`, `35.0~~dev`) | Crash | `#188` | Copies bit-field value into a temporary before GMP initialization |
| `Eacsl_core` | `%` typed from `Ival.c_rem`, computing `INT_MIN % -1` in `int` (`interval.ml:340`; `bug_rem_int_min_overflow`, `35.0~~dev`) | UB introduced by E-ACSL | `#189` | Checks C99 6.5.5p6 overflow (`INT_MIN % -1`) and promotes to GMP |
| `Eacsl_core` | Misaligned `uint64_t` / `unsigned int` accesses to segment shadow memory (`e_acsl_segment_tracking.c:288-291,485,507`; `bug_runtime_shadow_misaligned`, `35.0~~dev`) | UB in runtime | `#190` | Uses alignment-safe byte/memcpy shadow accesses |
| `Eacsl_core` | `\exists i; lo <= i <= hi && A && B` drops conjunct `A` (`bound_variables.ml:578-604`; `bug_exists_conjunct_dropped`, `35.0~~dev`) | Soundness | `#191` | Preserves all existential conjuncts alongside extracted bounds |
| `Cil_core` | `Cil.constFold` under `-constfold` folds `INT_MAX + 1`, `INT_MIN / -1`, `INT_MIN % -1`, `1 << 31` to wrapped constants, erasing 6 Eva alarms (`cil.ml:3690-3693,3847-3893`; `bug_constfold_overflow_wrap`, `35.0~~dev`) | Soundness | `#199` | Keeps undefined operations unfolded (`None`) |
| `Cil_core` | `Cil.constFold` absorbing rules `0 * e`, `0 << e`, `0 & e` drop operands with undefined behavior (`cil.ml:3854-3861,3881-3907`; `bug_constfold_absorb_ub`, `35.0~~dev`) | Soundness | `#200` | Absorbs only operands proved free of undefined behavior |
| `Cil_core` | `Cil.constFold` folds `(float)` of 64-bit integers through `double`, e.g. `(float)(2^54 + 2^30 + 1)` (`cil.ml:3766-3773`; `bug_constfold_int_to_float_double_round`, `35.0~~dev`) | Soundness | `#201` | Rounds once to `binary32` (CompCert `Float32.of_long`) |
| `Cil_core` | Hexadecimal `f` literals rounded to `double` then `float`: `0x1.0000010000000000000001p0f` gives `1.0` (`typed_float.ml:424-437`, `cabs2cil.ml:5756-5760`; `bug_hexfloat_single_double_round`, `35.0~~dev`) | Soundness | `#202` | Rounds the exact literal once to `binary32` (`1.0000001`) |
| `Cil_core` | `substitute_const_globals` replaces non-constant and out-of-bounds indexed reads of `const` arrays by `0` (`substitute_const_globals.ml:15-22,66-95`; `bug_const_subst_zero_fallback`, `35.0~~dev`) | Soundness | `#203` | Substitutes only in-bounds constant indices |
| `Cil_core` | `substitute_const_globals` folds reads of `const volatile` globals to their initializer (`substitute_const_globals.ml:45-58`; `bug_const_subst_volatile`, `35.0~~dev`) | Soundness | `#204` | Never substitutes `volatile` objects |
| `Cil_core` | `{ .b[1] = 5, .b = { 7 } }` keeps stale `b[1] == 5` (gcc/clang: `0`) (`cabs2cil.ml:8200-8222,8262-8278,2810-2928`; `bug_desig_brace_reinit_stale`, `35.0~~dev`) | Soundness | `#205` | Re-initializes the whole subobject (C99 6.7.8p19) |
| `Cil_core` | Union initializer with two designators aborts with "Can initialize only one field for union" (`cabs2cil.ml:3084-3105`; `bug_union_multi_designator_rejected`, `35.0~~dev`) | Valid C99 rejected | `#206` | Last designator wins (C99 6.7.8p19) |
| `Cil_core` | `sizeof(int[f()])` aborts with "Call to f in constant." (`cabs2cil.ml:7062-7071`; `bug_sizeof_vla_call_rejected`, `35.0~~dev`) | Valid C99 rejected | `#207` | Evaluates the VLA size at run time (C99 6.5.3.4p2) |
| `Cil_core` | `enum { E = !1 || 0 };` aborts with "Constant expression tmp has effects" (`cabs2cil.ml:7676-7691,7701-7709,5383-5388`; `bug_constexpr_lnot_logic_rejected`, `35.0~~dev`) | Valid C99 rejected | `#208` | Folds the integer constant expression to `0` |
| `Cil_core` | `packed` structs with zero-width or byte-spanning bit-fields get sizes and offsets that differ from gcc and clang (`cil.ml:3244-3248,3352-3376`; `bug_packed_zero_width_bitfield_layout`, `35.0~~dev`) | Soundness | `#209` | Matches the gcc/clang layout on `x86_64` and `x86_32` |
| `Cil_core` | `-keep-logical-operators -constfold`: `((y * 0 + 5) && 7) & 3` evaluates to `3`, not `1` (`cil.ml:2443-2466,3741-3749,3940-3949`; `bug_constfold_logical_unnormalized`, `35.0~~dev`) | Soundness | `#210` | Normalizes `&&` / `||` results to `0` / `1` |
| `Cil_core` | `Cil.constFold` folds an integer cast to `_Bool` by 8-bit truncation, `(int)(_Bool)256` to `0` (API level; `cil.ml:3737-3750,2443-2466`, `35.0~~dev`) | Soundness | `#211` | Converts to `_Bool` by comparison with `0` (C99 6.3.1.2) |
| `Rte_core` | `float_to_int` alarm dropped when the destination is a typedef of an integer type, e.g. `(int32_t)d` (`plugins/rte/src/rte.ml:357-359`; `bug_f2i_typedef_dst`, `35.0~~dev`) | Soundness | `#192` | Unrolls the destination type before the integer test |
| `Rte_core` | `float_to_int` alarm dropped on a cast to an enum type, `(enum E)d` (`plugins/rte/src/visit.ml:318-343`; `bug_f2i_enum_dst`, `35.0~~dev`) | Soundness | `#193` | Treats enum destinations as their integer kind |
| `Rte_core` | `Alarms.create_predicate` reads float arithmetic in the `float_to_int` bound on reals, so WP proves `(int)(a + 64.0f)` safe for `a = 2147483520.0f` (`alarms.ml:591-606`; `bug_f2i_real_arith_pred`, `35.0~~dev`) | Soundness | `#194` | Bounds the rounded IEEE value (C99 6.3.1.4p1) |
| `Rte_core` | `a[i]` on a zero-length array variable gets only `0 <= i`, no `\valid_read` fallback (`plugins/rte/src/rte.ml:24-53`; `bug_zero_length_var_unguarded`, `35.0~~dev`) | Soundness | `#195` | Emits the validity alarm when the index bound is empty |
| `Rte_core` | Constant left shift tested with `>=` instead of `>`: `INT_MAX << 0` reported as a guaranteed RTE (`plugins/rte/src/rte.ml:309-314`; `bug_shift_trivial_false_invalid`, `35.0~~dev`) | Precision | `#196` | Tags invalid only when the result exceeds the maximum |
| `Rte_core` | `1LL << 0x7fffffffffffffffLL` raises an uncaught `Z.Overflow` in the trivial-alarm test (`plugins/rte/src/rte.ml:309-314`, `src/lib/zarith/z.ml:43`; `bug_shift_trivial_zoverflow_crash`, `35.0~~dev`) | Crash | `#197` | Decides the constant test without materializing `2^r` |
| `EvaGlue_core` | `Equality_domain.coop_eval` returns `Alarmset.none`, so `cvalue,equality` erases cvalue's dangling-pointer alarms after `free()` or scope exit, or silently cuts the path when the alarm is invalid (`equality_domain.ml:229-246`, `domain_product.ml:59-60`; `bug_eq_free`, `bug_eq_scope`, `bug_59_free_dangling`, `bug_eq_inconsistent_bottom`, `bug_precision3`, `35.0~~dev`) | Soundness | `#198` | Returns `Alarmset.all`, keeping the narrowed value; shipped as a drop-in fix validated on all 73 unified cases |
| `EvaGlue_core` | `-eva-precision` overrides an option the user set explicitly in a later `-then` step when it equals the previous precision value (`parameters.ml:1369-1392`; `bug_precision_then_override`, `35.0~~dev`) | Functional | `#216` | Never overrides an explicitly set option |
| `EvaGlue_core` | The `Invalid_shift` LHS alarm message always says "left shift", also for right shifts under `-warn-right-shift-negative` (`alarmset.ml:296-297`; `bug_shift_lhs_message_direction`, `35.0~~dev`) | Functional | `#217` | Names the shift direction of the operator |
| `EvaGlue_core` | `-eva-equality-through-calls-function` help refers to the unknown option `-eva-equality-call` (`parameters.ml:210-211`; `bug_help_unknown_option`, `35.0~~dev`) | Functional | `#218` | Help texts reference only existing options |
| `KernelSpec_core` | `Property_status` caches statuses computed under a dependency-cycle assumption, so a WP assertion failing on iteration 2 reads `Valid` depending on query order (`property_status.ml:1052-1059,1125-1135`; `cycle_memo_order`, `35.0~~dev`) | Soundness | `#212` | Consolidation is a function of the status database alone and sound (`consolidation_sound`); a dependency cycle never yields `Valid` |
| `KernelSpec_core` | `-report-classify` maps `Invalid_under_hyp` to `PENDING`, dropping an assertion Eva proves invalid (`plugins/report/src/classify.ml:381-390,446`; `classify_invalid_under_hyp`, `35.0~~dev`) | Soundness | `#213` | Classification is sound (`classify_sound`): no property proved invalid is dropped |
| `KernelSpec_core` | `Statuses_by_call` precondition proxy ignores calls through function pointers, so a callee `requires` reads `Valid` under WP while `fp(-1)` violates it (`statuses_by_call.ml:106-124`; `callsite_fptr_proxy`, `35.0~~dev`) | Soundness | `#214` | A callee `requires` is `Valid` only if valid or dead at every call site, indirect calls included |
| `KernelSpec_core` | A hypothesis-free `False_and_reachable` status is consolidated `Invalid_but_dead` next to a `True`-under-unknown-hypothesis emitter (API level; `property_status.ml:1002-1024`; `false_reachable_dead`, `35.0~~dev`) | Soundness | `#215` | A reachable `False` emission is never hidden as dead |
| `KernelSpec_core` | `Ghost_accesses` accepts ghost calls to compiler builtins (and ghost inline asm) that write non-ghost memory; WP proves facts the erased program violates (`ghost_accesses.ml:64-81,155-211`; `ghost_builtin_write`, `35.0~~dev`) | Soundness | `#222` | Rejects ghost builtin and asm writes to non-ghost memory |
| `KernelSpec_core` | `Ghost_cfg` skips ghost functions, so a non-terminating ghost call makes the following real code dead for Eva while the erased program crashes (`ghost_cfg.ml:157`; `ghost_nonterm_call`, `35.0~~dev`) | Soundness | `#223` | Accepted ghost code terminates within a static fuel bound |
| `KernelSpec_core` | Reduc translates a possibly-NaN float value to `assert \false` marked `Valid` (`value2acsl.ml:53-62`, `misc.ml:31`; `reduc_nan_false`, `35.0~~dev`) | Soundness | `#224` | Emits a predicate every concrete value satisfies, NaN included |
| `KernelSpec_core` | Reduc prints float bounds with `%.12g` rounded to nearest (inward), so WP proves false checks and discharges a real division-by-zero alarm (`value2acsl.ml:25`, `logic_const.ml:181-184`; `reduc_float_bound_inward`, `35.0~~dev`) | Soundness | `#225` | Compares floats by their exact rational value (Flocq `B2R`) |
| `KernelSpec_core` | Reduc encodes Eva congruences as `t % m == r` with truncated `%`, excluding negative values of the class (`value2acsl.ml:43-51`; `reduc_congruence_negative`, `35.0~~dev`) | Soundness | `#226` | Every value of the congruence class, negative ones included, satisfies the predicate (`value2acsl_sound`) |
| `WpVc_core` | `CfgCalculus.use_assigns` havocs behavior-guarded `loop assigns` and asm `assigns` as an unconditional frame (`cfgCalculus.ml:153-160,292,359`; `bug_guarded_assigns_havoc`, `35.0~~dev`) | Soundness | `#219` | `frame_fixed` havocs the locations of every behavior whose guard holds (standalone frame abstraction, not linked to the `wp` fixpoint) |
| `WpVc_core` | An indirect call without a `calls` clause leaves `CfgInfos.calls` empty, so `exits` goals are discharged as unreachable (`cfgInfos.ml:142-165,494-502`; `bug_indirect_call_dead_exit`, `35.0~~dev`) | Soundness | `#220` | `dead_exit_fixed` never discharges `exits` goals of an unresolved indirect call (standalone abstraction) |
| `WpVc_core` | A `switch` case value `>= 2^63` raises an uncaught `Z.Overflow` in `CfgWP.cc_case_values` (`cfgWP.ml:925-931`; `bug_switch_case_int64_crash`, `35.0~~dev`) | Crash | `#221` | Case-value computation is total on every 64-bit case value (no exception) |
| `WpVc_core` | `Wp.filter` maps a `Conditions` `Branch` condition to `true`, dropping the else path (`Filtering.ml:315-325`, `Conditions.ml:702`; `bug_filter_branch_condition`, `35.0~~dev`) | Soundness | `#227` | Sound filtering (`tac_filter_sound`) |
| `WpVc_core` | A recursive logic function permuting its labels yields an ill-typed Why3 application (`LogicCompiler.ml:610-626`; `bug_rec_logic_label_permutation`, `35.0~~dev`) | Crash | `#228` | Label signature closed under label permutations, so recursive applications keep their arity |
| `WpVc_core` | `Wp.overflow` lower case maps `v < min` with truncated `mod`, out of the type range (`TacOverflow.ml:30-41`; `bug_tac_overflow_lower`, `35.0~~dev`) | Soundness | `#229` | Sound overflow tactical (`tac_overflow_sound`) |
| `WpVc_core` | `Wp.congruence` division rules are off by one and drop quotients (`TacCongruence.ml:72-124`; `bug_tac_congruence_div`, `35.0~~dev`) | Soundness | `#230` | Sound congruence rules for division (`tac_congruence_sound`) |
| `WpVc_core` | `Wp.compute` raises `Split(c,a,b)` but matches `Split(a,b,c)`, swapping condition and branches (`TacCompute.ml:22,42-47`; `bug_tac_compute_if_split`, `35.0~~dev`) | Soundness | `#231` | Splits on the condition with the branches in place |
| `WpVc_core` | `Wp.split` on a goal `xor` / `!=` of predicates produces only `x -> not y` and `y -> not x`, missing the `x \/ y` subgoal (`TacSplit.ml:277-278`; `bug_tac_split_xor`, `35.0~~dev`) | Soundness | `#232` | Subgoals together imply the goal |
| `WpVc_core` | `WpTac.s_cnf_xor` emits the same clause twice, dropping `~p \/ ~q` (`WpTac.ml:109`; `bug_tac_cnf_xor`, `35.0~~dev`) | Soundness | `#233` | CNF / DNF are equivalent to the input |
| `WpVc_core` | `Wp.separated` case split omits the empty-range case and uses `not (L /\ R)` for overlap (`TacHavoc.ml:60-76`; `bug_tac_separated_empty`, `35.0~~dev`) | Soundness | `#234` | Sound separation case split (`tac_separated_sound`) |
| `WpVc_core` | `Wp.lemma` accepts the goal's own lemma (and later lemmas) as hypothesis, so a false lemma is "Completely validated" (`TacLemma.ml:71`; `bug_tac_lemma_circular`, `35.0~~dev`) | Soundness | `#235` | Only lemmas declared before the goal may be used |
| `EacslExt_core` | `contract_partial_count_behaviors` loops `i < 2` instead of `result < 2`, ignoring behaviors past index 1 in partial `complete`/`disjoint` clauses (`e_acsl_contract.c:103-114`; `bug_contract_partial_count`, `35.0~~dev`) | Soundness | `#254` | Counts active behaviors saturating at 2 (`partial_count_sound`) |
| `EacslExt_core` | `at_data_for_pots` hashes predicates structurally (`PredicateStructEq`), shadowing earlier `\old(P)` and falling back to post-state evaluation (`labels.ml:51,307`, `analyses_datatype.ml:60`; `bug_at_pred_struct_eq`, `35.0~~dev`) | Soundness | `#255` | Keys `\at`/`\old` entries by unique occurrence ID (`at_eval_verified_exact`) |
| `EacslExt_core` | `labels.ml` builds `lscope` with `fold_right` while `quantif.ml` uses `fold_left`, transposing multi-variable `\at` flat-array strides (`labels.ml:452`, `quantif.ml:90`; `bug_at_multivar_transpose`, `35.0~~dev`) | Soundness | `#256` | Uses consistent row-major indexing for writes and reads (`at_flat_index_roundtrip`) |
| `EacslExt_core` | `Env.global_mp_tbl` memoizes GMP `\old(t)` structurally across two statement contracts, reusing the first contract's stale value (`translate_ats.ml:275`, `env.ml:225,276`; `bug_at_gmp_memo_stale`, `35.0~~dev`) | Soundness | `#257` | Allocates fresh per-occurrence GMP `\old` storage (`gmp_old_verified_exact`) |
| `EacslExt_core` | `Exit_points` maps `continue` inside `switch` inside `loop` to `Switch` instead of `Loop`, leaking loop locals so dangling pointers stay `\valid` (`exit_points.ml:138-152`; `bug_continue_switch_leak`, `35.0~~dev`) | Soundness | `#258` | Unwinds enclosing `switch` frames to the innermost loop (`continue_deletes_loop_locals`) |
| `EacslExt_core` | `Injector` emits `__e_acsl_full_init(&lv)` before `Call` (`lv = foo(&lv)`), so callee `requires \initialized(p)` falsely passes (`injector.ml:209-216`; `bug_call_full_init_before`, `35.0~~dev`) | Soundness | `#259` | Marks `lv` initialized only after the call returns (`call_init_verified_sound`) |
| `EacslExt_core` | `Gen_functions.memo` keys compiled logic functions on C types only, ignoring `params_ival` and silently wrapping `p(UINT_MAX)` (`logic_functions.ml:306-344`; `bug_logic_fn_memo_ival`, `35.0~~dev`) | Soundness | `#260` | Includes parameter intervals in memoization keys (`logic_fn_memo_verified_sound`) |
| `EacslExt_core` | `Inductive.Constructor.mk_var_subst` unsoundly inverts integer division (`k / c -> formal * c`) in `Complete` mode with zero warnings (`inductive.ml:278-299`; `bug_inductive_div_invert`, `35.0~~dev`) | Soundness | `#261` | Inverts only injective operations in `Complete` mode (`mode_invert_complete_verified_sound`) |
| `EacslExt_core` | `Inductive` `flush_conds` evaluates constructor hypotheses before conclusion pattern equations, causing spurious division-by-zero RTE on valid `!P(0, 2)` (`inductive.ml:508-517`; `bug_inductive_hyp_order`, `35.0~~dev`) | Functional (False RTE) | `#262` | Evaluates conclusion pattern equations before hypotheses (`eval_ctor_verified_nonmatching_tag_safe`) |
| `EacslExt_core` | `Logic_normalizer.preprocessor` skips `vannotation`, leaving `\numof` inside global logic functions unnormalized and triggering `Assert_failure` (`logic_normalizer.ml:295`, `translate_terms.ml:815`; `bug_logic_norm_skip_fun`, `35.0~~dev`) | Crash | `#263` | Normalizes both code annotations and global logic function bodies (`normalize_prog_verified_eliminates_numof`) |
| `EacslExt_core` | `Logic_array.comparison_to_exp` passes raw C `int`s to `__gmpz_cmp` under `-e-acsl-O-gmp-only`, causing `SIGSEGV` (`logic_array.ml:178-186`, `typing.ml:54,81`; `bug_logic_array_gmp_only`, `35.0~~dev`) | UB introduced by E-ACSL | `#264` | Matches comparison operator and operand types (`array_cmp_plan_verified_safe`) |
| `EacslExt_core` | `Interlang.Optimisation` strips `Coerce` casts via `under_coerce`, turning `(1 ? -1 : 3000000000L) == 4294967295U` into `true` (`interlang.ml:68-71,284-309`; `bug_interlang_strip_coerce`, `35.0~~dev`) | Soundness | `#265` | Preserves `Coerce` types across constant folding (`il_opt_verified_preserves_eq`) |
| `EacslExt_core` | `Memory_tracking.Compute.get` memoizes before fixpoint, dropping tracked pointer parameters across recursion (`memory_tracking.ml:767-790`; `bug_mtracking_rec_memo`, `35.0~~dev`) | Soundness | `#266` | Iterates backward relevance to fixpoint (`mtrack_rec_verified_tracks_all_three`) |
| `EacslExt_core` | `Memory_tracking` skips function contracts on `main` because its wrapper is named `"main"` rather than `"__gen_e_acsl_*"` (`memory_tracking.ml:539`, `prepare_ast.ml:679-691`; `bug_mtracking_main_contract`, `35.0~~dev`) | Soundness | `#267` | Seeds contract annotations for every function with a contract (`mtrack_seed_contract_verified_sound`) |
| `EacslExt_core` | `Global_observer` passes value (`Cil.evar vi`) instead of address (`&vi`) to `__e_acsl_mark_readonly` for `const` globals (`global_observer.ml:121-137`; `bug_global_const_mark_ro`, `35.0~~dev`) | Soundness / Crash | `#268` | Passes `&vi` to `__e_acsl_mark_readonly` (`global_mark_ro_verified_is_addr`) |
| `EacslExt_core` | `Rte_analysis.add_array_comparison` returns `SkipChildren` and strips `Out_of_bounds`, dropping nested RTE guards (`a[1 / d] == b` hits `SIGILL`) (`rte_analysis.ml:545-559,834-839`; `bug_rte_array_cmp_skip`, `35.0~~dev`) | UB introduced by E-ACSL | `#269` | Retains nested RTE guards so `d == 0` aborts cleanly (`rte_array_cmp_verified_no_ub`) |
| `EacslExt_core` | `Temporal.assign` passes `rhs` instead of `base` for `AddrOf`/`StartOf`, failing valid `\valid(end - 1)` from one-past-the-end `a + 4` (`temporal.ml:135-139`; `bug_temporal_one_past_end`, `35.0~~dev`) | Soundness | `#270` | Records `origin_timestamp(base)` so `end - 1` stays temporally valid (`temporal_one_past_end_valid`) |
| `EacslExt_core` | LIFO `post_stmts` runs `temporal_store_nblock` before `store_block` on VLAs, failing valid `\valid(&a[0])` under `--temporal` (`env.ml:397,515`, `injector.ml:135`; `bug_temporal_lifo_vla`, `35.0~~dev`) | Soundness | `#271` | Executes `store_block` before `temporal_store_nblock` (`temporal_vla_init_verified_sound`) |
| `EacslExt_core` | `Temporal` treats function-pointer calls as fresh allocations (`alloc = true`), laundering dangling pointers into temporally `\valid` (`temporal.ml:325,336`, `functions.ml:16-23`; `bug_temporal_fp_launder`, `35.0~~dev`) | Soundness | `#272` | Propagates saved return referent timestamp (`temporal_fp_call_verified_preserves_dangling`) |
| `EacslExt_core` | Segment model `eacsl_freeable` unconditionally returns `1` for safe locations (`stdout`), failing valid `!\freeable(f)` (`e_acsl_segment_observation_model.c:128-136`; `bug_freeable_safeloc`, `35.0~~dev`) | Soundness | `#273` | Returns `safeloc->freeable` (`bt_freeable_verified_stdout_false`) |
| `EacslExt_core` | Patricia-trie `pt_lookup` never assigns `res = tmp->leaf` on hit, returning uninitialized pointer and failing `\freeable(p)` under `-m bittree -O2` (`e_acsl_patricia_trie.c:423-464`; `bug_patricia_lookup_uninit`, `35.0~~dev`) | Soundness / UB in runtime | `#274` | Returns `Some b` on exact key match (`pt_lookup_insert_hit`) |
| `EacslExt_core` | Bittree `eacsl_initialized` omits block-length bounds check, silently passing out-of-bounds `\initialized(p + (0..255))` on 4-byte `calloc` (`e_acsl_bittree_observation_model.c:176-202`; `bug_bittree_init_no_bounds`, `35.0~~dev`) | Soundness | `#275` | Enforces `sz <= bt_size - offset` before reading initialization bits (`bt_initialized_oob_false`) |
| `EacslExt_core` | Bittree `eacsl_memory_init` never calls `collect_safe_locations()`, falsely rejecting valid `\valid(stdout)` (`e_acsl_bittree_observation_model.c:581-593`; `bug_bittree_safeloc_missing`, `35.0~~dev`) | Soundness | `#276` | Registers standard safe locations at init (`bt_memory_init_verified_stdout_valid`) |
| `EacslExt_core` | Shared `eacsl_object_pointer` omits `NULL` check and calls `eacsl_valid` instead of `eacsl_valid_read`, rejecting `\null` and string literals (`e_acsl_observation_model.c:103-107`; `bug_object_pointer_spec`, `35.0~~dev`) | Soundness | `#277` | Accepts `\null` and readable/one-past-end pointers per ACSL 2.7.1 (`object_pointer_verified_null`, `object_pointer_verified_readonly`) |
| `EacslExt_core` | `memcpy`/`memmove` instrumentation unconditionally marks destination initialized even when source fields are uninitialized (`libc.ml:343-347`, `e_acsl_string.c:226,248`; `bug_libc_memcpy_init`, `35.0~~dev`) | Soundness | `#278` | Copies per-byte initialization shadow bits from source to destination (`libc_memcpy_init_verified_exact`) |
| `EacslExt_core` | Default `libc.ml` calls `__e_acsl_builtin_strlen(src)` before `strncat(dest, src, n)`, falsely aborting valid C99 non-NUL-terminated `src` (`libc.ml:283-301`; `bug_libc_strncat_non_nul`, `35.0~~dev`) | Functional (False Abort) | `#279` | Bounds `src` scan by `n` per C99 7.21.3.2 (`libc_strncat_verified_non_nul_exact_len`) |
| `EacslExt_core` | `e_acsl_stdio` `fetch_format_argno` returns early on `'0'` flag leaving `dir->arg.index == 0`, silently missing format-string type mismatches on `%04d` (`e_acsl_stdio.c:283-304`; `bug_stdio_zero_flag_argno`, `35.0~~dev`) | Soundness | `#280` | Assigns `arg.index = ind` for `'0'`-flagged directives (`stdio_argno_verified_exact`) |
| `EacslExt_core` | `eacsl_builtin_memcmp` rejects overlapping or identical buffers with copy-pasted `"memcpy: overlapping memory areas"` abort (`e_acsl_string.c:237-242`; `bug_string_memcmp_overlap`, `35.0~~dev`) | Functional (False Abort) | `#281` | Permits overlapping and identical buffers in read-only `memcmp` (`string_memcmp_verified_allows_identical`) |
| `WpRegionWhy3_core` | `membytes` `memcpy` passes an end index where a length is expected (`to_seq src.offset size`), so `assigns` havocs at a non-zero offset copy nothing under `-wp-model bytes` (`membytes_le.mlw` / `membytes_be.mlw`; `bug_membytes_memcpy_length`, `35.0~~dev`) | Soundness | `#282` | Copies `len` bytes starting at `src.offset` (`memcpy_fixed_spec`) |
| `WpRegionWhy3_core` | Region `included`/`separated` prunes the parent walk in the wrong depth direction, separating `&s.a` from `s.a` under `-wp-model region` (`plugins/region/src`; `bug_region_field_included`, `35.0~~dev`) | Soundness | `#283` | Walks parent chain in the sound depth direction (`included_fixed_spec`) |
| `WpRegionWhy3_core` | Region gives formal pointer parameters fresh disjoint regions with no hypothesis or call-site check, proving `\separated(p, q)` for `f(&x, &x)` (`plugins/region/src`; `bug_region_formals_separated`, `35.0~~dev`) | Soundness | `#284` | Does not assume formal pointer parameters are disjoint without a hypothesis (`region_fixed_sound`) |
| `WpRegionWhy3_core` | Region never processes global initializers, leaving `int *g = &x` unlinked from `x` (`plugins/region/src`; `bug_region_global_init`, `35.0~~dev`) | Soundness | `#285` | Processes global pointer initializers into the points-to graph (`region_fixed_sound`) |
| `WpRegionWhy3_core` | Region gives a pointer laundered through `uintptr_t` a fresh region because integer values carry no region (`plugins/region/src`; `bug_region_uintptr_roundtrip`, `35.0~~dev`) | Soundness | `#286` | Conservatively aliases integer-to-pointer round-trips (`region_fixed_sound`) |
| `WpRegionWhy3_core` | Region does not propagate points-to through byte-wise copies (`annot.ml:107` skips arithmetic assigns), keeping the old region after byte copy (`plugins/region/src`; `bug_region_bytecopy_pointer`, `35.0~~dev`) | Soundness | `#287` | Propagates points-to relations across byte-wise copies (`SByteCopy`, `exec_sound`) |
| `WpRegionWhy3_core` | WP (`Typed` and `region`) proves `x == 1` after a call whose contract assigns `*gp` with `gp` set by `assigns gp \from \nothing` (`plugins/wp/src`; `bug_wp_from_nothing`, `35.0~~dev`) | Soundness | `#288` | Conservatively accounts for callee pointer modifications (`region_fixed_sound`) |
| `WpRegionWhy3_core` | WP Eva memory model (`MemVal.ml`, `-wp-model eva`) turns Eva may-facts into must-facts (`separated` uses `&&` at `:637` and inclusive `[a, a+n]` at `:621`, `initialized = p_true` at `:641`, `Base.Invalid -> {0}` at `:540`; `bug_memval_may_must`, `35.0~~dev`) | Soundness | `#289` | Sound `MemVal` separation, exclusive range bounds, initialization, and invalid-base handling |
| `WpRegionWhy3_core` | Region crashes with uncaught exceptions on integer-to-pointer stores, flexible array members, and incomplete extern arrays (`plugins/region/src`; `bug_region_crashes`, `35.0~~dev`) | Crash | `#290` | Total region analysis without uncaught exceptions |
| `WpRegionWhy3_core` | WP `-wp-model zeroalias` crashes on any pointer indexing `p[0]` (`object_of_array_elem` called on non-array; `bug_zeroalias_array_crash`, `35.0~~dev`) | Crash | `#291` | Total pointer-indexing model in `MemZeroAlias` |
| `WpRegionWhy3_core` | Alias crashes on mixed-arity indirect calls (`abstract_state.ml:821`), array-to-struct casts (`:46`), and constant-address stores (`:459`; `bug_alias_crashes`, `35.0~~dev`) | Crash | `#292` | Total alias transfer without assertion failures |
| `WpRegionWhy3_core` | Alias drops aggregate assignments (`s2 = s1`, `struct S s2 = s1`), ignoring non-pointer-typed right-hand sides (`plugins/alias/src`; `bug_alias_struct_copy`, `35.0~~dev`) | Soundness | `#293` | Copies field points-to edges on aggregate assignments (`alias_fixed_sound`) |
| `WpRegionWhy3_core` | Alias gives each union member its own field vertex, missing `u.p` from the may-alias set of `u.q` (`plugins/alias/src`; `bug_alias_union_fields`, `35.0~~dev`) | Soundness | `#294` | Maps union members to shared byte-offset vertices (`vertex_of_lval_fixed_spec`) |
| `WpRegionWhy3_core` | Alias loses a global's identity through a function summary returning `&g` (`plugins/alias/src`; `bug_alias_global_summary`, `35.0~~dev`) | Soundness | `#295` | Preserves global vertex identity during summary instantiation (`inst_fixed_preserves_alias`) |
| `WpRegionWhy3_core` | Alias loop fixpoint test (`is_included`) compares only first-level edges, losing depth-2 joins inside loops (`plugins/alias/src`; `bug_alias_loop_fixpoint`, `35.0~~dev`) | Soundness | `#296` | Checks full-depth graph inclusion in loop fixpoints (`incl_fixed_spec`) |
| `WpRegionWhy3_core` | Alias splits a struct and its first member reached through `(struct I*)&o`, missing the alias between `pi->g` and `o.in.g` (`plugins/alias/src`; `bug_alias_first_member_cast`, `35.0~~dev`) | Soundness | `#297` | Resolves struct/first-member casts to the same offset vertex (`vertex_of_lval_fixed_spec`) |
| `AcslTyping_core` | `Logic_utils.numeric_coerce` strips `(double)0.1` to the exact real `0.1`, letting WP prove a reachable division by zero (`logic_utils.ml`; `bug_numeric_coerce_inexact_literal`, `35.0~~dev`) | Soundness | `#236` | Preserves exact IEEE-754 float value on coercion (`numeric_coerce_preserves`) |
| `AcslTyping_core` | `Logic_const.pxor` simplifies `\true ^^ q` to `\true` instead of `\!q`, letting WP prove false assertions and Eva cut reachable code (`logic_const.ml`; `bug_pxor_true`, `35.0~~dev`) | Soundness | `#237` | Simplifies `\true ^^ q` to `\!q` (`pxor_sound`) |
| `AcslTyping_core` | `Logic_utils.constFoldTermToInt` folds `/` and `%` with Euclidean division (`-7/2 -> -4`) and raises uncaught `Division_by_zero` on Eva `loop unroll` (`logic_utils.ml`; `bug_constfold_div_mod_euclid`, `35.0~~dev`) | Crash / Precision | `#238` | Uses C truncated division and returns `None` on zero divisor (`fold_sound`) |
| `AcslTyping_core` | `Logic_utils.is_same_behavior` ignores `b_allocation`, silently dropping `frees`/`allocates` clauses on contract merge (`logic_utils.ml`; `bug_same_behavior_allocation`, `35.0~~dev`) | Functional | `#239` | Compares and preserves `allocation` clauses when merging behaviors (`merge_complete`) |
| `AcslTyping_core` | `Logic_utils.numeric_coerce` erases the logic cast `(_Bool)2`, letting WP prove `(_Bool)2 == 2` (`logic_utils.ml`; `bug_numeric_coerce_bool_cast`, `35.0~~dev`) | Soundness | `#240` | Preserves `_Bool` normalization (`cast_bool_is_ne_zero`) |
| `AcslTyping_core` | `Logic_typing` inductive positivity check accepts non-positive definitions in `if`-conditions, `xor` operands, and conclusion-level `if` (`logic_typing.ml`; `bug_inductive_positivity_ite_xor`, `35.0~~dev`) | Functional | `#241` | Enforces strict positivity across all connectives (`check_def_monotone`, `check_def_has_lfp`) |
| `AcslTyping_core` | `Logic_typing` accepts pointer subtraction `p - q` between incompatible pointee types with a silent cast (`logic_typing.ml`; `bug_ptr_minus_incompatible`, `35.0~~dev`) | Functional | `#242` | Requires compatible pointee types for pointer subtraction (`type_ptr_sub_compatible`) |
| `AcslTyping_core` | `Logic_typing.partial_unif` has no occurs check, so unifying `_A` with `\list<_A>` (`\let x = \Nil; x == [| x |]`) hangs the typer with unbounded memory growth (`logic_typing.ml`; `bug_unify_occurs_check`, `35.0~~dev`) | Non-termination hang | `#298` | Rejects cyclic bindings via occurs check (`occurs_no_unifier`, `unify_sound`) |
| `CilTransform_core` | `cabs2cil` lowers `x = c ? e2 : e3` by converting each branch directly to the LHS type, dropping the conditional's `tresult` conversion (`cabs2cil.ml:6214`; `bug_cond_assign_tresult`, `35.0~~dev`) | Soundness | `#243` | Applies the full pending conversion chain including `tresult` (`low_sound`, `asg_sound`) |
| `CilTransform_core` | `allow_return_collapse` treats `_Bool` as `unsigned char`, collapsing call-result conversion and storing non-`0`/`1` values into `_Bool` (`cabs2cil.ml:3366-3378`; `bug_bool_call_collapse`, `35.0~~dev`) | Soundness | `#244` | Collapses only identity conversions, excluding `_Bool` vs `unsigned char` (`collapse_ok_sound`) |
| `CilTransform_core` | `-simplify-cfg` dispatches `default` before later `case`s when `default` is not last in a `switch` (`cfg.ml:547-551`; `bug_simplify_cfg_default`, `35.0~~dev`) | Soundness | `#245` | Dispatches `default` only when no `case` matches per C99 6.8.4.2 (`dispatch_sound`) |
| `CilTransform_core` | `-ulevel N` leaves `\at(e, LoopEntry)` unchanged in the residual loop instead of rebinding it (`unfold_loops.ml:259-272`; `bug_ulevel_residual_loopentry`, `35.0~~dev`) | Soundness | `#246` | Rebinds `LoopEntry` in the residual loop (`unroll_annot_loopentry_sound`) |
| `CilTransform_core` | `-inline-calls` keeps `\at(e, Pre)` in callee annotations bound to the caller's `Pre` instead of the call site (`inline.ml:56-158`; `bug_inline_pre_label`, `35.0~~dev`) | Soundness | `#247` | Rebinds callee `Pre` labels to the inlined call-site entry (`inline_pre_sound`) |
| `CilTransform_core` | `contract_special_float` replaces a removed NaN behavior with an unsound negated `requires` (`contract_special_float.ml`; `bug_special_float_negated_requires`, `35.0~~dev`) | Soundness | `#248` | Preserves two-sided precondition equivalence without vacuous clauses (`sf_fixed_sound`) |
| `CilTransform_core` | `contract_special_float` merge replaces the default `assigns` instead of intersecting it (`contract_special_float.ml`; `bug_special_float_merge_assigns`, `35.0~~dev`) | Soundness | `#249` | Intersects `assigns` when merging remaining behaviors (`sf_fixed_sound`) |
| `CilTransform_core` | `-ulevel N` keeps `loop invariant` only on the residual loop, omitting invariant checks on unrolled iterations (`unfold_loops.ml:603-609`; `bug_ulevel_invariant_residual_only`, `35.0~~dev`) | Soundness | `#250` | Establishes invariants at every unrolled head and on the residual loop (`invariant_sound`) |
| `CilTransform_core` | `-ulevel` copies locals as `vname_unfold_k` without a freshness check, causing variable name capture in printed code (`unfold_loops.ml:87-100`; `bug_ulevel_copy_name_capture`, `35.0~~dev`) | Printed code | `#251` | Generates fresh non-capturing local names (`copy_name_fresh`) |
| `CilTransform_core` | `-ulevel` copies a `goto` to a labelled loop with a dangling target label in printed code (`unfold_loops.ml:376`; `bug_ulevel_goto_loop_label`, `35.0~~dev`) | Printed code | `#252` | Preserves valid labelled targets for every copied `goto` (`retarget_labelled`, `retarget_preserves`) |
| `CilTransform_core` | `-inline-calls` turns callee `requires` into an unchecked statement-contract clause instead of a checked assertion (`inline.ml:113-116`; `bug_inline_requires_dropped`, `35.0~~dev`) | Soundness | `#253` | Emits checked `IA_Assert` annotations for callee `requires` (`inline_requires_sound`) |
| `FromPdgSlicing_core` | `From` local array `CompoundInit` strong-overwrites explicit initializers with `Deps.bottom`, emitting `\result FROM \nothing` (`from_compute.ml:420-436`; `FPS-01`, `35.0~~dev`) | Soundness | `#311` | Zero-initializes array range before folding explicit initializers (`fixed_from_array_compound_init_satisfies_spec`) |
| `FromPdgSlicing_core` | `From` prototype `assigns` clobbers overlapping clauses via sequential strong updates, dropping `a` (`from_compute.ml:63-78,103-123`; `FPS-02`, `35.0~~dev`) | Soundness | `#312` | Simultaneously accumulates overlapping clauses before deciding strong updates (`fixed_from_proto_overlap_satisfies_spec`) |
| `FromPdgSlicing_core` | Functionwise `-deps` returns empty/bottom on recursion, dropping `y` on 0-alarm unrolled recursion (`from_compute.ml:551-553,602-606`; `FPS-03`, `35.0~~dev`) | Soundness | `#313` | Returns sound `FM_Top` memory fallback preserving return deps on recursive cycles (`fixed_from_recursion_satisfies_spec`) |
| `FromPdgSlicing_core` | `From`/`Pdg`/`Sparecode` strong updates ignore `volatile` qualification (`\result FROM \nothing`; dropped volatile accesses) (`from_compute.ml:293-305`, `pdg/build.ml:590-612`; `FPS-04`, `35.0~~dev`) | Soundness | `#314` | Disables strong updates on `volatile` locations and retains self-dependency (`fixed_volatile_update_satisfies_spec`) |
| `FromPdgSlicing_core` | `From` `-calldeps` merges indirect calls per callsite (leaking dead formals `p1`, `q2`) and checks global reachability (`callwise.ml:74-113`; `FPS-05`, `35.0~~dev`) | Soundness | `#315` | Substitutes formals per callee before joining and checks call-local reachability (`fixed_callwise_satisfies_spec`) |
| `FromPdgSlicing_core` | Asymmetric `PdgPostdom.preds` drops outer-loop entry on nested loops; `-slice-return` deletes `if (cond)` and returns `1` instead of `0` (`pdg/ctrlDpds.ml:207-227`; `FPS-06`, `35.0~~dev`) | Soundness | `#316` | Symmetric CFG predecessors and sound post-dominator control dependencies (`fixed_pdg_nested_loop_postdom_satisfies_spec`) |
| `FromPdgSlicing_core` | `Pdg` `process_init` ignores implicit zero-init in partial array `CompoundInit`; `-slice-return` emits uninitialized stack read (UB) (`pdg/build.ml:836-843`; `FPS-07`, `35.0~~dev`) | Soundness | `#317` | Records write dependency across full `[base, base+len)` array range (`fixed_pdg_partial_array_init_satisfies_spec`) |
| `FromPdgSlicing_core` | `Pdg` indirect-call `CallCtrl` omits `func_dpds`/`VarDecl`; `-slice-assert` emits `(*p)()` with undeclared `p` (`pdg/build.ml:680-688`; `FPS-08`, `35.0~~dev`) | Soundness | `#318` | Wires `func_dpds` and `VarDecl` edges into `CallCtrl` (`fixed_pdg_indirect_call_ctrl_satisfies_spec`) |
| `FromPdgSlicing_core` | `Pdg` spec-only `finalize_pdg` resolves `\result` in post-`assigns` `new_state`, dropping `In(g)` (`pdg/build.ml:545-579`; `FPS-09`, `35.0~~dev`) | Soundness | `#319` | Resolves spec `\result` dependencies in pre-`assigns` state (`fixed_pdg_spec_ret_satisfies_spec`) |
| `FromPdgSlicing_core` | `Pdg` `Sets.find_location_nodes_at_stmt ~before:false` reads entry `stmt.succs` on `Block`, missing inner writes (`pdg/sets.ml:128-137`; `FPS-10`, `35.0~~dev`) | Soundness | `#320` | Queries block exit states for `~before:false` lookups (`fixed_pdg_block_after_state_satisfies_spec`) |
| `FromPdgSlicing_core` | `PdgIndex.Signature.merge` asserts `implicit_inputs = []`, crashing `Slicing.Api.Request.merge_slices` with `Assert_failure` (`pdgIndex.ml:246-256`; `FPS-11`, `35.0~~dev`) | Fatal crash | `#321` | Total signature merge preserving implicit inputs (`fixed_pdg_signature_merge_satisfies_spec`) |
| `FromPdgSlicing_core` | `Sparecode` mutates signatures of address-taken functions, `extern` decls, and `main(argc, argv)` (`sparecode/transform.ml:34-36,119-148`; `FPS-12`, `35.0~~dev`) | Soundness | `#322` | Preserves ABI signatures whenever `can_prune_params fl = false` (`fixed_sparecode_sig_preservation_satisfies_spec`) |
| `FromPdgSlicing_core` | `Sparecode` ignores `-sparecode-no-annot` (valid assert becomes false), ignores `-eva-use-spec`, and deletes `while(1){}` (`sparecode/transform.ml:69-76,136-148`; `FPS-13`, `35.0~~dev`) | Soundness | `#323` | Honors `-sparecode-no-annot` and preserves marked deps and non-terminating loops (`fixed_sparecode_preservation_satisfies_spec`) |
| `FromPdgSlicing_core` | `Slicing` `apply_change_call` filters `InImpl` via C-only `Inout`, deleting `g = 42` while keeping `assert g == 42` (`slicing/fct_slice.ml:410-419,1293-1305`; `FPS-14`, `35.0~~dev`) | Soundness | `#324` | Propagates union of C and ACSL implicit inputs (`fixed_slicing_inimpl_satisfies_spec`) |
| `FromPdgSlicing_core` | `Slicing` `-slice-rd` misses `return x`, `fun_postcond_visible` keeps false `\forall` on `NoDataInfo`, and `Mark.is_data`/`is_addr` are swapped (`slicingCmds.ml:91-115`, `slicingTransform.ml:262-318`, `api.ml:93-94`; `FPS-15`, `35.0~~dev`) | Soundness | `#325` | Includes `Return` in `-slice-rd`, hides `NoDataInfo` postconditions, and maps `is_data`/`is_addr` accurately (`fixed_slicing_rd_postcond_api_satisfies_spec`) |
| `FromPdgSlicing_core` | `Impact` `filter` unconditionally drops callee `InCtrl` entry node, missing `G = 1` inside `if (x) callee()` (`impact/compute_impact.ml:168-172,310-339`; `FPS-16`, `35.0~~dev`) | Soundness | `#326` | Allows non-empty `InCtrl` propagation into callees (`fixed_impact_callee_ctrl_satisfies_spec`) |
| `FromPdgSlicing_core` | `Impact` misses downward `InImpl` propagation without `SigCallKey` and filters by `over_inputs_if_termination` (`compute_impact.ml:294-366`, `pdg_aux.ml:153-168`; `FPS-17`, `35.0~~dev`) | Soundness | `#327` | Propagates downward `InImpl` against full `over_inputs` (`fixed_impact_implicit_down_satisfies_spec`) |
| `FromPdgSlicing_core` | `Impact` `add_to_do_aux` overwrites `cur.zone` (dropping `ua = s.a`), and `all_call_out_nodes` crashes `Not_found` on non-terminating callee (`compute_impact.ml:202-215`, `pdg_aux.ml:180-198`; `FPS-18`, `35.0~~dev`) | Soundness + Crash | `#328` | Joins worklist zones and handles non-terminating callees safely (`fixed_impact_zone_join_satisfies_spec`) |
| `FromPdgSlicing_core` | `Scope` `Datascope` (`-eva-remove-redundant-alarms`) ignores `AAssert` behavior guards and inline `Asm` outputs, proving FALSE assertions `Valid` (`scope/datascope.ml:112,467-485`; `FPS-19`, `35.0~~dev`) | Soundness | `#329` | Enforces behavior-guard compatibility and `SAsm` write sensitivity (`fixed_datascope_rm_asserts_satisfies_spec`) |
| `FromPdgSlicing_core` | `Scope` `BackwardScope` swallows `Modif` on non-`Instr`; `Zones` drops `CompoundInit`/call/loop defs and hangs on loop swap; `Defs` diverges on recursion (`datascope.ml:193-222`, `zones.ml:135-222`, `defs.ml:48-124`; `FPS-20`, `35.0~~dev`) | Soundness + Non-term | `#330` | Preserves `Modif` on all statements, threads `CompoundInit`/call/monotone `Zones`, and guards `Defs` with visited set (`fixed_scope_bw_zones_defs_satisfies_spec`) |
| `WpBackend_core` | `ProofScript` `clause-step` + `Conditions.step_at` apply `Wp.rewrite` / `Wp.absurd` / `Wp.contrapose` to a hypothesis nested in a branch as if global, proving false `ensures` (`ProofScript.ml:49-55`, `Conditions.ml:1778-1805`, `TacRewrite.ml:21-55`, `TacChoice.ml:58-69,72-97`; `bug_tac_nested_step_global`, `35.0~~dev`) | Soundness | `#299` | Restricts global step tacticals to top-level hypotheses (`fixed_tac_nested_step_global_satisfies_spec`) |
| `WpBackend_core` | `TacSplit.ml:311-332` re-binds `forall x. (c ? p : q)` with `exists`, turning provable goals unprovable (`bug_tac_split_forall_if`, `35.0~~dev`) | Precision | `#300` | Preserves `forall` quantifier binding soundly and completely (`fixed_tac_split_forall_if_satisfies_spec`) |
| `WpBackend_core` | `LogicUsage.ml:137-155` renames overloaded logic symbols `f_1_`, `f_2_` without checking user names, colliding with user `f_1_` (`bug_logic_overload_collision`, `35.0~~dev`) | Soundness | `#301` | Prints distinct non-ACSL separator names and returns `None` for unregistered calls (`fixed_logic_overload_collision_satisfies_spec`) |
| `WpBackend_core` | `Qed.Symbol.use` (`src/lib/qed/symbol.ml:133-139`) opens scope `"use'" ^ thy.th_name.id_string`, colliding `int.MinMax` and `real.MinMax` in `"use'MinMax"` (`Symbol Antisymm is already defined`; `bug_why3_builtin_theory_clash`, `35.0~~dev`) | Crash | `#302` | Qualifies theory scopes by full library path (`fixed_why3_builtin_theory_clash_satisfies_spec`) |
| `WpBackend_core` | `ExportWhy3.ml:198` emits typo `mapMap.set` for array-update triggers (`Library file not found: mapMap`; `bug_why3_trigger_set_typo`, `35.0~~dev`) | Crash | `#303` | Exports `map.Map.set` on array-update triggers (`fixed_why3_trigger_set_typo_satisfies_spec`) |
| `WpBackend_core` | `LogicCompiler.ml:432-437` / `ExportWhy3.ml:186-193` emits triggers mentioning variables eliminated by simplification (`Unbound variable`; `bug_why3_trigger_unbound_var`, `35.0~~dev`) | Crash | `#304` | Filters triggers to bound variables and proves every emitted `wterm` well-scoped (`fixed_why3_trigger_unbound_var_satisfies_spec`) |
| `WpBackend_core` | `Cfloat.ml:133-176` parses `0x1.8p1f` as `0` under `-wp-model real` (decimal-only regex + trailing-char suffix test), proving `\result == 0.0` (`bug_cfloat_hex_literal`, `35.0~~dev`) | Soundness | `#305` | Strict C99 hex and decimal rational parser rejecting trailing garbage and bounding exponents (`fixed_cfloat_hex_literal_satisfies_spec`) |
| `WpBackend_core` | `cfgWP.ml:1589-1625` / `wpo.ml:636-697` share one proof object across `for A, B:` behaviors, marking the property Valid as soon as `A` succeeds while `B` fails (`bug_multi_behavior_shared_proof`, `35.0~~dev`) | Soundness | `#306` | Requires non-empty behaviors and one valid goal per selected behavior (`fixed_multi_behavior_shared_proof_satisfies_spec`) |
| `WpBackend_core` | `ProofSession.ml:62-66` / `ProverScript.ml:541` leave `Fclib.Json.Error` uncaught on malformed session scripts (`bug_session_script_json_crash`, `35.0~~dev`) | Crash | `#307` | Total RFC 8259 JSON parser falling back cleanly instead of crashing (`fixed_session_script_json_crash_satisfies_spec`) |
| `WpBackend_core` | Kernel `interpreted_automata.ml:796-805` drops `asm goto` edges, so `cfgInfos.ml:47-51,465-477` discharges reachable `assert \false` as Unreachable Valid (`bug_cfg_asm_goto_edges`, `35.0~~dev`) | Soundness | `#308` | Includes `asm goto` targets in CFG reachability (`fixed_cfg_asm_goto_edges_satisfies_spec`) |
| `WpBackend_core` | `cfgInfos.ml:297,540-544` ignores backward `goto` cycles, prematurely recording `terminates \true` Valid before `NonNaturalLoop` User Error (`bug_cfg_goto_cycle_terminates`, `35.0~~dev`) | Soundness | `#309` | Rejects all reachable cycles in CFG termination checking (`fixed_cfg_goto_cycle_terminates_satisfies_spec`) |
| `WpBackend_core` | `cfgInit.ml:30-42` assumes every global holds its static initializer at `main`, ignoring `__attribute__((constructor))` writes (`bug_cfg_init_constructor`, `35.0~~dev`) | Soundness | `#310` | Retains initializer hypotheses only for globals not written by constructors (`fixed_cfg_init_constructor_satisfies_spec`) |
| `Parser_core` | `clexer.mll:483-487,775-781,338-340,391-405` silently deletes subsequent C code/ACSL on `/*@*/` and `#line "foo\\"`, leaks `one_line_ghost`, and crashes on `/*@ ghostelse */` (`bug_clexer_comment_eat`, `35.0~~dev`) | Soundness + Crash | `#331` | Scans `/*@*/` as empty annotation, escapes `\\` in `#line`, exits ghost mode on newline, and requires word boundary before `else` (`fixed_clexer_comment_eat_*_satisfies_spec`) |
| `Parser_core` | `clexer.mll:285-294,461,544-566,797-814` decodes UTF-8 wide literals `L"..."`/`L'...'` byte-by-byte, accepts `\X` as hex escape, and wraps hex escapes mod `2^64` (`bug_clexer_wide_hex_escape`, `35.0~~dev`) | Soundness | `#332` | Decodes UTF-8 codepoints, requires lowercase `\x`, and range-checks hex escapes in unbounded `Z` (`fixed_clexer_wide_hex_escape_*_satisfies_spec`) |
| `Parser_core` | `cparser.mly:1363-1386,1409-1421,1486-1507` violates ISO C99/C11 6.7.5.3p11 by misparsing `int (T)` as parameter named `T` instead of `int (*)(T)` (`bug_cparser_param_typedef`, `35.0~~dev`) | Soundness | `#333` | Disambiguates typedef-named parenthesized parameters as abstract function pointers (`fixed_cparser_param_typedef_satisfies_spec`) |
| `Parser_core` | `cparser.mly:110-115,900-953,980-994,1069-1078` silently drops `SPEC` on `typedef`/`ONLYTYPEDEF`, narrows ghost-block contracts to first stmt, and marks `SPEC` before `L:` Dead (`bug_cparser_spec_drop_misattach`, `35.0~~dev`) | Soundness | `#334` | Rejects/preserves specs on `typedef`, wraps multi-statement ghost blocks, and keeps labels outside contracted scopes (`fixed_cparser_spec_drop_misattach_*_satisfies_spec`) |
| `Parser_core` | `clexer.mll:217-250`, `cparser.mly:1064,1135`, `parse_env.ml:54-69` desync `Lexerhack` scope/`typedef_decl` stacks on inner typedef/`for`/ghost params and drop flagless/multi-flag/CRLF `#line` refs (`bug_lexerhack_context_desync`, `35.0~~dev`) | Valid C99 rejected + Precision | `#335` | Pure functional scope and `typedef_decl` stacks with balanced `for`/ghost scopes and total `#line` ref scanner (`fixed_lexerhack_context_desync_*_satisfies_spec`) |
| `Parser_core` | `logic_preprocess.mll:135-139,477-503` rewrites `//@` to `/*@ ... */` without neutralizing `*/`, enabling comment-to-code injection (`//@ assert x == 0; // */ x = 1; /*`) on default `frama-c` (`bug_logic_preprocess_oneline_inject`, `35.0~~dev`) | Soundness | `#336` | Preserves `//@` as single-line annotation preventing code breakout (`fixed_logic_preprocess_oneline_inject_satisfies_spec`) |
| `Parser_core` | `logic_preprocess.mll:47-72,119-124,365-444` unsanitized `__FC_UTF8_`/`__ANNOT_CONTENT__` sentinels rewrite identifiers, suppress macros, and crash `Char.chr`; `-P` drops first line of every contract; trailing `\` splices `annot_end` (`bug_logic_preprocess_sentinels_linedrop`, `35.0~~dev`) | Soundness + Crash | `#337` | Collision-free delimited UTF-8 codec with proven round-trip, `#`-guarded line stripping, and backslash-safe comment closing (`fixed_logic_preprocess_sentinels_linedrop_*_satisfies_spec`) |
| `Parser_core` | `logic_lexer.mll:68-91,275,390-393,440-446,521-570` splits `\x` hex escapes left-to-right in 2-digit chunks (`'\x041' == 1025`, `L'\x1234' == 77309411380`), accepts unknown escapes, crashes on `\400`/`\uD800`, and fuses consecutive UTF-8 operators (`bug_logic_lexer_hex_oct_ucn`, `35.0~~dev`) | Soundness + Crash | `#338` | Single base-16 `Z` hex decoding, checked octal/UCN scalar validation, and single-codepoint UTF-8 scanning (`fixed_logic_lexer_hex_oct_ucn_*_satisfies_spec`) |
| `Parser_core` | `logic_lexer.mll:15-24,297-318,425-432,627-654` `hack_merge_tokens` consumes C variable `requires` in `check requires - x < 0;` and double-mutates/leaks global `state_stack` across annotations (`bug_logic_lexer_check_merge_stack`, `35.0~~dev`) | Soundness + Valid-Rejected | `#339` | Fresh functional `state_stack` per annotation and context-safe `check`/`admit` merging (`fixed_logic_lexer_check_merge_stack_*_satisfies_spec`) |
| `Parser_core` | `logic_parser.mly:213-270,1490-1494,1522,1561-1594,2115-2130` shares one `bhvs2` list in `concat_loop_assigns_allocation` (dropping `loop assigns`/`loop allocates`) and drops entire contract starting with unloaded plugin extension (`bug_logic_parser_loop_ext_drop`, `35.0~~dev`) | Soundness | `#340` | Tracks separate behavior lists for assigns/allocates and preserves contracts starting with unloaded extensions (`fixed_logic_parser_loop_ext_drop_*_satisfies_spec`) |
| `Parser_core` | `logic_parser.mly:115-138,277-282,607,1829-1834,1957-1965` erases unary `+` (`sizeof(+c)` = 1 vs 4 in C99), corrupts quoted labels to `\3`, leaks `Logic_env` tvars on error, and rejects polymorphic `inductive` cases (`bug_logic_parser_unary_plus`, `35.0~~dev`) | Soundness + Valid-Rejected | `#341` | Preserves `AUPlus` with C99 integer promotion, quote-safe label escaping, and functional inductive tvar scoping (`fixed_logic_parser_unary_plus_*_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `logic_simplification.ml:184-226` `swap_rel` flips relation without swapping operands, turning `x < y && x <= y` into `TFalse` (`SP-01`, `35.0~~dev`) | Soundness | `#342` | Swaps operands alongside symmetric relation (`fixed_aorai_swap_rel_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `logic_simplification.ml:248-270` `simplifyClauses` mistakes `negativeClause` for clause negation, collapsing XNOR to `TTrue` (`SP-02`, `35.0~~dev`) | Soundness | `#343` | Collapses only singleton complementary clauses `[L]` and `[!L]` (`fixed_aorai_simplify_clauses_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `logic_simplification.ml:86-142` `positiveCallOrRet` inverts subsumption between `TCall(kf, None)` and `TCall(kf, Some b)` (`SP-03`, `35.0~~dev`) | Soundness | `#344` | Retains stronger `TCall(kf, Some b)` guards over `TCall(kf, None)` (`fixed_aorai_positive_call_ret_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `aorai_utils.ml` `isCrossableAtInit` inverts `<, <=, >, >=` / drops `bool3not` on `LNot`, and `eval_term_at_init` folds volatile/extern globals (`SP-04`, `35.0~~dev`) | Soundness | `#345` | Uses exact `Z.compare` polarity, applies `b3_not`, and returns `B3Undef` on volatile/extern globals (`fixed_aorai_init_eval_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `data_for_aorai.ml` `included_range` inverts `<=` on `Unbounded` ranges during dataflow join (`SP-05`, `35.0~~dev`) | Soundness | `#346` | Checks `l2 <= l1` for `RUnbounded l1 <= RUnbounded l2` (`fixed_aorai_included_range_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `aorai_dataflow.ml` `doEdge`/`set_call_state` exit only innermost loop, corrupting nested loops with early exit into `requires \false` (`SP-06`, `35.0~~dev`) | Soundness | `#347` | Composes states across all enclosing loops exited by an edge (`fixed_aorai_nested_loop_exit_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `aorai_visitors.ml` emits post-state transition guard without `\old` on mutated metavars and hardcodes `Pre` instead of loop-entry label (`SP-07`, `35.0~~dev`) | Soundness | `#348` | Wraps mutated post-state guards in `\old` and binds loop invariants to `~start` (`fixed_aorai_post_and_loop_label_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `utils_parser.ml` `add_default_trans` drops actions on `other` transitions and `yaparser.mly` parses subtraction right-associatively (`SP-08`, `35.0~~dev`) | Soundness | `#349` | Preserves `other` actions and left-associative subtraction (`fixed_aorai_other_and_sub_assoc_satisfies_spec`) |
| `SpecializedPlugins_core` | `aorai` `aorai_visitors.ml` `-aorai-spec-off` emits unconditional `aorai_reject`, incomplete `assigns`/`\from` for history/behavior guards, plus `PArrget`/parser/pebble crashes (`SP-09`, `35.0~~dev`) | Soundness + Crash | `#350` | Preserves transitions under `-aorai-spec-off` and emits complete history/behavior `assigns`/`\from` (`fixed_aorai_spec_off_and_assigns_satisfies_spec`) |
| `SpecializedPlugins_core` | `instantiate` `string/mem_utils.ml:61-93`, `memmove.ml:16` `memmove` postcondition omits `\old(...)` on `src`, letting WP prove false assertions on overlapping copies (`SP-10`, `35.0~~dev`) | Soundness | `#351` | References pre-state `\old(src[j])` in `memmove` postcondition (`fixed_inst_memmove_old_satisfies_spec`) |
| `SpecializedPlugins_core` | `instantiate` `string/memset.ml:23-126` omits `aligned_end` (`len % sizeof(T) == 0`) on `char[N]` and emits out-of-range `0xFF` postconditions for `_Bool` and unsigned bitfields (`SP-11`, `35.0~~dev`) | Soundness | `#352` | Enforces `len mod sz = 0` on all types and rejects out-of-domain `0xFF` values (`fixed_inst_memset_align_and_bits_satisfies_spec`) |
| `SpecializedPlugins_core` | `instantiate` `string/memcmp.ml:27-49` postcondition `\result == 0 <==> s1[j] == s2[j]` unsound on padding structs and IEEE-754 floats (`SP-12`, `35.0~~dev`) | Soundness | `#353` | Requires `ct_has_unique_repr` before emitting value-equality biconditional (`fixed_inst_memcmp_pad_float_satisfies_spec`) |
| `SpecializedPlugins_core` | `instantiate` `stdlib/calloc.ml`, `basic_alloc.ml:64` `calloc` quantifies over `0 <= j < num` instead of `(num*size)/sizeof(T)` and `never_allocable` uses `&&` instead of `||` (`SP-13`, `35.0~~dev`) | Soundness | `#354` | Quantifies over `(num*size)/sizeof(T)` and uses disjunctive `never_allocable` bounds (`fixed_inst_calloc_and_allocable_satisfies_spec`) |
| `SpecializedPlugins_core` | `instantiate` `transform.ml`, `basic_blocks.ml`, `string/mem_utils.ml` hijacks user-defined `memcpy`/`malloc`, divides by `0` on empty structs, and crashes on FAM/funptr/`Of_null` (`SP-14`, `35.0~~dev`) | Soundness + Crash | `#355` | Restricts specialization to stdlib declarations and positive-sized supported types (`fixed_inst_user_hijack_and_types_satisfies_spec`) |
| `SpecializedPlugins_core` | `acsl-importer` `transform.ml` `-acsl-import-unroll-loop-conditions` breaks `continue;` inside `for` loops by skipping the loop increment (`SP-15`, `35.0~~dev`) | Soundness | `#356` | Preserves `continue -> inc -> cond` semantics during `for`-loop unrolling (`fixed_acsl_unroll_for_continue_satisfies_spec`) |
| `SpecializedPlugins_core` | `acsl-importer` `paste.ml` `\at(x, Pre/Init)` ignores label and TU scoping, capturing shadowing locals/formals and foreign `static` globals (`SP-16`, `35.0~~dev`) | Soundness | `#357` | Resolves variables by label scope and translation-unit visibility (`fixed_acsl_label_and_tu_scope_satisfies_spec`) |
| `SpecializedPlugins_core` | `acsl-importer` `paste.ml`, `import.ml`, `transform.ml` crashes on duplicate `terminates`/`decreases` and leaked C labels in funspecs, hangs on cyclic `include`, and silently drops `call 0` (`SP-17`, `35.0~~dev`) | Crash + Hang | `#358` | Total funspec merge rejecting C labels, visited-set cycle check, and non-silent markup validation (`fixed_acsl_funspec_and_include_satisfies_spec`) |
| `SpecializedPlugins_core` | `inout` `operational_inputs.ml:244-247,319-320` `store_non_terminating_subcall` subtracts `over_outputs_d` instead of `under_outputs_d`, dropping conditionally written inputs (`SP-18`, `35.0~~dev`) | Soundness | `#359` | Subtracts only sure outputs `under_outputs_d` on non-terminating subcalls (`fixed_inout_nonterm_subcall_satisfies_spec`) |
| `SpecializedPlugins_core` | `inout` `operational_inputs.ml:378-388`, `cumulative_analysis.ml:18-22` scalar-array `CompoundInit` discards folded reads and large struct-array `CompoundInit` (>100) marks padding as sure outputs (`SP-19`, `35.0~~dev`) | Soundness | `#360` | Threads folded initializer state and excludes padding from sure outputs (`fixed_inout_compound_init_satisfies_spec`) |
| `SpecializedPlugins_core` | `inout` `operational_inputs.ml` adds `volatile` writes to `under_outputs_d`, erasing subsequent `volatile` reads from operational inputs (`SP-20`, `35.0~~dev`) | Soundness | `#361` | Excludes volatile locations from `under_outputs_d` (`fixed_inout_volatile_sure_out_satisfies_spec`) |
| `SpecializedPlugins_core` | `inout` `derefs.ml`, `outputs.ml`, `operational_inputs.ml`, `inputs.ml` `derefs` ignores offsets/callees and flags `AddrOf`/`SizeOfE`; inline `Asm` outputs/inputs ignored or misclassified (`SP-21`, `35.0~~dev`) | Soundness | `#362` | Tracks deref offsets/callees without `AddrOf`/`SizeOfE` and separates `Asm` inputs/outputs (`fixed_inout_derefs_and_asm_satisfies_spec`) |
| `SpecializedPlugins_core` | `callgraph` `subgraph.ml`, `services.ml` `Subgraph.Make.compute` omits leaf roots and crashes on excluded `-cg-roots` / absent `-cg-service-roots` (`SP-22`, `35.0~~dev`) | Soundness + Crash | `#363` | Retains leaf roots in `V(G)` and filters missing roots totally (`fixed_cg_subgraph_and_roots_satisfies_spec`) |
| `SpecializedPlugins_core` | `callgraph` `cg.ml`, `uses.ml`, `register.ml` broken `-cg-no-uncalled-leaf` & non-fixpoint pruning, `Uses.nb_calls` divides directed edges by 2, `-eva -cg-no-services` drops `.dot` (`SP-23`, `35.0~~dev`) | Soundness + Spec | `#364` | Computes fixpoint reachability, checks `out_degree = 0`, and counts deduplicated edges exactly (`fixed_cg_pruning_and_nb_calls_satisfies_spec`) |
| `SpecializedPlugins_core` | `loop_analysis` `loop_analysis.ml` `Binary.not_cond` mis-negates `<` to `>` and `<=` to `>=`, dropping the equality boundary (`SP-24`, `35.0~~dev`) | Soundness | `#365` | Negates `<` to `>=` and `<=` to `>` via exact `neg_rel` (`fixed_loop_not_cond_satisfies_spec`) |
| `SpecializedPlugins_core` | `loop_analysis` `loop_analysis.ml` ignores `Call`/`Asm`/volatile counter updates and erases C integer width, signedness, and wraparound (`SP-25`, `35.0~~dev`) | Soundness | `#366` | Kills counters on calls/asm/volatile and enforces bounded-width wraparound checks (`fixed_loop_store_and_wraparound_satisfies_spec`) |
| `SpecializedPlugins_core` | `loop_analysis` `loop_analysis.ml` wrong offset sign on descending loops, `Ne` divisibility bypass & swapped offsets, and `do-while` off-by-1 under-report (`SP-26`, `35.0~~dev`) | Soundness | `#367` | Uses unified `delta = bound - init - offset`, checks exact `Ne` divisibility, and adds `+1` for `do-while` (`fixed_loop_bound_offset_and_dowhile_satisfies_spec`) |
| `SpecializedPlugins_core` | `loop_analysis` `region_analysis.ml:163` typo `N.Set.mem n tset` instead of `pred` causes infinite recursion on unreachable loops (`SP-27`, `35.0~~dev`) | Non-termination hang | `#368` | Filters predecessors by `z_mem pred tset` guaranteeing DAG termination (`fixed_loop_region_unreach_hang_satisfies_spec`) |
| `SpecializedPlugins_core` | `nonterm` `nonterm_run.ml:154-289` misses `goto`-based infinite loops and `-nonterm-dead-code` silences `unreachable return` warnings (`SP-28`, `35.0~~dev`) | Soundness | `#369` | Flags all closed `Loop`/`Goto` cycles and keeps warnings monotonic under `-nonterm-dead-code` (`fixed_nonterm_goto_and_dead_code_satisfies_spec`) |
| `SpecializedPlugins_core` | `nonterm` `nonterm_run.ml:201-276` ignores `terminates \false` specs and infinite recursion with `assigns`, misclassifies UB alarms, and omits `_Exit` (`SP-29`, `35.0~~dev`) | Soundness + Spec | `#370` | Flags `terminates \false` and unguarded recursion, separates UB alarms, and recognizes `_Exit` (`fixed_nonterm_spec_rec_and_ub_satisfies_spec`) |
| `SpecializedPlugins_core` | `volatile` `register.ml` `L_PATH` conflates `p` and `*p` without type checking and drops array indices/pointer offsets, injecting wrong hooks (`SP-30`, `35.0~~dev`) | Soundness | `#371` | Matches exact typed dereference depth and constant index offsets (`fixed_volatile_lpath_conflation_satisfies_spec`) |
| `SpecializedPlugins_core` | `volatile` `register.ml` omits `Local_init` write hooks, misses `const volatile` registers, crashes on bitfields/stubs, and emits arity-mismatched calls crashing Eva (`SP-31`, `35.0~~dev`) | Soundness + Crash | `#372` | Handles `Local_init` and `const volatile`, rejects bitfield `mkAddrOf`, and validates stub arity (`fixed_volatile_init_const_and_stubs_satisfies_spec`) |
| `SpecializedPlugins_core` | `security_slicing` `components.ml` omits address dependencies (`E_addr`) and `Todolist.add` drops `InCtrl` entry nodes, severing interprocedural control flow (`SP-32`, `35.0~~dev`) | Soundness | `#373` | Traverses `EDData`, `EDAddr`, `EDCtrl`, and `EDInCtrl` preserving non-interference (`fixed_sec_addr_and_inctrl_satisfies_spec`) |
| `SpecializedPlugins_core` | `security_slicing` `components.ml`, `security_slicing_parameters.ml` crashes on `Pdg.Api.Top` in `impact_analysis`, drops all taint on `Top` in slices, and `-security-slicing` CLI flag is dead code (`SP-33`, `35.0~~dev`) | Soundness + Crash | `#374` | Over-approximates `PdgTop` to all function statements totally (`fixed_sec_pdg_top_and_cli_satisfies_spec`) |
| `SpecializedPlugins_core` | `constant_propagation` `api.ml` eliminates `volatile` reads in absorbing ops (`v * 0`) and `volatile T *` dereferences (`SP-34`, `35.0~~dev`) | Soundness | `#375` | Refuses to fold any expression touching a volatile location (`fixed_cp_volatile_fold_satisfies_spec`) |
| `SpecializedPlugins_core` | `constant_propagation` `api.ml` truncates IEEE-754 `double` literals to 12 decimal digits (flipping runtime result) and emits undeclared `inf`/`-inf` (`SP-35`, `35.0~~dev`) | Soundness | `#376` | Emits bit-exact finite float literals with injective round-trip (`fixed_cp_float_prec_and_inf_satisfies_spec`) |
| `SpecializedPlugins_core` | `constant_propagation` `api.ml` folds UB/alarm-filtered Eva values erasing faults, replaces `malloc` pointers with static globals in `-scf-logic`, and crashes `Division_by_zero` on ZST (`SP-36`, `35.0~~dev`) | Soundness + Crash | `#377` | Guards folding against Eva alarms, heap bases, and zero-sized elements (`fixed_cp_ub_heap_and_zst_satisfies_spec`) |
| `Hptmap_core` | `hptmap.ml:868-899` `Hptmap.replace` omits `Empty`-child collapse on `None` removal, breaking Patricia canonicality (`HPT-01`, `35.0~~dev`) | Soundness | `#416` | Collapses empty children via canonical `pt_branch` (`fixed_replace_satisfies_spec`) |
| `Hptmap_core` | `hptmap.ml:1321-1337` `Hptmap.replace_key` hardcodes `~symmetric:true ~idempotent:true` on internal `join`, skipping `decide` on equal values and flipping non-symmetric combiners (`HPT-02`, `35.0~~dev`) | Soundness | `#417` | Passes `~symmetric:false ~idempotent:false` to preserve combiner semantics (`fixed_replace_key_satisfies_spec`) |
| `Hptmap_core` | `hptmap.ml:648-666` `Hptmap.Make` `initial_values` crashes with `Assert_failure` on binding lists of length `>= 2` (`HPT-03`, `35.0~~dev`) | Fatal crash | `#418` | Pure total `pt_of_list` builds canonical Patricia tree for arbitrary lists (`fixed_initial_values_satisfies_spec`) |
| `Hptmap_core` | `hptmap.ml:1340-1361` `Hptmap.pretty_prefix` passes leaf prefix mask `-1` into `match_prefix`, dropping valid leaf prefixes (`HPT-04`, `35.0~~dev`) | Precision / Bug | `#419` | Handles leaf prefix `(id, -1)` explicitly (`fixed_pretty_prefix_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/math.h:895,922,949` `frexp`/`frexpf`/`frexpl` omit `\abs` in `bounded_result`, proving `\false` on negative input (`KSA_MATH_01`, `35.0~~dev`) | Soundness | `#378` | Bounds `\abs(\result)` in `[0.5, 1.0)` (`fixed_math01_frexp_sign_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/math.h:1950-1981` `fmod`/`fmodf` overlapping `domain_error` and `nan_argument` behaviors derive `\false` (`KSA_MATH_02`, `35.0~~dev`) | Soundness | `#379` | Makes `nan_argument` and `domain_error` behaviors disjoint (`fixed_math02_fmod_overlap_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/math.h:1510,1539` `sqrt`/`sqrtf` equate IEEE-754 `\result` to exact real `sqrt(x)`, proving `\false` on rounded values (`KSA_MATH_03`, `35.0~~dev`) | Soundness | `#380` | Specifies IEEE-754 correctly rounded `sqrt` postcondition (`fixed_math03_sqrt_exact_real_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/math.h:392-418,820-824,1485-1489` `atan2*` omit `errno`; `expf` proves `errno == 0` on `ERANGE`; `powf` checks `\is_finite` in `double` (`KSA_MATH_04`, `35.0~~dev`) | Soundness | `#381` | Tracks `errno` assigns and single-precision overflow ranges (`fixed_math04_atan2_expf_powf_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/math.c:44-55`, `float.h:26,58-85` `__finite(double)` uses float mask `0x7F80 >> 7`; `FLT64_MANT_DIG == 64`; `FLT_MAX` lacks `F` suffix (`KSA_MATH_05`, `35.0~~dev`) | Soundness | `#382` | Uses IEEE-754 `binary64` mask and exact C99 `float.h` constants (`fixed_math05_finite_float_h_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/fenv.h:78-145`, `fenv.c:20-56` `fesetenv(FE_DFL_ENV)` derefs `-1`; `feraiseexcept` omits `__fc_fenv_state`; `fetestexcept(0)` ignores `excepts` (`KSA_FENV_01`, `35.0~~dev`) | Soundness | `#383` | Guards `FE_DFL_ENV` sentinel and tracks `__fc_fenv_state` (`fixed_fenv01_dfl_env_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/stdatomic.h`, `stdatomic.c`, `__fc_gcc_builtins.h:718` `atomic_load`/`store`/`flag`/BE CAS macro & type defects (`KSA_ATOMIC_01`, `35.0~~dev`) | Soundness | `#384` | Preserves signedness, single evaluation, `*object` assigns, and endian-safe CAS (`fixed_atomic01_stdatomic_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/time.h`, `sys/time.h` `strftime(buf,0,...)` derives `\false`; `clock_gettime`/`timegm`/`ctime_r`/`tzset`/`setitimer` spec defects (`KSA_POSIX_01`, `35.0~~dev`) | Soundness | `#385` | Guards zero-size `strftime` and complete POSIX time contracts (`fixed_posix01_time_strftime_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/sys/socket.h`, `netdb.h/c` `recvmsg`/`accept`/`getsockname`/`recv`/`getaddrinfo` incomplete assigns/returns (`KSA_POSIX_02`, `35.0~~dev`) | Soundness | `#386` | Restores `*addrlen`, truncation flags, and `EAI_NONAME` assigns (`fixed_posix02_socket_recv_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/unistd.h/c`, `getopt.h` `dup` `\result >= fildes`; `getgroups`/`getopt`/`getopt_long` missing assigns and `const` `admit \valid` (`KSA_POSIX_03`, `35.0~~dev`) | Soundness | `#387` | Fixes `dup` lower bound and restores POSIX `unistd`/`getopt` frames (`fixed_posix03_unistd_dup_getopt_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/pthread.h`, `signal.h:284` `pthread_cond_wait`/`mutex_lock`/`once`/`sigmask` unsound returns and omitted assigns (`KSA_POSIX_04`, `35.0~~dev`) | Soundness | `#388` | Models POSIX error returns (`EOWNERDEAD`) and callback/mutex frames (`fixed_posix04_pthread_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/sys/{msg,stat,wait,sendfile,resource}.h`, `__fc_select.h` `msgrcv`/`utimensat`/`waitpid`/`sendfile`/`pselect`/`setrlimit` frame defects (`KSA_POSIX_05`, `35.0~~dev`) | Soundness | `#389` | Restores `mtype`/`errno`/`WNOHANG`/non-const frames (`fixed_posix05_sys_msgrcv_satisfies_spec`) |
| `KernelStdlibAux_core` | `analysis/destructors.ml:111-113,156-171` `insert_destructors` steals `Case`/`Default` labels onto `__fc_vla_free` without updating `Switch.cases` (`KSA_ANA_01`, `35.0~~dev`) | Soundness + Crash | `#390` | Keeps `Switch.cases` synchronized with moved labels (`fixed_ana01_destructors_switch_satisfies_spec`) |
| `KernelStdlibAux_core` | `analysis/undefined_sequence.ml:41-49` `may_overlap_lval` checks only `v.vaddrof`, ignoring field `faddrof` on `&s.x`/`&u.x` (`KSA_ANA_02`, `35.0~~dev`) | Soundness | `#391` | Checks both variable and field address-taken flags (`fixed_ana02_undef_seq_faddrof_satisfies_spec`) |
| `KernelStdlibAux_core` | `analysis/bit_utils.ml:478-482,549-572` `find_offset` ignores bitfield width (dropping volatility) and omits `offset < off_fi` on struct padding (`KSA_ANA_03`, `35.0~~dev`) | Soundness + Bug | `#392` | Checks exact bitfield bounds and struct padding gaps (`fixed_ana03_bit_utils_offset_satisfies_spec`) |
| `KernelStdlibAux_core` | `analysis/service_graph.ml:208-232,272-281` single-pass `update_vertex` violates `edge_invariant` on cyclic 5-function callgraph (`KSA_ANA_04`, `35.0~~dev`) | Fatal crash | `#393` | Iterates vertex updates to fixpoint preserving `edge_invariant` (`fixed_ana04_service_graph_cycle_satisfies_spec`) |
| `KernelStdlibAux_core` | `analysis/exn_flow.ml:535-541,774-781` `erase_exn` fails rethrow `Throw(None)` lookup and checks flat `exn_labels` before `catch_all_label` (`KSA_ANA_05`, `35.0~~dev`) | Soundness | `#394` | Tracks active catch exception for rethrow and respects nested handler order (`fixed_ana05_exn_flow_rethrow_satisfies_spec`) |
| `KernelStdlibAux_core` | `analysis/logic_deps.ml:280-570` `vterm` omits `Tapp` with memory labels, `Pvalid` ignores `free()`, and `while(1){}` crashes `-slice-loop-inv` (`KSA_ANA_06`, `35.0~~dev`) | Soundness + Crash | `#395` | Tracks `Tapp` memory-label zones, `free()` validity deps, and infinite loops totally (`fixed_ana06_logic_deps_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/__fc_string_axiomatic.h:43-57`, `string.h:78-84,164-170` `memset`/`memchr` compare signed `char` against uncast `int c` (proving `\false` on `0xFF`) (`KSA_LIBC_CORE_01`, `35.0~~dev`) | Soundness | `#396` | Compares `(unsigned char)` bytes per C99 7.21.5/7.21.6 (`fixed_core01_memset_memchr_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/stdio.h:371-377,402-462` `ftell`/`fseek`/`fsetpos` unconditional `errno_set` contradicts `errno == 0`; `ungetc` drops `(unsigned char)` (`KSA_LIBC_CORE_02`, `35.0~~dev`) | Soundness | `#397` | Restricts `errno` writes to error paths and casts `ungetc` to `unsigned char` (`fixed_core02_stdio_errno_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/__fc_string_axiomatic.h:70-73,284-305`, `string.h:446-645` `strlen(src) < 0` on non-NUL `valid_read_nstring` derives `\false` on `stpncpy`/`strncat` (`KSA_LIBC_CORE_03`, `35.0~~dev`) | Soundness | `#398` | Guards `strlen` predicates against non-NUL-terminated bounded buffers (`fixed_core03_stpncpy_strncat_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/stdlib.h`, `wchar.h`, `inttypes.h` `strto{d,f,ld}`/`wcsto{d,f,ld}` omit `assigns errno`; integer `cannot_convert` omits `*endptr` and forces `EINVAL` (`KSA_LIBC_CORE_04`, `35.0~~dev`) | Soundness | `#399` | Restores `errno`/`*endptr` frames without forcing `EINVAL` (`fixed_core04_strtod_strtol_satisfies_spec`) |
| `KernelStdlibAux_core` | `ast_printing/cil_printer.ml:1337,1356-1365,1625-1655` `block_has_dangling_else` ignores `Loop`, silently rebinding outer `else` to inner `if` (`KSA_PRINT_01`, `35.0~~dev`) | Soundness | `#400` | Recurses into `Loop` bodies and braces dangling-else subtrees (`fixed_print01_dangling_else_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/stdlib.h`, `string.h`, `stdio.h` missing `assigns` on `*rand48`, `posix_memalign`, `unsetenv`, `mkstemp*`, `strsep`, `ctermid`, `strerror` (`KSA_LIBC_CORE_05`, `35.0~~dev`) | Soundness | `#401` | Emits complete state/buffer `assigns` clauses (`fixed_core05_stdlib_assigns_satisfies_spec`) |
| `KernelStdlibAux_core` | `ast_printing/cil_printer.ml:353,2687-2692` `TCast(true)` drops `(real)`/`(integer)` coercions and drops parens via `prec e + 1` (`KSA_PRINT_02`, `35.0~~dev`) | Soundness | `#402` | Preserves explicit logic coercions and exact precedence parentheses (`fixed_print02_tcast_coerce_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/wchar.h`, `argz.h` missing `assigns` on `mbsrtowcs`/`wcsrtombs` (`*src`, `errno`), `wcsxfrm` (`ws1[1..]`), `argz_*`, `argz_extract` (`KSA_LIBC_CORE_06`, `35.0~~dev`) | Soundness | `#403` | Covers full destination ranges, `*src`, and `errno` in `assigns` (`fixed_core06_wchar_argz_satisfies_spec`) |
| `KernelStdlibAux_core` | `ast_printing/cil_printer.ml:1547-1570` `If`-goto-next elision silently deletes statement contracts on `goto next;` (`KSA_PRINT_03`, `35.0~~dev`) | Soundness | `#404` | Suppresses `goto next;` elision whenever statement annotations exist (`fixed_print03_if_goto_annot_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/{string,ctype,stdio,wchar}.c` C stubs diverge from C99/POSIX (`strcasecmp`, `isblank('\n')`, `__fc_v_scanf` `%%`/`%*d`/`%f` `double*` write) (`KSA_LIBC_CORE_07`, `35.0~~dev`) | Soundness | `#405` | Aligns libc C stub implementations with C99/POSIX types and semantics (`fixed_core07_c_stubs_satisfies_spec`) |
| `KernelStdlibAux_core` | `ast_printing/cil_printer.ml:1160-1197` inline `Asm` uses OCaml `%S` decimal escapes instead of C octal escapes, corrupting `.ascii` bytes (`KSA_PRINT_04`, `35.0~~dev`) | Soundness | `#406` | Formats non-printable inline `Asm` bytes with C octal escapes (`fixed_print04_asm_escape_satisfies_spec`) |
| `KernelStdlibAux_core` | `share/libc/inttypes.h`, `stdio.h` faulty preconditions reject valid calls (`imaxdiv(0,-1)`, `renameat`, `perror(NULL)`) (`KSA_LIBC_CORE_08`, `35.0~~dev`) | Soundness | `#407` | Weakens overly strict preconditions to exact C99/POSIX domains (`fixed_core08_imaxdiv_precond_satisfies_spec`) |
| `KernelStdlibAux_core` | `ast_printing/cil_printer.ml:1488-1495` `UnspecifiedSequence` prints `/* sequence */` inside `/*@ ghost ... */`, prematurely closing comment (`KSA_PRINT_05`, `35.0~~dev`) | Precision / Bug | `#408` | Suppresses nested `/* ... */` comments while printing inside ghost blocks (`fixed_print05_ghost_seq_satisfies_spec`) |
| `KernelStdlibAux_core` | `ast_printing/cil_printer.ml:102-104,2314-2818` `Tunion`/`TUpdate`/`Tcomprehension` parens, digit-leading labels, `TDataCons`/`pand_list` names, `ACons` `~sep:""` (`KSA_PRINT_06`, `35.0~~dev`) | Precision / Bug | `#409` | Restores ACSL/attribute round-trip syntax and separators (`fixed_print06_acsl_roundtrip_satisfies_spec`) |
| `KernelStdlibAux_core` | `variadic/format_typer.ml`, `standard.ml` `sscanf` scansets, `%4c`, and non-static `char*` get 1-byte `assigns *param0`; `_Float64*` casts to `float*` (`KSA_VAR_01`, `35.0~~dev`) | Soundness | `#410` | Computes full target width assigns and preserves `_Float64*` types (`fixed_var01_scanf_scanset_satisfies_spec`) |
| `KernelStdlibAux_core` | `variadic/standard.ml:388-396` `static_string` reads mutable global `char[]` initializers without `const`/non-`volatile` check (`KSA_VAR_02`, `35.0~~dev`) | Soundness | `#411` | Requires `const` and non-`volatile` before folding format strings (`fixed_var02_static_string_mut_satisfies_spec`) |
| `KernelStdlibAux_core` | `variadic/standard.ml:527-540`, `format_parser.ml:215` negative `%.*s`/`%.-1s` precision makes `valid_read_nstring` vacuous; `sscanf` unconditionally ensures `\initialized` (`KSA_VAR_03`, `35.0~~dev`) | Soundness | `#412` | Rejects negative precision in `valid_read_nstring` and guards `\initialized` on conversion count (`fixed_var03_negprec_uninit_satisfies_spec`) |
| `KernelStdlibAux_core` | `variadic/format_parser.ml`, `standard.ml:642` `Buffer.get` infinite loop on wide char `> 255`; `getall` swallows `Invalid_format`; `__int128` fatal crash (`KSA_VAR_04`, `35.0~~dev`) | Non-termination hang + Crash | `#413` | Advances cursor on all wide codepoints and handles invalid formats/`__int128` totally (`fixed_var04_wchar_hang_satisfies_spec`) |
| `KernelStdlibAux_core` | `variadic/generic.ml:42-52,63-73` `translate_va_start` picks last formal instead of `__va_params` before ghost formals (`KSA_VAR_05`, `35.0~~dev`) | Soundness + Crash | `#414` | Locates `__va_params` explicitly independent of ghost formals (`fixed_var05_vastart_ghost_satisfies_spec`) |
| `KernelStdlibAux_core` | `variadic/format_typer.ml:38-96`, `translate.ml:97-116` `%zd`/`%zi`/`%zn` unsigned `size_t` and `%tu`/`%tx` signed `ptrdiff_t`; stdlib variadic fnptr dead-codes caller (`KSA_VAR_06`, `35.0~~dev`) | Soundness | `#415` | Matches C99 signedness for `z`/`t` length modifiers and preserves variadic fnptr calls (`fixed_var06_zd_funptr_satisfies_spec`) |
| `Drop-In v8a` | `plugins/wp/src/MemRegion.ml` `MemRegion.frame` emits unsound `region(local) <= 0` on local pointers (`35.0~~dev`) | Soundness | `#420` | Omits unsound `region(local) <= 0` frame hypothesis in `wp_full_v8_patch` |
| `Drop-In v8a` | `plugins/wp/src/cfgWP.ml` `assign`/`init` drops incompatible-cast warnings on disjoint chunks (`35.0~~dev`) | Soundness | `#421` | Preserves incompatible-cast soundness guards in `wp_full_v8_patch` |
| `WpGap_core` | `plugins/wp/src/MemoryContext.ml` `main_separation` omits non-nullable separation when `nullable_args` is non-empty under `Caveat -wp-check-memory-model` (`caveat_nullable_missing_sep`, `35.0~~dev`) | Soundness | `#422` | Emits unguarded pairwise core separation alongside nullable-guarded clauses via `api_caveat_main_sep` (`fixed_caveat_nullable_missing_sep_satisfies_spec`) |
| `WpGap_core` | `plugins/wp/src/Cvalues.ml` `subset` encodes pointer-set union inclusion as exists-branch inclusion, proving `\false` Valid by Qed (`wp_subset_union`, `35.0~~dev`) | Soundness | `#423` | Decides concrete union inclusion via `api_ptr_subset` and encodes symbolic unions pointwise (`fixed_wp_subset_union_satisfies_spec`) |
| `WpGap_core` | `plugins/wp/src/LogicSemantics.ml` `Ppointer_comparable` checks only `base(a) == base(b)`, proving `\false` on `(&x, NULL)` and accepting OOB pointers (`wp_pointer_comparable`, `35.0~~dev`) | Soundness | `#424` | Enforces valid-object-or-NULL on both operands plus null-or-same-base via `api_ptr_comparable` (`fixed_wp_pointer_comparable_satisfies_spec`) |
| `WpGap_core` | `plugins/wp/src/TacBitrange.ml` `land_leq ~positive:false` uses `F.p_any` instead of `F.p_all`, proving `(-1 & 1) <= 0` and `(-6 & 0) <= -5` Valid (`tac_bitrange_land_any`, `35.0~~dev`) | Soundness | `#425` | Requires `F.p_all` negative operands via `api_bitrange_land_leq_cond` (`fixed_tac_bitrange_land_any_satisfies_spec`) |
| `WpGap_core` | `plugins/wp/src/wpRTE.ml:97` checks `Float_to_int.is_computed` for `"special float"`, silently skipping `\is_finite` RTE guards and `Missing RTE guards` warnings (`wprte_special_float_status`, `35.0~~dev`) | Soundness | `#426` | Queries `Finite_float.is_computed` via `wprte_missing_fixed` (`fixed_wprte_special_float_status_satisfies_spec`) |
| `WpGap_core` | `plugins/wp/src/RefUsage.ml` `param ByAddr` returns `E.bot`, dropping caller `&x` and aborting WP with `Address of logic value` (`refusage_param_byaddr`, `35.0~~dev`) | Fatal crash | `#427` | Preserves caller `ByAddr` via `wg_refusage_param_fixed` and resolves formal `&p` to `M.cvar` (`fixed_refusage_param_byaddr_satisfies_spec`) |
| `WpGap_core` | `plugins/wp/src/Why3Import.ml` `lt_of_ts` inserts into `env.tenv` after `cli_of_constr`, duplicating recursive `Ddata` types and aborting Frama-C (`why3import_recursive_ddata`, `35.0~~dev`) | Fatal crash | `#428` | Registers `ts` in `env.tenv` before traversing constructors via `rec_ddata_entries_fixed` (`fixed_why3import_recursive_ddata_satisfies_spec`) |
| `WpGap_core` | `plugins/wp/src/driver.ml:61` maps `BOOLEAN -> A` instead of `B`, breaking external driver lookup for boolean-typed logic functions (`driver_boolean_kind`, `35.0~~dev`) | Precision / Bug | `#429` | Maps `ATBool -> KB` (`LogicBuiltins.B`) via `driver_kind_fixed` (`fixed_driver_boolean_kind_satisfies_spec`) |
| `EvaGap_core` | `src/kernel/services/abstract_interp/base.ml:160-171` `Base.alignof` computes bit alignment instead of byte alignment on absolute addresses (`EG-1`, `35.0~~dev`) | Soundness | `#430` | Computes exact byte alignment via `api_base_alignof_abs` (`fixed_base_alignof_abs_bytes_satisfies_spec`) |
| `EvaGap_core` | `src/kernel/services/abstract_interp/base.ml:303-322` `Base.final_empty_struct` mishandles nested empty structs and non-empty unions (`EG-2`, `35.0~~dev`) | Soundness | `#431` | Evaluates full nested struct/union shape via `api_final_empty_struct` (`fixed_final_empty_struct_satisfies_spec`) |
| `EvaGap_core` | `src/kernel/services/abstract_interp/addresses.ml:377-401` `Bits.convert_absolute_addresses` mishandles adjacent absolute ranges and OOB offsets (`EG-3`, `35.0~~dev`) | Soundness | `#432` | Disambiguates adjacent ranges and removes covered `Null` offsets via `api_convert_abs_targets` (`fixed_convert_abs_satisfies_spec`) |
| `EvaGap_core` | `src/kernel/services/abstract_interp/int_set.ml:594-615,647-655` `Int_set.complement_under` returns unclamped bounds and `scale 0` produces duplicate zeros (`EG-4`, `35.0~~dev`) | Soundness | `#433` | Clamps bounds via `api_int_set_complement_under` and deduplicates `scale 0` via `api_int_set_scale` (`fixed_int_set_complement_under_satisfies_spec`, `fixed_int_set_scale_satisfies_spec`) |
| `EvaGap_core` | `plugins/eva/share/eva/mthread_pthread.c:50-53,66-72` `pthread_mutex_trylock` omits `EBUSY` and `pthread_join` discards thread return pointers (`EG-5`, `35.0~~dev`) | Soundness | `#434` | Returns `0`/`EBUSY`/`EINVAL` branches via `api_pthread_mutex_trylock` and preserves return pointers via `api_pthread_join_ret` (`fixed_mthread_trylock_and_join_satisfies_spec`) |
| `EvaGap_core` | `plugins/eva/src/engine/recursion.ml:33-55` `Recursion.check_spec` skips `mark_unknown_requires` when callee has no `assigns` clause (`EG-6`, `35.0~~dev`) | Soundness | `#435` | Marks recursive `requires` unknown regardless of `assigns` via `api_recursion_check_spec` (`fixed_recursion_check_spec_satisfies_spec`) |
| `EvaGap_core` | `plugins/eva/src/domains/inout_domain.ml:163-178,256-259` `Inout_domain` adds volatile writes to `under_outputs` and drops inputs on `overwrite` (`EG-7`, `35.0~~dev`) | Soundness | `#436` | Excludes volatile writes from `under_outputs` via `api_inout_assign` and preserves inputs via `api_inout_overwrite` (`fixed_inout_domain_satisfies_spec`) |
| `EvaGap_core` | `plugins/eva/src/domains/simple_memory.ml:144-147` `Simple_memory.Make_Memory.remove` crashes with uncaught `Error_Top` on `Top` bases (`EG-8`, `35.0~~dev`) | Fatal crash | `#437` | Returns `Top` cleanly via `api_sm_remove` (`fixed_simple_memory_remove_satisfies_spec`) |
| `EvaGap_core` | `plugins/eva/src/domains/domain_mode.ml:20-29`, `domain_builder.ml:344-345` `Domain_mode.Mode` uses `Datatype.undefined` for `pretty`, crashing with `Assert_failure` (`EG-9`, `35.0~~dev`) | Fatal crash | `#438` | Implements total `Mode.pretty` via `api_domain_mode_pretty` (`fixed_domain_mode_pretty_satisfies_spec`) |
| `EvaGap_core` | `src/lib/arithmetic/rational.ml:36-78`, `IEEE754.ml:587-590` `Rational.of_string` rejects/misparses hex floats (`0x...p...`) and `0e<huge>` overflows (`EG-10`, `35.0~~dev`) | Soundness | `#439` | Parses hex floats and guards `0e<huge>`/`RSLDecHugeExp` via `api_rational_of_string` and `api_numerors_rational_of_string_guard` (`fixed_rational_of_string_satisfies_spec`) |
| `wp-why3-proofcheck` | `plugins/wp/share/why3/frama_c_wp/cfloat.mlw:115-116` unproved lemmas `real_0_is_zero_f32`/`real_0_is_zero_f64` omit `is_finite` guards, deriving `(real)NaN != 0.0` and `(real)(+/-inf) != 0.0` (`bug_cfloat_mlw_real_0_is_zero_unguarded`, `35.0~~dev`) | Soundness | `#441` | Adds `is_finite_f32` / `is_finite_f64` guards in canonical `cfloat.mlw`, refuted against Flocq `B2R` in `CfloatNegativeWitnesses.v` and verified fail-closed by `neg_float_nan_unsound.c` |

*Note: Stage 49 `WpGap_core` also isolates and fixes the default `Typed` root cause of `#288` (`RefUsage` + `MemVar` + `Factory`, counted once under `WpRegionWhy3_core`).*

See each domain's `README.md` in the stage index of the [repository overview](../README.md) for full details. Per [`../AGENTS.md`](../AGENTS.md) Section 1, defects are tracked as GitHub issues on `Harvester57/Frama-C-verification` and no ad-hoc upstream bug report files are created in this repository.
<!-- END GENERATED: catalog-rows -->
