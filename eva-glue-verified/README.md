# `EvaGlue_core`: Formally Verified Model of the Frama-C Eva Top-Level Glue and the Drop-In Adapter Boundary

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Alarm sets given as a default status plus an association list from alarms (a kind and an integer identifier) to a status, with find, set, union, intersection and combine. A collecting semantics over lists of concrete states for a small pointer statement language relates the alarm set returned for a variable read to dangling pointers; option tables and adapter value conversions are further functions.
>
> **Central types:** `alarm_kind` (inductive type, `15` constructors, [`EvaGlueTypes.v`](./rocq/EvaGlueTypes.v)); `t` (inductive type, `2` constructors, [`EvaAlarmset.v`](./rocq/EvaAlarmset.v)); `cstate` (record, `2` fields, [`EvaEqualityCoop.v`](./rocq/EvaEqualityCoop.v)); `stmt` (inductive type, `6` constructors, [`EvaEqualityCoop.v`](./rocq/EvaEqualityCoop.v)).
>
> **Limits of the model:**
>
> - An alarm is a kind and an integer identifier; the expression or lvalue it concerns is not represented. (`alarm` in [`EvaGlueTypes.v`](./rocq/EvaGlueTypes.v))
> - Concrete states map variables to an integer or a block identifier and list the live blocks; offsets, block contents and types are not modelled. (`cstate` in [`EvaEqualityCoop.v`](./rocq/EvaEqualityCoop.v))
> - Programs are lists of statements: address assignment (also nondeterministic), copy, conditional or nondeterministic free, and scope exit; expressions, arithmetic, branches and loops are not constructors. (`stmt` in [`EvaEqualityCoop.v`](./rocq/EvaEqualityCoop.v))
> - Alarm emission functions take alarm sets as inputs; the model has no expression type and no evaluation of expressions to values. (`api_emitted_expr` in [`EvaGlueApi.v`](./rocq/EvaGlueApi.v))
>
> **Operations:** `48` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `6` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `3` class B, `41` class C; `4` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 36 covers the last soundness-critical slice of Frama-C Eva not yet modelled in this repository. Target: Frama-C `35.0~~dev (Bromine)`, git `438c6df4c2`, image `framac-dropin-src:local`. (`framac-analysis:latest` is not installed on this host; every live run uses `framac-dropin-src:local`.)

- **The top-level glue of `plugins/eva/src/`:**
  - the `Alarmset` lattice;
  - the `Eval` monads and the alarm emission formulas of the evaluator;
  - the alarm intersection of the domain product;
  - `Equality_domain.coop_eval`;
  - the `-eva-precision` meta-option;
  - the kernel warning options Eva reads;
  - two diagnostics.
- **The invariants of the unverified drop-in adapters** in [../dropin-integration/](../dropin-integration/).

The proofs show the following for issue [#198](https://github.com/Harvester57/Frama-C-verification/issues/198): `coop_eval` returning `Alarmset.none` erases cvalue's dangling-pointer alarms, or silently cuts the path when the alarm is invalid. Returning `Alarmset.all` is sound for every program. The verified fix is shipped as a drop-in patch and validated offline on all 73 drop-in cases.

## Verification Summary

| Gate / campaign | Result |
|---|---|
| `rocq/verify.sh` | 6/6 gates passed: 10 `.v` files, 2,941 LoC, 95 theorems (93 `Theorem` + 2 `Corollary`) + 60 lemmas (155 proved statements), 0 `Admitted`, 0 custom axioms |
| `Print Assumptions` (95/95) | 82 closed, 11 Stdlib Reals only, 2 Reals + CompCert `Events` parameters (bridge only) |
| Extraction | `extracted/eva_glue_core_rocq.{ml,mli}`, byte-identical to a fresh extraction; 0 `Obj.magic` / `assert false` / `==` / mutable state; 54 `api_*` operations (48 verified + 6 `_upstream`) |
| Shim | `zarith_shim.ml` byte-identical to `fval-verified` (floats are not extracted) |
| `diff/run_diff.sh` | 5/5 parts passed (below) |
| `patches/validate_patch.sh` | patch applies cleanly; Track 1 54/54, unified 73/73 (baseline 72/73); 0 regressions; 3 precision regressions on upstream `equality.c` (below) |

Differential suite ([diff_report.json](./diff/diff_report.json)), run offline on `framac-dropin-src:local`:

- **Part A (C99 oracle):**
  - gcc 14.2 and clang 19.1 at `-O0` / `-O2` give byte-identical output.
  - gcc ASan+UBSan flags 4/4 dereferencing UB variants and 0/15 controls. clang ships no sanitizer runtime in the image.
  - The copy or comparison of a dangling pointer (the exact #198 alarm site) is undefined by C99 6.2.4p2 but invisible to sanitizers. The standard text is the ground truth there.
- **Part B (live defects):** 8/8 reproducers confirmed and 8/8 controls OK.
- **Part C (seeded corpus):** 48 programs, 384 Frama-C runs, 0 crashes. Ground truth and the model's cvalue status agree 48/48. Soundness misses:

  | Configuration | Misses |
  |---|---|
  | native `cvalue,equality` | 13 (the #198 pattern) |
  | verified model | 0 |
  | patched `cvalue,verified-equality` drop-in | 0 |
  | `-eva-precision 0..4` on that corpus | 0 |

  The extracted upstream model (`api_read_alarms_upstream`) predicts 18 suppressions. The 13 native misses are all among them, and the model agrees with native `cvalue,equality` on 43/48 programs. In the 5 other programs (`prog00`, `08`, `20`, `37`, `38`) the model predicts a suppression and native Eva still reports the alarm: the model reduces the equality domain to pairwise copy equalities, and native Eva drops some of those classes that the model keeps. The model is therefore conservative in the direction of the bug. It does not claim that native Eva misses every alarm it predicts.

- **Part D (live probe):**
  - The real `Eva__Alarmset` agrees with the extracted model on 58,968 / 58,968 outputs over 19,600 alarm-set pairs.
  - Kernel `-warn-*` defaults and the `-eva-precision` 0..11 table agree.
  - 19/19 structural source signatures pin the modelled upstream lines.
  - Scope: only `Alarmset`, the kernel warning defaults and the precision table are executed live against the model. The emission formulas, the domain product and `coop_eval` are pinned by the source signatures and exercised end to end through Parts B and C. They are not probed function by function.
- **Part E (extracted replay):** 54/54 `api_*` exercised, 111 checks, 30/30 mutants killed.

## File Index

- [docker/Dockerfile.rocq](./docker/Dockerfile.rocq): Track B image `eva-glue-rocq:local`.
- [rocq/EvaGlueTypes.v](./rocq/EvaGlueTypes.v): statuses, alarm kinds, alarm maps.
- [rocq/EvaAlarmset.v](./rocq/EvaAlarmset.v): `Alarmset` (`Just` / `AllBut`, `set`, `find`, `merge`, `union`, `inter`, `combine`) and its soundness (`union_sound`, `inter_sound`, `combine_sound`, `inter_consistent`, `combine_consistent`, `inter_none_absorbs`, `inter_none_false_inconsistent`).
- [rocq/EvaEvalMonad.v](./rocq/EvaEvalMonad.v): `Eval` monads, flagged values, `close_dereference_alarms`, `indeterminate_copy`, and the domain product. Soundness of the emission formulas: `product_sound`, `emitted_expr_sound`, `emitted_lval_sound`, `indeterminate_copy_sound`.
- [rocq/EvaEqualityCoop.v](./rocq/EvaEqualityCoop.v): collecting semantics with block liveness, the equality domain, and upstream vs fixed `coop_eval`. Theorems: `eq_coop_fixed_sound`, `eq_coop_upstream_suppresses`, `eq_coop_upstream_unsound`. Also contains the #198 witness programs.
- [rocq/EvaParameters.v](./rocq/EvaParameters.v): kernel warning options, the `-eva-precision` table and option disjointness (`precision_disjoint_from_correctness`), the `set` heuristic (`prec_set_user_kept_iff`, `precision_enables_equality_domain`), and diagnostics.
- [rocq/DropinAdapters.v](./rocq/DropinAdapters.v): adapter boundary invariants:
  - `view_of_bits_sound`, `intern_injective`, `float_key_injective`, `bit_to_byte_sound`;
  - `over_sound` / `under_sound`, `covers_base_requirements`;
  - `fast_incl_sound` / `fast_join_sound`, `int_itv_bijection`, `fval_bijection`;
  - `hull_sound`, `stub_restores_mode`.
- [rocq/EvaGlueCompCertBridge.v](./rocq/EvaGlueCompCertBridge.v): upstream CompCert 3.18 `Memory` / `Cop` / `ClightBigstep` bridged explicitly to `EvaEqualityCoop` and `EvaAlarmset` via `state_matches_mem` (`bridge_alloc_step_matches`, `bridge_free_step_matches`, `bridge_freed_block_dangling`, `bridge_eq_coop_fixed_preserves_freed_alarm`, `bridge_eq_coop_upstream_suppresses_freed_alarm`, `bridge_free_list_preserves_freed_alarm`, `bridge_witness_free_states`). Freed blocks are invalid, comparing the dangling pointer is undefined, `exec_stmt` is stuck, and `eq_coop_fixed` preserves dangling-pointer alarms on freed CompCert blocks.
- [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v): `refute_buggy_*` / `fixed_*` pairs, with the `WITNESS` catalogue.
- [rocq/EvaGlueApi.v](./rocq/EvaGlueApi.v), [rocq/Extract.v](./rocq/Extract.v), [rocq/verify.sh](./rocq/verify.sh), [rocq/rocq_report.json](./rocq/rocq_report.json): extracted API, extraction, gates, and the gate report.
- [diff/](./diff/): `run_diff.sh` (in container), `run_diff.ps1` (host driver), `diff_driver.py`, `c99_eva_glue_oracle.c`, `seeded_programs.py`, `partc_model.ml`, `diff_probe_upstream.ml`, `diff_probe_extracted.ml`, [diff/live/](./diff/live/).
- [patches/fix_198_and_adapters.patch](./patches/fix_198_and_adapters.patch): the verified drop-in fix. Validated by `validate_patch.sh` / `validate_patch.py` / `run_validation.ps1`; report in [patches/patch_validation_report.json](./patches/patch_validation_report.json); witnesses in [patches/witnesses/](./patches/witnesses/).
- [TCB_AUDIT.md](./TCB_AUDIT.md), [tests/test_eva_glue_verified.py](./tests/test_eva_glue_verified.py), and the plan [../docs/PLAN_EVA_GLUE_VERIFIED.md](../docs/PLAN_EVA_GLUE_VERIFIED.md).

## Confirmed Live Defects (Frama-C `35.0~~dev (Bromine)`)

| Defect (diff id) | Issue | Upstream location | Live behaviour | Rocq witness |
|---|---|---|---|---|
| `bug_eq_free` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | `equality_domain.ml:229-246`, `domain_product.ml:60` | `eq_free.c`: cvalue 2 `!\dangling` alarms, cvalue,equality 0 | `refute_buggy_eq_coop_eval_alarmset_none`, `fixed_eq_coop_eval_preserves_alarms` |
| `bug_eq_scope` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | `equality_domain.ml:229-246,528` | `eq_scope.c`: 2 vs 0 | `refute_buggy_eq_coop_scope` |
| `bug_59_free_dangling` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | idem, and `verified_equality.ml:540-553` | `59_free_dangling.c`: 2 vs 0 | `refute_buggy_eq_coop_free_maybe` |
| `bug_eq_inconsistent_bottom` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | `domain_product.ml:59-60` | always-dangling read: cvalue reports a red alarm; cvalue,equality reports 0 alarms and the path is cut (silent Bottom) | `refute_buggy_eq_coop_inconsistent_bottom` |
| `bug_precision3` | [#198](https://github.com/Harvester57/Frama-C-verification/issues/198) | `parameters.ml:1404-1410` | `-eva-precision 2` / `3` enable equality: 1 alarm becomes 0 | `refute_buggy_precision_enables_equality` |
| `bug_precision_then_override` | [#216](https://github.com/Harvester57/Frama-C-verification/issues/216) | `parameters.ml:1369-1392` | `-eva-precision 1 -then -eva-slevel 10 -eva-precision 3`: slevel 35; an explicit `-eva-domains cvalue` gains equality | `refute_buggy_precision_overrides_user_option` |
| `bug_shift_lhs_message_direction` | [#217](https://github.com/Harvester57/Frama-C-verification/issues/217) | `alarmset.ml:296-297` | `a >> 1` with `-warn-right-shift-negative`: "invalid LHS operand for left shift" | `refute_buggy_shift_lhs_message_direction` |
| `bug_help_unknown_option` | [#218](https://github.com/Harvester57/Frama-C-verification/issues/218) | `parameters.ml:210-211` | help refers to the unknown option `-eva-equality-call` | `refute_buggy_help_unknown_option` |

`refute_buggy_precision_enables_equality` is stated on the witness-1 program of `EvaEqualityCoop.v` with the domain set that `-eva-precision 2` selects. The model has no state partitioning (`slevel`) or other precision options. The live witness is `diff/live/bug_precision3.c`.

Design witnesses, proved on the model but not shown reachable live:

- `eq_coop_compound_atom`: `inter Fwd none` on compound atoms.
- `hull_zero_test`: the kernel patch's hull-based zero test. It is a precision loss only, and the live probe N3 showed no difference.

A `realloc` variant of the symbolic-locations issue [#59](https://github.com/Harvester57/Frama-C-verification/issues/59) was found during patch validation and recorded there.

## The Drop-In Fix and Its Validation

[fix_198_and_adapters.patch](./patches/fix_198_and_adapters.patch) changes `verified_equality.ml` `coop_eval` to return `Alarmset.all`. The narrowed value is kept. It also corrects the stale `NOTES.md` row. Results:

| Check | Result |
|---|---|
| Track 1 replay | 54/54 (0 regressions) |
| Unified harness | 73/73, against a 72/73 baseline: the cross-layer `59-free-dangling` failure is fixed |
| Upstream ptests | 742/747 identical, as in the baseline |
| Controls | unchanged, including `Frama_C_show_each` values |

Under `cvalue,verified-equality` and under the full 4-domain stack:

- The three main #198 witnesses go from 0 to 1 alarm. The alarm on the equal pointer `p` is not re-emitted: after the first alarm the state is reduced, and the equality carries the reduction to `p`. This is sound, because the second alarm sits on the same UB path. Two independent pairs give 2 alarms, as cvalue does.
- The other variants and the silent-Bottom program go from 0 to 1, matching cvalue.
- `plugins/eva/tests/value/equality.c` gains 3 `\initialized(p)` alarms, at lines 74, 78 and 97 of `test_join`. They are **precision regressions** of the fix, not true positives:
  - On every path, `p` points to a single cell (`a`, `b` or `c`) that `*p = x` wrote before the read, so every read is initialized on every concrete path.
  - cvalue alone only sees a weak update of `{b, c}` and emits these 3 false alarms. Native equality legitimately proves them through `*p == x`.
  - `Alarmset.all` drops that proof, together with the unsound `Dangling` suppression. The validator records them by hand in `REVIEWED_FALSE_ALARMS` (`validate_patch.py`), and the report shows `precision_regressions: 3`.
  - The fix trades this precision for soundness. A finer fix could return, instead of `all`, the `Dangling` / `Uninitialized` statuses that the oracle computes for an equivalent lvalue of the class. It is neither implemented nor proved in this stage: `fixed_eq_coop_eval_preserves_alarms` covers only `Alarmset.all`.

## Reproducing Offline

All runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f`, with no bind mounts.

- **Proofs:**
  1. Build `eva-glue-rocq:local` from [docker/Dockerfile.rocq](./docker/Dockerfile.rocq).
  2. Copy `eva-glue-verified/` and `fval-verified/rocq/` into a container.
  3. Run `cd eva-glue-verified/rocq && bash verify.sh`. It prints `VERIFY PASSED: 6/6 gates.`
- **Differential suite:** run `pwsh eva-glue-verified/diff/run_diff.ps1` on the host. It drives one container on `framac-dropin-src:local` and rewrites [diff_report.json](./diff/diff_report.json).
- **Patch validation:** run `pwsh eva-glue-verified/patches/run_validation.ps1 -UnifiedWorktree .` (using the unified drop-in harness in [../dropin-integration/unified_patch/](../dropin-integration/unified_patch/)). It writes [patch_validation_report.json](./patches/patch_validation_report.json).
- **Interactive proof work:** use `.\tools\rocq_dev.ps1 init eva-glue -Image eva-glue-rocq:local`, then `check eva-glue <File.v>`, then `stop eva-glue`.
