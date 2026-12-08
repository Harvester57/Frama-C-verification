# Verification Plan: `EvaGlue_core` (`eva-glue-verified/`)

## 1. Objective

Stage 36 closes the remaining soundness-critical slice of Frama-C Eva `35.0~~dev (Bromine)` (git `438c6df4c2`, image `framac-dropin-src:local`). It covers two parts:

- **The top-level glue of `plugins/eva/src/`:**
  - `alarmset.ml`, the `Alarmset` lattice;
  - `eval.ml`, the monads and flagged values;
  - the alarm emission formulas of `engine/evaluation.ml` and `domains/domain_product.ml`;
  - `domains/equality/equality_domain.ml` `coop_eval`;
  - `parameters.ml` and `Eva.ml`, including the `-eva-precision` meta-option and the kernel warning options Eva reads.
- **The unverified drop-in adapter boundary** of [../dropin-integration/](../dropin-integration/).

The stage also refutes issue #198 formally, fixes it in the drop-in adapter, and validates the fix end to end offline.

## 2. Upstream Findings (survey of `plugins/eva/src/`)

- **`Alarmset`.**
  - `t = Just m | AllBut m`. A missing alarm is `True` in `Just` and `Unknown` in `AllBut`; `none = Just {}` and `all = AllBut {}`.
  - `union`, `inter` and `combine` are instances of `merge ~combine f` (`alarmset.ml:112-145`). `inter s none = none` when `s` has no `False` entry, and is `Inconsistent` when it has one.
  - `combine` keeps one-sided entries verbatim.
- **Emission.**
  - For compound expressions, `Emitted(e) = inter (Fwd e) (inter_d extract_expr_d e)` (`evaluation.ml:886`).
  - For lvalues, `Emitted(lv) = combine (Loc lv) (close_dereference_alarms (inter_d extract_lval_d lv))` (`evaluation.ml:1139-1153`). Only the `Dangling` and `Uninitialized` statuses come from the domains.
  - The product of domains turns `Inconsistent` into `(Bottom, none)` (`domain_product.ml:59-60`).
- **`coop_eval`** (`equality_domain.ml:229-246`) returns `Alarmset.none` for every atom in an equality class. Equalities survive `free` and the end of the scope of a pointed local (`:528`, `kill Deleted` only for the dying variable).
- **Parameters.**
  - The arithmetic warnings (`-warn-signed-overflow` and the like) are kernel options; `-eva-warn-signed-overflow` does not exist.
  - `-eva-precision n` only sets tuning options. It enables `equality` from `n >= 2`.
  - Its `set` helper (`parameters.ml:1369-1392`) treats a value equal to the previous precision value as "not set by the user".
- **Drop-in adapters.**
  - Only two sites return `Alarmset.none`:
    - `verified_equality.ml:553`, a mirror of #198;
    - `verified_symbolic_locs.ml:644,655`, which mirrors upstream `symbolic_locs.ml` and is safe while every escape reaches `sl_remove_bases`.
  - Every other conversion was inventoried and stated as a lemma in [../eva-glue-verified/rocq/DropinAdapters.v](../eva-glue-verified/rocq/DropinAdapters.v):
    - G1 / G4 / S1, the address views and interning;
    - E5, the key injectivity of float and lvalue keys;
    - S6, bit-to-byte conversion;
    - T3 / T4, taint zones;
    - V1, `covers_base`;
    - FP, the fast path;
    - K1 / K4 / K7 / K8, the kernel conversions.

## 3. Architecture

| File | Content |
|---|---|
| `EvaGlueTypes.v` | statuses, alarm kinds, alarm maps |
| `EvaAlarmset.v` | lattice, merge, soundness of `union` / `inter` / `combine`, the #198 algebra |
| `EvaEvalMonad.v` | monads, flagged values, `close_dereference_alarms`, `indeterminate_copy`, product, emission formulas and their soundness |
| `EvaEqualityCoop.v` | collecting semantics with block liveness, equality domain, upstream and fixed `coop_eval`, witness programs |
| `EvaParameters.v` | kernel warnings, `-eva-precision` table and `set`, diagnostics |
| `DropinAdapters.v` | adapter boundary invariants |
| `EvaGlueCompCertBridge.v` | upstream CompCert 3.18 `Memory`, `Cop`, `Clight`, `ClightBigstep` |
| `NegativeWitnesses.v` | `refute_buggy_*` / `fixed_*` pairs and the `WITNESS` catalogue |
| `EvaGlueApi.v`, `Extract.v` | 54 extracted operations |

Every file stays under 1,500 lines: 2,584 lines in total.

## 4. Live Defects Refuted and Reproduced

| diff id | Issue | Rocq pair |
|---|---|---|
| `bug_eq_free` | #198 | `refute_buggy_eq_coop_eval_alarmset_none` / `fixed_eq_coop_eval_satisfies_spec`, general `fixed_eq_coop_eval_preserves_alarms` |
| `bug_eq_scope` | #198 | `refute_buggy_eq_coop_scope` / `fixed_eq_coop_scope_satisfies_spec` |
| `bug_59_free_dangling` | #198 | `refute_buggy_eq_coop_free_maybe` / `fixed_eq_coop_free_maybe_satisfies_spec` |
| `bug_eq_inconsistent_bottom` | #198 | `refute_buggy_eq_coop_inconsistent_bottom` / `fixed_eq_coop_inconsistent_bottom_satisfies_spec` |
| `bug_precision3` | #198 | `refute_buggy_precision_enables_equality` / `fixed_precision_enables_equality_satisfies_spec` |
| `bug_precision_then_override` | #216 | `refute_buggy_precision_overrides_user_option` / `fixed_precision_overrides_user_option_satisfies_spec` |
| `bug_shift_lhs_message_direction` | #217 | `refute_buggy_shift_lhs_message_direction` / `fixed_shift_lhs_message_direction_satisfies_spec` |
| `bug_help_unknown_option` | #218 | `refute_buggy_help_unknown_option` / `fixed_help_unknown_option_satisfies_spec` |

Design witnesses, not shown live:

- `eq_coop_compound_atom`
- `hull_zero_test`: candidate N3 of the adapter audit; the live probe showed no difference.

Alarm classes checked live with no soundness loss from `coop_eval`: `\initialized`, signed overflow, division by zero, shifts, non-finite floats, pointer comparison and subtraction, `realloc`, frees in callees or through function pointers, and `-eva-equality-through-calls` modes. On UB witnesses of these classes, cvalue and `cvalue,equality` report the same alarms.

`coop_eval` does remove `\initialized` alarms, but only legitimately: on the upstream test `equality.c` (`test_join`, lines 74, 78, 97), native equality proves 3 reads initialized that cvalue alone flags after a weak update. The `Alarmset.all` fix restores those 3 false alarms (section 6).

`refute_buggy_precision_enables_equality` is stated on the witness-1 program with the domain set of `-eva-precision 2`. The model has no state partitioning. The live witness is `bug_precision3.c`.

A `realloc` variant of the symbolic-locations issue #59 was recorded on #59.

## 5. Proof and Differential Plan

- **Proof gates.** `rocq/verify.sh` runs six gates:
  1. source hygiene;
  2. clean offline build;
  3. three-class `Print Assumptions` audit of every `Theorem`;
  4. extraction byte-identity and OCaml hygiene;
  5. shim byte-identity, compile, and a smoke test that exercises all 54 `api_*`;
  6. completeness of the witness catalogue against `diff_report.json`.

  A fixed theorem ends in `_satisfies_spec` or, for the general form, `_preserves_alarms`.
- **Differential suite.** `diff/run_diff.sh` has five parts:
  - A: C99 oracle;
  - B: live reproducers and controls;
  - C: seeded corpus comparing native, patched and model;
  - D: live `Eva__Alarmset` probe and structural signatures;
  - E: extracted replay and mutants.
- **Patch validation.** `patches/validate_patch.sh` covers:
  - Track 1, 54 cases;
  - the unified harness of `feat/unified-dropin`, 73 cases;
  - the upstream equality tests;
  - the adapter-audit candidates N1, N2 and N3.

## 6. Shipped Results and Plan Deviations

**Shipped results:**

- `verify.sh` passes 6/6 gates:
  - 86 theorems and 55 lemmas;
  - assumptions: 79 closed, 5 Reals only, 2 Reals plus the CompCert `Events` parameters (bridge only);
  - 0 `Admitted`, 0 custom axioms.
- `run_diff.sh` passes 5/5 parts:
  - 8/8 live defects reproduced, 8/8 controls OK;
  - Part C: 13 soundness misses for native `cvalue,equality`, 0 for the verified model and 0 for the patched drop-in. The extracted upstream model agrees with native `cvalue,equality` on 43/48 programs. It predicts 18 suppressions, which include all 13 native misses. In the 5 other programs native Eva keeps the alarm, because it drops equality classes that the pairwise-copy model keeps;
  - Part D: 58,968 / 58,968 lines agree. Only `Alarmset`, the warning defaults and the precision table are probed live; the emission formulas and `coop_eval` are pinned by structural signatures;
  - Part E: 30/30 mutants killed.
- Patch validation passes:
  - Track 1 54/54;
  - unified 73/73, against a 72/73 baseline;
  - 0 regressions;
  - 3 precision regressions: `equality.c` gains 3 `\initialized(p)` false alarms (lines 74, 78, 97), which native equality legitimately proved. A finer fix that transfers the statuses of an equivalent lvalue instead of returning `all` is left open; it is neither implemented nor proved.

**Deviations from the original plan:**

- **Warning options.** The `-eva-warn-*` arithmetic options named in the brief do not exist. They are kernel `-warn-*` options, and they are modelled as such.
- **Witness alarm counts.** The plan expected the three main witnesses to go from 0 to 2 alarms under the patched adapter; they go from 0 to 1. The alarm on the equal pointer is redundant: it lies on the same UB path, after the state reduction of the first alarm. Two independent pointer pairs give 2 alarms, as cvalue does.
- **Precision of the fix.** The plan expected the fix to preserve equality precision. It does on every control and every Track 1 and unified case, but not on upstream `equality.c`: `Alarmset.all` restores 3 `\initialized(p)` false alarms that native equality legitimately proved (lines 74, 78, 97). The shipped controls do not exercise this weak-update pattern.
- **Shims.** Floats are not extracted, so only `zarith_shim.ml` is shipped. `float_shim.ml` and `float_shim_stubs.c` are not linked.
- **Witness reclassification.** `eq_coop_inconsistent_bottom` started as a design witness. It was reclassified as a live bug after adapter-audit candidate N1 reproduced it.
