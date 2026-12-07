# Verification Plan: Numerors_core (Eva Numerors Domain, `-eva-domains numerors`)

Status: **COMPLETED** (2026-12-07). Branch `feat/numerors-verified`, worktree `../Frama-C-Verification-numerors`.

## 1. Scope and Upstream Target

Targets: Frama-C `34.0~beta` in `framac-analysis:latest` and `master` `438c6df4` in `framac-master-audit:438c6df4`.

- `plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml` (703 LoC on `34.0~beta`, 710 on `master`) and `IEEE754_sig.ml` (228 LoC): the `IEEE754.Make` functor (real value, absolute error, relative error, reduced product, forward / backward transfers, casts, constants).
- `plugins/eva/src/values/non_integer_arithmetic/field_interval.ml` (109 LoC): `Field_interval.Make`, the interval abstraction over `Rational`.
- `plugins/eva/src/domains/numerors/value.ml` (139 LoC) and `domain.ml` (166 LoC): the Numerors value (builtins, widening), the model (`Rational` intervals, interaction modes), the `Reduce_Cast` product with Cvalue and the `Simple_memory` domain.
- `src/lib/arithmetic/rational.ml`: `log2`, `sqrt`, `represents`, reached only through Numerors.

`master` differs from `34.0~beta` in two places: `is_linear_exact` now calls a new `sterbenz_lemma` (a regression, #139), and `Rational.of_string` uses a regular-expression parser (literal parsing is upstream package 55, not this stage). BuiltinsFloat_core already verified `elementary` and `is_linear_exact` over the reals (#108, #109); this stage fixes both in its model and does not refile them.

## 2. Theory Composition

`NumerorsVerified` composes read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, with `Stdlib`, `Flocq 4.2.2` and `coq-compcert 3.18` (Track B, `numerors-rocq:local`, `RUN` layers identical to the siblings). The integer-to-float cast reads its range from an `IvalVerified` interval (`IvalSpec.itv`, the `Ival.min_and_max` of `Reduce_Cast`).

## 3. Rocq Modules (all under [numerors-verified/rocq/](../numerors-verified/rocq/))

1. [NumScalar.v](../numerors-verified/rocq/NumScalar.v): computable rationals (min / max / gcd normalisation), `pow2`, `floor (log2 q)`, a fuel-bounded integer square root, each related to `R` through `Q2R`.
2. [FieldInterval.v](../numerors-verified/rocq/FieldInterval.v): `Field_interval` with infinite bounds, lattice, `+ - * /`, `1/x`, `sqrt` bounds at the upstream precision, backward comparisons, absolute-value bounds; soundness of each.
3. [ErrorModel.v](../numerors-verified/rocq/ErrorModel.v): binary32 / binary64 Flocq rounding, the fixed `elementary` bound (smallest-normal thresholds, zero bound), Sterbenz on float bounds, the `master` variant, power-of-two scaling exact in the normal range, integer and binary32 representability.
4. [NumerorsValue.v](../numerors-verified/rocq/NumerorsValue.v): the reduced product `(exact, absolute, relative, format)` over pairs (real value, float value) and the sound `+ - * / neg sqrt`.
5. [NumerorsTransfer.v](../numerors-verified/rocq/NumerorsTransfer.v): casts, `Reduce_Cast` on an `IvalVerified` range, `Frama_C_double_interval`, constants, backward comparisons, join / inclusion / meet, widening with thresholds.
6. [NumerorsDomain.v](../numerors-verified/rocq/NumerorsDomain.v): the `Simple_memory` state (assignment, scope exit, formals, join, inclusion, `Mem_exec` reuse).
7. [NumerorsCompCertBridge.v](../numerors-verified/rocq/NumerorsCompCertBridge.v): CompCert `Float.add / sub / mul / div / sqrt / to_single / of_long` and `Float32.add / mul` equal Flocq's rounding (`B*_correct`, no mirror), and the Numerors transfers are sound on them end to end.
8. [UpstreamModels.v](../numerors-verified/rocq/UpstreamModels.v) and [NegativeWitnesses.v](../numerors-verified/rocq/NegativeWitnesses.v): faithful upstream decisions and the ten refutations with fixes.
9. [NumerorsApi.v](../numerors-verified/rocq/NumerorsApi.v), [Extract.v](../numerors-verified/rocq/Extract.v), [verify.sh](../numerors-verified/rocq/verify.sh): the 50-operation extraction and the 6 gates.

## 4. Live Bug Hunt and Differential Suite

Under [numerors-verified/diff/](../numerors-verified/diff/): C99 + MPFR oracle (4 builds), live reproducers with controls, seeded binary64 snippets checked against exact rational arithmetic, direct calls of `Rational`, `Field_interval.Make` and `IEEE754.Make` (with the Numerors model), and the extracted core on the same cases. Defects found and filed:

| Defect | Issue | Class | Versions |
| :--- | :--- | :--- | :--- |
| `bug_elementary_log2_zero` | [#130](https://github.com/Harvester57/Frama-C-verification/issues/130) | Crash (`Invalid_argument("0")`) | beta, master |
| `bug_pow2_scaling_underflow` | [#131](https://github.com/Harvester57/Frama-C-verification/issues/131) | Soundness | beta, master |
| `bug_backward_compare_on_reals` | [#132](https://github.com/Harvester57/Frama-C-verification/issues/132) | Soundness (reachable branch dead) | beta, master |
| `bug_int_to_float_cast_exact` | [#133](https://github.com/Harvester57/Frama-C-verification/issues/133) | Soundness | beta, master |
| `bug_sqrt_infinite_bound_hang` | [#134](https://github.com/Harvester57/Frama-C-verification/issues/134) | Non-termination | beta, master |
| `bug_sqrt_absolute_scale` | [#135](https://github.com/Harvester57/Frama-C-verification/issues/135) | Soundness (`none` / `relative`) | beta, master |
| `bug_double_interval_real_bounds` | [#136](https://github.com/Harvester57/Frama-C-verification/issues/136) | Soundness | beta, master |
| `bug_represents_double_rounding` | [#137](https://github.com/Harvester57/Frama-C-verification/issues/137) | Soundness | beta, master |
| `bug_cast_singleton_real_rounding` | [#138](https://github.com/Harvester57/Frama-C-verification/issues/138) | Soundness | beta, master |
| `bug_sterbenz_zero_endpoint` | [#139](https://github.com/Harvester57/Frama-C-verification/issues/139) | Soundness (regression) | master only |

Hunted without a new defect: `Field_interval` arithmetic, joins and meets on random bounded intervals (Part D3), and the undefined Zarith bounds of unbounded operands by inspection plus the Zarith probe (they turn into `top`, which is sound); `a_x_plus_b_y_over_x_plus_y` (extremes at the corners when `x + y` keeps its sign, `top` otherwise); `Rational.sqrt` bounds on finite rationals; the widening thresholds (sound because Eva widens `prev` against `join prev curr`); the `False` / representation meet (unreachable in the C programs tried); IEEE754 `+ - * /` on binary64 singletons in `[2^-20, 2^20]` (no violation); the exactness shortcuts read on the real values in `*` and `/` (same root cause as #109). Long double is analysed in the binary64 format with a warning (a documented limitation).

## 5. Exit Gates

- [x] `rocq/verify.sh`: 6 gates, `0` Admitted, `0` custom axioms, `Print Assumptions` on every `Theorem` (`89`), clean extraction byte-identical to the committed files.
- [x] `diff/run_diff.sh`: 5 parts, `passed: true` in [diff_report.json](../numerors-verified/diff/diff_report.json).
- [x] [README.md](../numerors-verified/README.md), [TCB_AUDIT.md](../numerors-verified/TCB_AUDIT.md), [test_numerors_verified.py](../numerors-verified/tests/test_numerors_verified.py) passing `pytest`, `ruff check`, `ruff format --check`, `mypy`.
- [x] No edits outside `numerors-verified/` and this plan.
