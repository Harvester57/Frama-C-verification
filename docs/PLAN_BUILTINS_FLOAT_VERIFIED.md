# Verification Plan: BuiltinsFloat_core (Eva Float, Split, Watchpoint and Misc Builtins, IEEE754 Error Semantics)

Status: **COMPLETED** (2026-12-07). Branch `claude/builtins-float-verified`, worktree `../Frama-C-Verification-builtins-float`.

## 1. Scope and Upstream Target

Target: Frama-C `34.0~beta` in `framac-analysis:latest` (`/home/opam/.opam/5.5/lib/frama-c-eva/core/`):

- `values/non_integer_arithmetic/IEEE754.ml` (703 LoC): the `IEEE754.Make` functor (real value, absolute error, relative error), instantiated by the Numerors domain. Modelled: `machine_epsilon`, `machine_delta`, `elementary`, `is_linear_exact`.
- `domains/cvalue/builtins_float.ml` (119 LoC): `Frama_C_<f>` for `cos sin acos asin atan log log10 exp sqrt floor ceil trunc round` and `atan2 pow fmod`, double and float variants, through the kernel transformers of `float_interval.ml` and `fc_float.ml` (`next_float`, `prev_float`).
- `domains/cvalue/builtins.ml` (303 LoC), `builtins_split.ml` (181 LoC), `builtins_misc.ml` (42 LoC), `builtins_watchpoint.ml` (121 LoC): dispatch, `Frama_C_builtin_split` / `_pointer` / `_all`, `Frama_C_abstract_min` / `_max` / `_cardinal`, `Frama_C_assert`, `Frama_C_watch_value` / `_cardinal`.
- Contract-only in 34.0~beta (`__fc_builtin.h`): `Frama_C_interval`, `Frama_C_float_interval`, `Frama_C_double_interval`, `Frama_C_make_unknown`.

Reading of the brief against the sources: `IEEE754.ml` is the Numerors error functor rather than bit-level utilities, `fabs` is not a registered builtin, the interval and `make_unknown` builtins are ACSL contracts, and `Frama_C_show_each` lives in `transfer_stmt.ml`. Each file is modelled as it is (details in [TCB_AUDIT.md](../builtins-float-verified/TCB_AUDIT.md)).

## 2. Theory Composition

`BuiltinsFloatVerified` composes read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, with `Stdlib`, `Flocq 4.2.2` and `coq-compcert 3.18` (Track B, `builtins-float-rocq:local`). The libm is never postulated: transformers take it as an argument and theorems carry the C99 Annex F facts as premises.

## 3. Rocq Modules (all under [builtins-float-verified/rocq/](../builtins-float-verified/rocq/))

1. [FloatBuiltinTypes.v](../builtins-float-verified/rocq/FloatBuiltinTypes.v): libm argument types, Annex F premise vocabulary, total interval constructor, integer-rank characterizations of the float order.
2. [IEEE754Helpers.v](../builtins-float-verified/rocq/IEEE754Helpers.v): upstream and fixed `machine_epsilon` / `machine_delta` / `elementary`, fixed bound proved against Flocq's half-ulp error; Sterbenz exactness on floating-point bounds proved against Flocq's `sterbenz`.
3. [FloatBuiltins.v](../builtins-float-verified/rocq/FloatBuiltins.v): exp, atan, log, log10, acos, asin, cos, sin, pow (upstream shape and fix), atan2, fmod (sign and bounds), fabs.
4. [FloatBuiltinWrapper.v](../builtins-float-verified/rocq/FloatBuiltinWrapper.v): `arity1`, `arity2`, `remove_special_float` on CvalueVerified `cval`s, double and float.
5. [SplitMiscBuiltins.v](../builtins-float-verified/rocq/SplitMiscBuiltins.v): split cover preservation, watchpoints, abstract min/max, interval contracts, `make_unknown` through `m_add_binding_sound`.
6. [BuiltinsFloatCompCertBridge.v](../builtins-float-verified/rocq/BuiltinsFloatCompCertBridge.v): fabs/sqrt against `Float`, `Float32`, `Values`; split crash reachable from `Int64`; `next_float` / `prev_float` adjacency.
7. [NegativeWitnesses.v](../builtins-float-verified/rocq/NegativeWitnesses.v): refutations and fixes for #106-#110.
8. [BuiltinsFloatApi.v](../builtins-float-verified/rocq/BuiltinsFloatApi.v), [Extract.v](../builtins-float-verified/rocq/Extract.v), [verify.sh](../builtins-float-verified/rocq/verify.sh): 35-operation extraction and the 6 gates.

## 4. Live Bug Hunt and Differential Suite

Under [builtins-float-verified/diff/](../builtins-float-verified/diff/): C99 oracle (6 builds), live reproducers, seeded snippets, direct checks of `Fval` (binary64 random, binary32 / binary64 oracle points), Part E on the extraction. Defects found and filed:

| Defect | Issue | Class |
| :--- | :--- | :--- |
| `bug_pow_nan_special_values` | [#106](https://github.com/Harvester57/Frama-C-verification/issues/106) | Soundness (`-warn-special-float none`) |
| `bug_split_level_overflow` | [#107](https://github.com/Harvester57/Frama-C-verification/issues/107) | Crash (uncaught `Z.Overflow`) |
| `bug_ieee754_elementary_threshold` | [#108](https://github.com/Harvester57/Frama-C-verification/issues/108) | Soundness (Numerors) |
| `bug_ieee754_exactness_on_reals` | [#109](https://github.com/Harvester57/Frama-C-verification/issues/109) | Soundness (Numerors) |
| `bug_watch_outside_fatal` | [#110](https://github.com/Harvester57/Frama-C-verification/issues/110) | Crash (user input reported as internal fatal) |

Hunted without a defect: ulp-level monotonicity of the libm (3.2M adjacent pairs); signed zeros in `sqrt`, `atan2`, `fmod`, `floor`/`ceil`/`trunc`/`round`; subnormals; `binary32` versus `binary64` (all oracle points of every `f` function); `fmod(x, 0)`, `fmod(inf, y)`; `sin`/`cos` of `1e20` and near `pi/2`; inverted and NaN bounds of the interval builtins (preconditions reject them); `make_unknown` out of bounds, on `const` and on imprecise pointers; `split` with `-eva-slevel` on integers, pointers, floats and partially initialized values; pointer, garbled and bottom arguments of the float builtins.

## 5. Exit Gates

- [x] `rocq/verify.sh`: 6 gates, `0` Admitted, `0` custom axioms, `Print Assumptions` on every `Theorem` (`72`), clean extraction byte-identical to the committed files.
- [x] `diff/run_diff.sh`: 5 parts, `passed: true` in [diff_report.json](../builtins-float-verified/diff/diff_report.json).
- [x] [README.md](../builtins-float-verified/README.md), [TCB_AUDIT.md](../builtins-float-verified/TCB_AUDIT.md), [test_builtins_float_verified.py](../builtins-float-verified/tests/test_builtins_float_verified.py) passing `pytest`, `ruff check`, `ruff format --check`, `mypy`.
- [x] No edits outside `builtins-float-verified/` and this plan.
