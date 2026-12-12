# Formally Verified `Numerors_core` (Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 + C99/MPFR Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A value is top, the false marker or a record of an interval for the real value, an interval for the absolute error, an interval for the relative error and a format; intervals have optional rational bounds. The domain state is a list binding integer variable identifiers to values.
>
> **Central types:** `value` (inductive type, `3` constructors, [`NumerorsValue.v`](./rocq/NumerorsValue.v)); `repr` (record, `4` fields, [`NumerorsValue.v`](./rocq/NumerorsValue.v)); `itv` (record, `2` fields, [`FieldInterval.v`](./rocq/FieldInterval.v)); `env` (definition, [`NumerorsDomain.v`](./rocq/NumerorsDomain.v)).
>
> **Limits of the model:**
>
> - Interval bounds are optional rationals; the real-number definitions of the error model are proof-only and are not extracted. ([`NumerorsApi.v`](./rocq/NumerorsApi.v))
> - Formats are single and double precision only. (`fmt` in [`ErrorModel.v`](./rocq/ErrorModel.v))
> - The domain state binds a variable identifier to one value; offsets inside a variable are not modelled. (`env` in [`NumerorsDomain.v`](./rocq/NumerorsDomain.v))
> - There is no expression type; value operations are addition, subtraction, multiplication, division, negation, square root, casts, a double-interval builtin, constants, backward comparisons and lattice operations. (`api_value_add` in [`NumerorsApi.v`](./rocq/NumerorsApi.v))
>
> **Operations:** `45` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `6` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `3` class A1, `10` class B, `30` class C; `2` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `3` of the operations that analyses call received the same arguments in every counted call.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script did not pass on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)` (status `failed`); its committed report is from an earlier run ([details](../docs/TCB_AND_BRIDGES.md#replay-of-the-stage-scripts)). The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Verified stage for the Eva Numerors domain (`-eva-domains numerors`) of Frama-C `34.0~beta` and `master` `438c6df4`: `Field_interval` over rationals, the `IEEE754.Make` rounding-error semantics (real value, absolute error, relative error), the Numerors value and its builtins, the `Reduce_Cast` product with Cvalue and the `Simple_memory` domain. The theory `NumerorsVerified` composes read-only over `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, is linked to upstream CompCert `Floats` and Flocq `Binary` with no mirror, extracts to OCaml `5.5.2`, and is checked against live Frama-C, a C99 + MPFR oracle and the live Eva modules. Plan: [PLAN_NUMERORS_VERIFIED.md](../docs/PLAN_NUMERORS_VERIFIED.md). Trusted base: [TCB_AUDIT.md](./TCB_AUDIT.md).

---

## File Index

- **Image:** [Dockerfile.rocq](./docker/Dockerfile.rocq) (`numerors-rocq:local`, `RUN` layers identical to [model-verified](../model-verified/docker/Dockerfile.rocq)); offline runner [run_offline.sh](./docker/run_offline.sh) (`verify`, `diff`, `live-master`).
- **Rocq theory (`3,294` LoC, `11` files, `89` Theorems + `114` Lemmas):**
  - [NumScalar.v](./rocq/NumScalar.v): computable rationals, `pow2`, `floor (log2 q)`, integer square root, with their real-number specifications (`280` LoC).
  - [FieldInterval.v](./rocq/FieldInterval.v): `Field_interval` (lattice, arithmetic, square-root bounds, backward comparisons, absolute-value bounds) and its soundness (`437` LoC).
  - [ErrorModel.v](./rocq/ErrorModel.v): binary32 / binary64 rounding, fixed `elementary`, Sterbenz on float bounds, the `master` variant, power-of-two scaling, representability (`270` LoC).
  - [NumerorsValue.v](./rocq/NumerorsValue.v): the reduced product and the sound `+ - * / neg sqrt` (`363` LoC).
  - [NumerorsTransfer.v](./rocq/NumerorsTransfer.v): casts, `Reduce_Cast`, `Frama_C_double_interval`, constants, backward comparisons, lattice, widening (`441` LoC).
  - [NumerorsDomain.v](./rocq/NumerorsDomain.v): `Simple_memory` state transfers and `Mem_exec` reuse (`157` LoC).
  - [NumerorsCompCertBridge.v](./rocq/NumerorsCompCertBridge.v): CompCert `Float` / `Float32` operations equal Flocq's rounding; end-to-end soundness of the transfers on them (`190` LoC).
  - [UpstreamModels.v](./rocq/UpstreamModels.v), [NegativeWitnesses.v](./rocq/NegativeWitnesses.v): faithful upstream decisions, refutations and fixes for #130-#139 (`191` + `597` LoC).
  - [NumerorsApi.v](./rocq/NumerorsApi.v), [Extract.v](./rocq/Extract.v) (generated by [gen_extract.py](./rocq/gen_extract.py)): 50-operation extraction API and the `Print Assumptions` audit.
- **Verification driver:** [verify.sh](./rocq/verify.sh), [sig_check.ml](./rocq/sig_check.ml), [reals_allowlist.txt](./rocq/reals_allowlist.txt), [rocq_report.json](./rocq/rocq_report.json).
- **Extraction and shims:** [numerors_core_rocq.ml](./rocq/extracted/numerors_core_rocq.ml) (`1,715` LoC), [numerors_core_rocq.mli](./rocq/extracted/numerors_core_rocq.mli) (`380` LoC), [zarith_shim.ml](./rocq/zarith_shim.ml), [float_shim.ml](./rocq/float_shim.ml), [float_shim_stubs.c](./rocq/float_shim_stubs.c) (byte-identical to fval-verified).
- **Differential suite:** [run_diff.sh](./diff/run_diff.sh), [c99_numerors_oracle.c](./diff/c99_numerors_oracle.c), [live/check_live.py](./diff/live/check_live.py) and the reproducers in [live/](./diff/live/), [seeded_snippets.py](./diff/seeded_snippets.py), [diff_probe.ml](./diff/diff_probe.ml), [diff_report.json](./diff/diff_report.json).
- **Tests:** [test_numerors_verified.py](./tests/test_numerors_verified.py).

---

## What Is Proved

| Part | Statement (Rocq) | Axioms |
| :--- | :--- | :--- |
| Field_interval | every operation contains the real results of its operands, joins contain both sides, meets keep common points and are bottom only when disjoint, backward comparisons keep every compatible point (`add_sound` ... `backward_ge_sound`) | `Stdlib.Reals` |
| Square-root bounds | `lower^2 <= q < upper^2` for the one-step bisection, any `q >= 0` (`qsqrt_bounds_sound`); terminates on unbounded intervals | `Stdlib.Reals` |
| Elementary error | `|rnd x - x| <= elem_bound l u` for `l <= |x| <= u`, including `u = 0` (`elem_bound_sound`, `elementary_abs_sound`) | `Stdlib.Reals` |
| Exactness | Sterbenz on float bounds (`linear_exact_sound`), power-of-two scaling in the normal range (`pow2_scaling_exact`), integer and binary32 representability | `Stdlib.Reals` |
| Values | `(x1 op x2, rnd (f1 op f2))` is abstracted by `op_v v1 v2` for `+ - * /`, `(sqrt x, rnd (sqrt f))` by `sqrt_v v`, `(-x, -f)` by `neg_v v` | `Stdlib.Reals` |
| Transfers | casts, `Reduce_Cast` on an `IvalVerified` range, `Frama_C_double_interval`, constants, backward `<=` / `=`, join, inclusion, meet, widening | `Stdlib.Reals` |
| Domain | assignment, scope exit, formals, join, inclusion, `Mem_exec` reuse | `Stdlib.Reals` |
| CompCert | `B2R (Float.add x y) = rnd (B2R x + B2R y)` without overflow, likewise `sub`, `mul`, `div`, `sqrt`, `to_single`, `of_long`, `Float32.add`, `Float32.mul`; the Numerors transfers are sound on them | `Stdlib.Reals` |
| Witnesses | ten refutations of the upstream decisions and ten fixed theorems | `2` closed, the rest `Stdlib.Reals` |

---

## Summary of Results

Metrics from [rocq_report.json](./rocq/rocq_report.json) and [diff_report.json](./diff/diff_report.json), produced offline (`--network=none`) in `numerors-rocq:local` and `framac-analysis:latest`:

| Layer | Result | Metric |
| :--- | :--- | :--- |
| Rocq proof suite | PASS | `203` proved statements (`89` Theorems + `114` Lemmas), `3,294` LoC, `0` Admitted, `0` custom axioms, clean multi-theory build in `41.9s` |
| `Print Assumptions` audit | PASS | `89/89` theorems: `2` closed, `87` `Stdlib.Reals`-only (listed), `0` unexpected axioms |
| Extraction | PASS | `50` operations + `api_exported_ops`; `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs; byte-identical to the committed files |
| Signature and smoke checks | PASS | `NUMERORS_CORE` signature; the ten witnesses replayed on the extraction |
| Part A, C99 + MPFR oracle | PASS | `4` builds byte-identical on `8,012` lines; `8,000` rounding errors (binary64 and binary32) computed by error-free transformations and by MPFR at 256 bits, `0` mismatches; the C premises of the `10` witnesses hold |
| Part B, live reproducers | PASS | `12/12` cases as expected on Frama-C `34.0~beta`: `11` reproduced (#130-#138), #139 sound (master-only regression), every control sound |
| Part C, seeded snippets | PASS | `40` programs, `251` variables checked against exact rationals: `0` crashes, `0` unexplained failures; the `6` violations all fall under tracked defects (#108, #109 family, #130) |
| Parts D-E, direct checks and extraction | PASS | live `Rational`, `Field_interval.Make` and `IEEE754.Make` (Numerors model): `300` square roots, `3,000` random interval cases x `5` operations (`0` unsound upstream or extracted, extraction equal to upstream in all `15,000`), `3,000` binary64 singleton operations (`0` unsound upstream or extracted); #130, #131, #132, #135, #138 reproduced at the API level and fixed on the extraction, #139 sound on `34.0~beta` |

---

## Frama-C Defects Found

Each defect is refuted in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (`refute_buggy_*`), its fix is proved (`fixed_*_satisfies_spec`), and it is reproduced live in Part B. All reproduce on `34.0~beta` and `master` `438c6df4`, except #139 (`master` only).

1. **`bug_elementary_log2_zero`, [#130](https://github.com/Harvester57/Frama-C-verification/issues/130), crash** (`IEEE754.ml:217-226`, `rational.ml` `log2`). An operation whose float operands give an exact zero (an underflowed literal: `double x = 1e-400; x * 3.0`) calls `Rational.log2 0`; Frama-C stops with `Invalid_argument("0")`, exit `125`.
2. **`bug_pow2_scaling_underflow`, [#131](https://github.com/Harvester57/Frama-C-verification/issues/131), soundness** (`IEEE754.ml:444-450`, `470-476`). Multiplying or dividing by a power of two is taken as exact even when the result is subnormal: `2^-1074 * 0.5` is `+0`, Numerors keeps `2^-1075` with error `0`.
3. **`bug_backward_compare_on_reals`, [#132](https://github.com/Harvester57/Frama-C-verification/issues/132), soundness** (`IEEE754.ml:651-671`). Comparisons reduce the real values instead of the floats: with `a = 1e16 + 1.0` (float `1e16`), the `else` branch of `a > b` and of `a != b` is dead and `main` is reported non-terminating.
4. **`bug_int_to_float_cast_exact`, [#133](https://github.com/Harvester57/Frama-C-verification/issues/133), soundness** (`domain.ml:127-140`). `Reduce_Cast` gives integer-to-float casts a zero error: `(float)16777217` is `16777216`, Numerors claims error `0`.
5. **`bug_sqrt_infinite_bound_hang`, [#134](https://github.com/Harvester57/Frama-C-verification/issues/134), non-termination** (`rational.ml` `sqrt`). `Rational.sqrt +inf` never stops; `sqrt` after a widened loop, or simply `sqrt(x * 3.0)` with `x` in `[0, 1]` (relative error `[-inf .. inf]`), hangs the analysis.
6. **`bug_sqrt_absolute_scale`, [#135](https://github.com/Harvester57/Frama-C-verification/issues/135), soundness** (`IEEE754.ml:348-352`). Under `-eva-numerors-interaction none` / `relative`, the propagated error of `sqrt` is scaled by `x` instead of `sqrt(x)`: `sqrt(1.000001 - 1.0)` gets `-4.1e-17` for a true error of `-4.1133e-14`.
7. **`bug_double_interval_real_bounds`, [#136](https://github.com/Harvester57/Frama-C-verification/issues/136), soundness** (`value.ml:41-42`). `Frama_C_double_interval` uses the real values of its arguments: with an upper bound `(double)0.1f`, every result above `0.1` is excluded.
8. **`bug_represents_double_rounding`, [#137](https://github.com/Harvester57/Frama-C-verification/issues/137), soundness** (`rational.ml` `represents`). binary32 constants are rounded through binary64: `1.00000005960464477539062500000000001f` is `1 + 2^-23`, Numerors places it at `1.0`.
9. **`bug_cast_singleton_real_rounding`, [#138](https://github.com/Harvester57/Frama-C-verification/issues/138), soundness** (`IEEE754.ml:601-611`, `637-640`). The double-to-float cast of a singleton rounds the real value and drops the accumulated error (`9.3e-11` claimed, `1.49e-9` true).
10. **`bug_sterbenz_zero_endpoint`, [#139](https://github.com/Harvester57/Frama-C-verification/issues/139), soundness, `master` regression** (`IEEE754.ml:375-395` on `master`). The new `sterbenz_lemma` takes an interval endpoint at `0` for a zero operand: `[0, 4] - [0, 1]` is declared exact on `master`; `34.0~beta` is sound.

The exactness shortcuts of `*` and `/` (`is_power_of_two`, `is_zero`) also read the real values: same root cause as #109, cross-referenced there and fixed by the same verified decision.

---

## Reproducible Commands

From the repository root (Git Bash or any POSIX shell; Docker Desktop running):

```sh
docker build -f numerors-verified/docker/Dockerfile.rocq -t numerors-rocq:local numerors-verified/docker
EXPECT_COMMITTED_EXTRACTION=1 sh numerors-verified/docker/run_offline.sh verify
sh numerors-verified/docker/run_offline.sh diff
sh numerors-verified/docker/run_offline.sh live-master   # needs framac-master-audit:438c6df4
python -m pytest numerors-verified/tests -q
python -m ruff check numerors-verified
python -m ruff format --check numerors-verified
python -m mypy numerors-verified/tests
```

Docker integration tests: set `FRAMAC_DOCKER_TESTS=1` before `pytest`.
