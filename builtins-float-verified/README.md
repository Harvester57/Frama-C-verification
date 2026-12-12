# Formally Verified `BuiltinsFloat_core` (Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 + C99 libm Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Transformers from abstract float values of the sibling float-interval stage to abstract float values, for single and double precision, with the libm function passed in as an argument, plus a wrapper that projects a Cvalue argument to a float value, bottom or a not-based-on-null marker. The split builtin works on a record of a finite integer list with an uninitialized flag, the watchpoint builtin is parametric in the state type, and the contract-only interval builtins return an optional integer pair or, for floats, an alarm or an abstract float.
>
> **Central types:** `fv` (definition, [`BuiltinsFloatApi.v`](./rocq/BuiltinsFloatApi.v)); `farg` (inductive type, `3` constructors, [`FloatBuiltinWrapper.v`](./rocq/FloatBuiltinWrapper.v)); `split_val` (record, `2` fields, [`SplitMiscBuiltins.v`](./rocq/SplitMiscBuiltins.v)); `fcontract` (inductive type, `2` constructors, [`SplitMiscBuiltins.v`](./rocq/SplitMiscBuiltins.v)).
>
> **Limits of the model:**
>
> - The libm functions are arguments supplied by the caller; the model does not define them. (`api_exp` in [`BuiltinsFloatApi.v`](./rocq/BuiltinsFloatApi.v))
> - Precision is single or double; no other floating-point format is a case. ([`BuiltinsFloatApi.v`](./rocq/BuiltinsFloatApi.v))
> - The split builtin operates on a record holding a finite list of integers and an uninitialized flag, not on an lvalue inside a memory state. (`split_val` in [`SplitMiscBuiltins.v`](./rocq/SplitMiscBuiltins.v))
> - The interval, float-interval and make-unknown builtins are modelled as contracts. ([`SplitMiscBuiltins.v`](./rocq/SplitMiscBuiltins.v))
>
> **Operations:** `33` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `3` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `13` class B, `19` class C; `1` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script did not pass on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)` (status `failed`); its committed report is from an earlier run ([details](../docs/TCB_AND_BRIDGES.md#replay-of-the-stage-scripts)). The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Verified stage for the Eva float builtins of Frama-C `34.0~beta` and the transformers they call, the split, watchpoint and miscellaneous Cvalue builtins, the contract-only interval and `make_unknown` builtins, and the rounding-error semantics of `IEEE754.ml` (Numerors). The theory `BuiltinsFloatVerified` composes read-only over `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, extracts to OCaml `5.5.2`, and is checked against live Frama-C and a six-way C99 oracle. Plan: [PLAN_BUILTINS_FLOAT_VERIFIED.md](../docs/PLAN_BUILTINS_FLOAT_VERIFIED.md). Trusted base: [TCB_AUDIT.md](./TCB_AUDIT.md).

---

## File Index

- **Image:** [Dockerfile.rocq](./docker/Dockerfile.rocq) (`builtins-float-rocq:local`, `RUN` layers identical to [model-verified](../model-verified/docker/Dockerfile.rocq)); offline runner [run_offline.sh](./docker/run_offline.sh).
- **Rocq theory (`5,649` LoC, `12` files, `84` Theorems + `187` Lemmas):**
  - [FloatBuiltinTypes.v](./rocq/FloatBuiltinTypes.v): libm argument types, Annex F premise vocabulary, total interval constructor, rank characterizations of the float order (`353` LoC).
  - [IEEE754Helpers.v](./rocq/IEEE754Helpers.v): `machine_epsilon` / `machine_delta` / `elementary` and `is_linear_exact` of `IEEE754.ml`, upstream and fixed, against Flocq (`210` LoC).
  - [PowParity.v](./rocq/PowParity.v): integer and parity tests on floats, upstream `split_by_parity` and `contains_finite_noninteger` with their cover theorems (`1,296` LoC).
  - [FloatBuiltins.v](./rocq/FloatBuiltins.v): exp, atan, log, log10, acos, asin, cos, sin, atan2, fabs transformers, the shared corner evaluation, and their soundness (`714` LoC).
  - [FloatPow.v](./rocq/FloatPow.v): upstream pow (sign split, corner evaluation on the even and odd boxes, non-integer specials) with the #106 fix, and its soundness (`751` LoC).
  - [FloatFmod.v](./rocq/FloatFmod.v): upstream fmod (`positive_fmod`, `is_fmod_continuous`) and its soundness, with the real semantics of division rounded toward zero and of floor (`701` LoC).
  - [FloatBuiltinWrapper.v](./rocq/FloatBuiltinWrapper.v): `arity1` / `arity2` / `remove_special_float` on Cvalue arguments, end-to-end floor/ceil/trunc/round (`346` LoC).
  - [SplitMiscBuiltins.v](./rocq/SplitMiscBuiltins.v): split cover preservation, watchpoints, abstract min/max, interval contracts, `make_unknown` (`366` LoC).
  - [BuiltinsFloatCompCertBridge.v](./rocq/BuiltinsFloatCompCertBridge.v): CompCert `Float`, `Float32`, `Values`, `Int64` bridge (`162` LoC).
  - [NegativeWitnesses.v](./rocq/NegativeWitnesses.v): refutations and fixes for #106-#110 (`245` LoC).
  - [BuiltinsFloatApi.v](./rocq/BuiltinsFloatApi.v), [Extract.v](./rocq/Extract.v) (generated by [gen_extract.py](./rocq/gen_extract.py)): 35-operation extraction API and the `Print Assumptions` audit.
- **Verification driver:** [verify.sh](./rocq/verify.sh), [sig_check.ml](./rocq/sig_check.ml), [reals_allowlist.txt](./rocq/reals_allowlist.txt), [rocq_report.json](./rocq/rocq_report.json).
- **Extraction and shims:** [builtins_float_core_rocq.ml](./rocq/extracted/builtins_float_core_rocq.ml) (`1,861` LoC), [builtins_float_core_rocq.mli](./rocq/extracted/builtins_float_core_rocq.mli) (`397` LoC), [zarith_shim.ml](./rocq/zarith_shim.ml), [float_shim.ml](./rocq/float_shim.ml), [float_shim_stubs.c](./rocq/float_shim_stubs.c) (byte-identical to fval-verified).
- **Differential suite:** [run_diff.sh](./diff/run_diff.sh), [c99_builtins_float_oracle.c](./diff/c99_builtins_float_oracle.c), [live/check_live.py](./diff/live/check_live.py) and the reproducers in [live/](./diff/live/), [seeded_snippets.py](./diff/seeded_snippets.py), [diff_probe.ml](./diff/diff_probe.ml), [diff_report.json](./diff/diff_report.json); libm premises of the precise transformers: [c99_transcendental_premises.c](./diff/c99_transcendental_premises.c), [run_premises.sh](./diff/run_premises.sh), [premises_report.json](./diff/premises_report.json).
- **Tests:** [test_builtins_float_verified.py](./tests/test_builtins_float_verified.py).

---

## What Is Proved

| Part | Statement (Rocq) | Axioms |
| :--- | :--- | :--- |
| fabs, sqrt | exact soundness against Flocq and CompCert `Float.abs` / `Float.sqrt` / `Float32.*`, end to end through the builtin wrapper on `Vfloat` / `Vsingle` (`compcert_builtin_*_sound`) | sqrt: `Stdlib.Reals` |
| floor, ceil, trunc, round | exact FvalVerified transformers, end to end through the builtin wrapper (`builtin_floor64_sound` ... `builtin_round64_sound`) | closed |
| next_float, prev_float | total-order successor and predecessor, adjacency (`api_next_float_adjacent`, `api_prev_float_adjacent`) | closed |
| exp, atan, log, log10, acos, asin | `approx_un_sound`, `log_aux_sound`, `acos_asin_sound`: sound for any libm that is monotone on its domain and NaN outside it | closed / constant 1 |
| cos, sin | upstream evaluation at the bounds (and +0) on `(-sec, sec)`, `[-1, 1]` elsewhere, sound for any libm monotone on each side of 0 there (`cos_sin_sound`, `cos_sin_window`) | constant 1 |
| atan2 | upstream corner evaluation in binary64 when the first argument does not cross the x-axis, sound for a separately monotone atan2 (`atan2_sound`); `[-pi_up, pi_up]` in binary32 | closed |
| pow | `pow_sound`: upstream corner evaluation on the sign-split base and the parity-split exponent, sound for a separately monotone pow (`pow_mono_spec`); keeps pow(x, +-0) = 1 and pow(+1, y) = 1 for NaN operands (#106) | real value of a float |
| fmod | `fmod_sound`: upstream `positive_fmod` on the sign-split base (identity when x < y, remainders of the bounds when `is_fmod_continuous`, `[+0, min x (prev y)]` otherwise), sound for any exact libm fmod; `floor_div_ZR` proves that `is_fmod_continuous` fixes `trunc(x / y)` on the box | real value of a float |
| domain and alarm guards | negative sqrt / log, out-of-range asin / acos, infinite cos / sin, NaN propagation, `remove_special_float` in the three `-warn-special-float` modes (`remove_special_sound`, `arity1_sound`, `arity2_sound`) | closed |
| pointer / garbled / bottom arguments | topified or no state (`builtin_arity1_address_topified`, `builtin_arity1_bottom_empty`) | closed |
| `Frama_C_interval`, `Frama_C_float_interval`, `Frama_C_double_interval` | contract soundness with the IEEE comparisons of ACSL (`0.0 <= -0.0` holds, both zeros kept, `float_interval_contract_signed_zeros`), inverted bounds rejected, NaN bounds unconstrained | closed |
| `Frama_C_make_unknown` | every store of initialized bits allowed by the contract is in the concretization (`make_unknown_sound`, via ModelVerified `m_add_binding_sound`) | closed |
| split | `join (split s) = s` (`split_v_join_equal`), cover, inclusion, flags preserved, no crash for any level | closed |
| IEEE754 error semantics | fixed `elementary` bound and float-bound Sterbenz test sound against Flocq rounding | `Stdlib.Reals` |

The libm is never postulated: the transformers take it as an argument, and the Annex F facts are explicit premises, checked on the run-time libm by the oracle (see [TCB_AUDIT.md](./TCB_AUDIT.md)).

---

## Summary of Results

Metrics from [rocq_report.json](./rocq/rocq_report.json) and [diff_report.json](./diff/diff_report.json), produced offline (`--network=none`) in `builtins-float-rocq:local` and `framac-analysis:latest`:

[diff_report.json](./diff/diff_report.json) (Parts A-E) was produced before cos, sin, atan2, pow and fmod mirrored upstream: its precision counts (`live_tighter`) predate that change, and `framac-analysis:latest` was not available to refresh it. The end-to-end comparison with upstream for these transformers is Track 2 of [dropin-integration](../dropin-integration/README.md) (`671/671` upstream Eva tests byte-identical, [kernel_dropin_report.json](../dropin-integration/reports/kernel_dropin_report.json)).

| Layer | Result | Metric |
| :--- | :--- | :--- |
| Rocq proof suite | PASS | `271` proved statements (`84` Theorems + `187` Lemmas), `5,649` LoC, `0` Admitted, `0` custom axioms, clean multi-theory build in `40.9s` |
| `Print Assumptions` audit | PASS | `84/84` theorems: `52` closed, `32` `Stdlib.Reals`-only (listed and justified), `0` unexpected axioms |
| Extraction | PASS | `35` operations + `api_exported_ops`; `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs; byte-identical to the committed files |
| Signature and smoke checks | PASS | `BUILTINS_FLOAT_CORE` signature, witnesses of #106, #107, #110, wrapper, fmod, contracts |
| Premises of the precise cos, sin, atan2, pow, fmod | PASS | `13` families, `29,586,253` checks on glibc `2.41`, `0` violations, `6` builds byte-identical ([premises_report.json](./diff/premises_report.json)) |
| Part A, C99 oracle | PASS | `6` builds byte-identical on `8,824` lines; `14` Annex F premise families (including `3.2M` adjacent-float monotonicity pairs), `0` violations |
| Part B, live reproducers | PASS | `5/5` reproduced on Frama-C `34.0~beta` |
| Part C, seeded snippets | PASS | `40` programs, `232` builtin calls, `1,160` concrete results: `0` crashes, `0` soundness failures |
| Part E, other extracted operations | PASS | `124,884` checks, `0` failures: next/prev float against a bit-level successor (`8,096`), interval contract against IEEE comparison (`3,522`), split cover and inclusion for levels up to `2^63 - 1` (`35,567`), watchpoints and min/max (`1,804`), `remove_special` in the three modes (`75,895`) |
| Parts D-E, direct checks and extraction | PASS | `79,898` cases, `3,533,017` samples (binary64 random, binary32 and binary64 oracle points): live `Fval` unsound only on the `400` samples of #106, `0` unexplained; extraction `0` unsound, `0` crashes; precision: `69,782` equal, `1,847` extraction tighter, `8,212` live tighter, `57` incomparable |

---

## Frama-C 34.0~beta Defects Found

Each defect is refuted in [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (`refute_buggy_*`), its fix is proved (`fixed_*_satisfies_spec`), and it is reproduced live in Part B.

1. **`bug_pow_nan_special_values`, [#106](https://github.com/Harvester57/Frama-C-verification/issues/106), soundness** (`float_interval.ml:918-929`). `pow` returns NaN only when one operand is NaN-only, dropping pow(NaN, +-0) = 1 and pow(+1, NaN) = 1. Live (`-warn-special-float none`): `pow(NAN, [0..1])` and `pow([0.5..1], NAN)` give `NaN`, the `r == 1.0` branches are dead, gcc reaches both.
2. **`bug_split_level_overflow`, [#107](https://github.com/Harvester57/Frama-C-verification/issues/107), crash** (`builtins_split.ml:159-171`). A split level `>= 2^62` escapes `Z.to_int`; Frama-C exits with code `125`.
3. **`bug_ieee754_elementary_threshold`, [#108](https://github.com/Harvester57/Frama-C-verification/issues/108), soundness** (`IEEE754.ml:176-193`). `machine_epsilon` / `machine_delta` compare with `2^-53` instead of the smallest normal, so results below `2^-53` get no rounding error. Live (Numerors): `1e-20 * 3.0` is claimed to have absolute error `-1.645e-36`; the true error is `-3.150e-36`.
4. **`bug_ieee754_exactness_on_reals`, [#109](https://github.com/Harvester57/Frama-C-verification/issues/109), soundness** (`IEEE754.ml:381-394`). The Sterbenz / zero-operand test reads real values instead of floating-point values. Live (Numerors): `1e10 + (0.1 - (double)0.1f)` is claimed to have absolute error `-1.49e-9`; the result is exactly `1e10`, error `0`.
5. **`bug_watch_outside_fatal`, [#110](https://github.com/Harvester57/Frama-C-verification/issues/110), crash** (`builtins_watchpoint.ml:36-51`, `builtins.ml:301-303`). A non-constant watchpoint size is reported as an internal fatal error (exit `4`). Low priority.

---

## Reproducible Commands

From the repository root (Git Bash or any POSIX shell; Docker Desktop running):

```sh
docker build -f builtins-float-verified/docker/Dockerfile.rocq -t builtins-float-rocq:local builtins-float-verified/docker
EXPECT_COMMITTED_EXTRACTION=1 sh builtins-float-verified/docker/run_offline.sh verify
sh builtins-float-verified/docker/run_offline.sh diff
sh builtins-float-verified/diff/run_premises.sh   # in an offline image with gcc and clang (framac-dropin-src:local)
python -m pytest builtins-float-verified/tests -q
python -m ruff check builtins-float-verified
python -m ruff format --check builtins-float-verified
python -m mypy builtins-float-verified/tests
```

Docker integration tests: set `FRAMAC_DOCKER_TESTS=1` before `pytest`.
