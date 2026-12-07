# Formally Verified `BuiltinsFloat_core` (Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 + C99 libm Oracle)

Verified stage for the Eva float builtins of Frama-C `34.0~beta` and the transformers they call, the split, watchpoint and miscellaneous Cvalue builtins, the contract-only interval and `make_unknown` builtins, and the rounding-error semantics of `IEEE754.ml` (Numerors). The theory `BuiltinsFloatVerified` composes read-only over `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified`, extracts to OCaml `5.5.2`, and is checked against live Frama-C and a six-way C99 oracle. Plan: [PLAN_BUILTINS_FLOAT_VERIFIED.md](../docs/PLAN_BUILTINS_FLOAT_VERIFIED.md). Trusted base: [TCB_AUDIT.md](./TCB_AUDIT.md).

---

## File Index

- **Image:** [Dockerfile.rocq](./docker/Dockerfile.rocq) (`builtins-float-rocq:local`, `RUN` layers identical to [model-verified](../model-verified/docker/Dockerfile.rocq)); offline runner [run_offline.sh](./docker/run_offline.sh).
- **Rocq theory (`2,999` LoC, `9` files, `66` Theorems + `79` Lemmas):**
  - [FloatBuiltinTypes.v](./rocq/FloatBuiltinTypes.v): libm argument types, Annex F premise vocabulary, total interval constructor, rank characterizations of the float order (`353` LoC).
  - [IEEE754Helpers.v](./rocq/IEEE754Helpers.v): `machine_epsilon` / `machine_delta` / `elementary` and `is_linear_exact` of `IEEE754.ml`, upstream and fixed, against Flocq (`210` LoC).
  - [FloatBuiltins.v](./rocq/FloatBuiltins.v): exp, atan, log, log10, acos, asin, cos, sin, pow, atan2, fmod, fabs transformers and their soundness (`945` LoC).
  - [FloatBuiltinWrapper.v](./rocq/FloatBuiltinWrapper.v): `arity1` / `arity2` / `remove_special_float` on Cvalue arguments (`295` LoC).
  - [SplitMiscBuiltins.v](./rocq/SplitMiscBuiltins.v): split cover preservation, watchpoints, abstract min/max, interval contracts, `make_unknown` (`309` LoC).
  - [BuiltinsFloatCompCertBridge.v](./rocq/BuiltinsFloatCompCertBridge.v): CompCert `Float`, `Float32`, `Values`, `Int64` bridge (`162` LoC).
  - [NegativeWitnesses.v](./rocq/NegativeWitnesses.v): refutations and fixes for #106-#110 (`244` LoC).
  - [BuiltinsFloatApi.v](./rocq/BuiltinsFloatApi.v), [Extract.v](./rocq/Extract.v): 35-operation extraction API and the `Print Assumptions` audit.
- **Verification driver:** [verify.sh](./rocq/verify.sh), [sig_check.ml](./rocq/sig_check.ml), [reals_allowlist.txt](./rocq/reals_allowlist.txt), [rocq_report.json](./rocq/rocq_report.json).
- **Extraction and shims:** [builtins_float_core_rocq.ml](./rocq/extracted/builtins_float_core_rocq.ml) (`1,209` LoC), [builtins_float_core_rocq.mli](./rocq/extracted/builtins_float_core_rocq.mli) (`320` LoC), [zarith_shim.ml](./rocq/zarith_shim.ml), [float_shim.ml](./rocq/float_shim.ml), [float_shim_stubs.c](./rocq/float_shim_stubs.c) (byte-identical to fval-verified).
- **Differential suite:** [run_diff.sh](./diff/run_diff.sh), [c99_builtins_float_oracle.c](./diff/c99_builtins_float_oracle.c), [live/check_live.py](./diff/live/check_live.py) and the reproducers in [live/](./diff/live/), [seeded_snippets.py](./diff/seeded_snippets.py), [diff_probe.ml](./diff/diff_probe.ml), [diff_report.json](./diff/diff_report.json).
- **Tests:** [test_builtins_float_verified.py](./tests/test_builtins_float_verified.py).

---

## What Is Proved

| Part | Statement (Rocq) | Axioms |
| :--- | :--- | :--- |
| fabs, sqrt | exact soundness against Flocq and CompCert `Float.abs` / `Float.sqrt` / `Float32.*`, end to end through the builtin wrapper on `Vfloat` / `Vsingle` (`compcert_builtin_*_sound`) | sqrt: `Stdlib.Reals` |
| floor, ceil, trunc, round, next_float, prev_float | reused exact FvalVerified results; adjacency of `api_next_float` / `api_prev_float` | closed |
| exp, atan, log, log10, acos, asin | `approx_un_sound`, `log_aux_sound`, `acos_asin_sound`: sound for any libm that is monotone on its domain and NaN outside it | closed / constant 1 |
| cos, sin, atan2 | singleton exact, otherwise `[-1, 1]` / `[-pi_up, pi_up]` (`cos_sin_sound`, `atan2_sound`) | constant 1 / closed |
| pow | `pow_sound`: keeps pow(x, +-0) = 1 and pow(+1, y) = 1 for NaN operands, exact on singletons | constant 1 |
| fmod | `fmod_sound`: result has the sign of x, \|r\| <= \|x\|, \|r\| < \|y\|, NaN on inf x / zero y | closed |
| domain and alarm guards | negative sqrt / log, out-of-range asin / acos, infinite cos / sin, NaN propagation, `remove_special_float` in the three `-warn-special-float` modes (`remove_special_sound`, `arity1_sound`, `arity2_sound`) | closed |
| pointer / garbled / bottom arguments | topified or no state (`builtin_arity1_address_topified`, `builtin_arity1_bottom_empty`) | closed |
| `Frama_C_interval`, `Frama_C_float_interval`, `Frama_C_double_interval` | contract soundness, inverted bounds rejected, NaN bounds unconstrained | closed |
| `Frama_C_make_unknown` | every store of initialized bits allowed by the contract is in the concretization (`make_unknown_sound`, via ModelVerified `m_add_binding_sound`) | closed |
| split | `join (split s) = s` (`split_v_join_equal`), cover, inclusion, flags preserved, no crash for any level | closed |
| IEEE754 error semantics | fixed `elementary` bound and float-bound Sterbenz test sound against Flocq rounding | `Stdlib.Reals` |

The libm is never postulated: the transformers take it as an argument, and the Annex F facts are explicit premises, checked on the run-time libm by the oracle (see [TCB_AUDIT.md](./TCB_AUDIT.md)).

---

## Summary of Results

Metrics from [rocq_report.json](./rocq/rocq_report.json) and [diff_report.json](./diff/diff_report.json), produced offline (`--network=none`) in `builtins-float-rocq:local` and `framac-analysis:latest`:

| Layer | Result | Metric |
| :--- | :--- | :--- |
| Rocq proof suite | PASS | `145` proved statements (`66` Theorems + `79` Lemmas), `2,999` LoC, `0` Admitted, `0` custom axioms, clean multi-theory build in `32.5s` |
| `Print Assumptions` audit | PASS | `66/66` theorems: `46` closed, `20` `Stdlib.Reals`-only (listed and justified), `0` unexpected axioms |
| Extraction | PASS | `35` operations + `api_exported_ops`; `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs; byte-identical to the committed files |
| Signature and smoke checks | PASS | `BUILTINS_FLOAT_CORE` signature, witnesses of #106, #107, #110, wrapper, fmod, contracts |
| Part A, C99 oracle | PASS | `6` builds byte-identical on `8,815` lines; `13` Annex F premise families, `0` violations |
| Part B, live reproducers | PASS | `5/5` reproduced on Frama-C `34.0~beta` |
| Part C, seeded snippets | PASS | `40` programs, `232` builtin calls, `1,160` concrete results: `0` crashes, `0` soundness failures |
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
python -m pytest builtins-float-verified/tests -q
python -m ruff check builtins-float-verified
python -m ruff format --check builtins-float-verified
python -m mypy builtins-float-verified/tests
```

Docker integration tests: set `FRAMAC_DOCKER_TESTS=1` before `pytest`.
