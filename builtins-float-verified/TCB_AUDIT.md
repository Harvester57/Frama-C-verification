# Trusted Computing Base (TCB) Audit: `BuiltinsFloat_core`

This document audits every assumption, tool, extraction boundary and modelling boundary of [builtins-float-verified](./README.md).

## 1. Proof Kernel and Axiom Audit

- **Kernel:** Rocq `9.2.0` (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`), `coq-flocq.4.2.2`, `coq-compcert.3.18`, in `builtins-float-rocq:local` ([Dockerfile.rocq](./docker/Dockerfile.rocq), `RUN` layers byte-identical to [model-verified/docker/Dockerfile.rocq](../model-verified/docker/Dockerfile.rocq)).
- **Forbidden declarations (Gate 1 of [verify.sh](./rocq/verify.sh)):** after stripping nested comments, the 12 `.v` files contain no `Admitted`, `Axiom`, `Axioms`, `Parameter`, `Parameters`, `Conjecture`, `Variable`, `Variables`, `Hypothesis`, `Hypotheses`, `Context` or `Abort`; every file is ASCII, LF, tab-free and under 1,500 lines. There is no custom axiom: no section variables, no postulated libm.
- **`Print Assumptions` (Gate 3):** [Extract.v](./rocq/Extract.v) prints the assumptions of every `Theorem` (`84/84`). `52` print `Closed under the global context`. The other `32`, listed in [reals_allowlist.txt](./rocq/reals_allowlist.txt), depend only on the 4 standard `Stdlib.Reals` axioms (`ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`); Gate 3 fails if a theorem outside the list has an axiom, if a listed theorem is closed, or if any other axiom appears. The 32 are of four kinds:
  - **Real-number statements:** `IEEE754Helpers.elementary_abs_fixed_sound`, `linear_exact_sound`, `addition_exact_sound` and the four `NegativeWitnesses.*ieee754*` theorems state facts about Flocq's rounding on `R`.
  - **Flocq-backed sqrt:** `BuiltinsFloatCompCertBridge.compcert_sqrt64_sound`, `compcert_sqrt32_sound`, `compcert_builtin_sqrt_sound`, `compcert_builtin_sqrtf_sound` reuse `FvalArith.sqrt_sound` (Flocq `Bsqrt` monotonicity).
  - **The constant 1:** `FloatBuiltins.acos_asin_wf`, `acos_asin_sound`, `cos_sin_wf`, `cos_sin_sound`, `FloatPow.pow_wf`, `pow_sound` and the three `NegativeWitnesses.*pow*` theorems mention `f_one = flt_of_Z ... 1`, Flocq's `binary_normalize`, whose boundedness proof term goes through `Stdlib.Reals`.
  - **Real value of a float:** `PowParity.split_even_cover`, `split_odd_cover`, `split_even_ends`, `split_odd_ends`, `nonint_cover`, `FloatPow.pow_neg_x_sound`, `pow_itv_sound_val`, `pow_itv_sound_nan` (integer and parity facts on `B2R`, exactness of `b + 1` and `e - 1`) and `FloatFmod.floor_div_ZR`, `positive_fmod_sound`, `fmod_wf`, `fmod_sound` (Flocq semantics of division rounded toward zero and of `floor`, the exact remainder `x - trunc(x / y) * y`).

## 2. Elementary-Math Boundary (the libm)

The C library functions `exp`, `log`, `log10`, `cos`, `sin`, `acos`, `asin`, `atan`, `pow`, `fmod` and `atan2` have no Flocq definition. They are **never postulated**: every transformer of [FloatBuiltins.v](./rocq/FloatBuiltins.v), [FloatPow.v](./rocq/FloatPow.v) and [FloatFmod.v](./rocq/FloatFmod.v) takes the libm function as an ordinary argument (`un_fn`, `bin_fn`), and every soundness theorem states the C99 Annex F facts it uses as explicit premises on that argument. The premises are:

| Premise (Rocq) | Used by | Meaning |
| :--- | :--- | :--- |
| `nan_prop1 f`, `nan_prop2 f` | every transformer | NaN arguments give NaN (F.10) |
| `mono_on lo hi f`, `anti_on lo hi f` | `approx_un_sound` (exp, atan), `log_aux_sound` (log, log10), `acos_asin_sound` | non-decreasing / non-increasing and NaN-free on the domain |
| `nan_below b f`, `nan_above b f` | `log_aux_sound`, `acos_asin_sound` | NaN outside the domain (log of x < -0, asin/acos outside [-1, 1]) |
| finite x gives `-1 <= f x <= 1`, infinite x gives NaN | `cos_sin_sound` | range of cos and sin (F.10.1.5, F.10.1.6) |
| `pow_zero_spec`, `pow_one_spec`, `pow_nan_spec` | `pow_sound` | pow(x, +-0) = 1 for every x, pow(+1, y) = 1 for every y, NaN otherwise on NaN (F.10.4.4) |
| `fmod_nan_spec`, `fmod_abs_spec`, `fmod_bound_spec` | `fmod_sound` | NaN on inf x / zero y / NaN, fmod(x, -y) = fmod(x, y), result has the sign of x and \|r\| <= \|x\|, \|r\| < \|y\| (7.12.10.1, F.10.7.1) |
| `fmod_neg_spec`, `fmod_small_spec`, `fmod_exact_spec` | `fmod_sound`, `positive_fmod_sound` | fmod(-x, y) = -fmod(x, y); fmod(x, y) = x for finite x and \|x\| < \|y\|; for finite x and finite non-zero y the result is exactly `x - trunc(x / y) * y`, with the sign of x on zero (7.12.10.1, F.10.7.1: fmod is exact) |
| atan2 in `[-pi_up, pi_up]` on numbers | `atan2_sound` | `pi_up = 13176796 * 2^-22 = 3.1415929794311523`, the single-precision value above pi used upstream (`m_pi`) |
| `atan2_mono_spec` (when `precise = true`, binary64) | `atan2_sound` | atan2 separately monotone, in either direction, in its second argument, and in its first argument on each closed half-plane (first argument `>= +0` or `<= -0`) |
| `cos_sin_shape sec f` | `cos_sin_sound` | on `[-sec, sec]`, `sec = 13176796 * 2^-24` (upstream `cos_sin_security`, `m_pi / 4` in single precision): `f` non-decreasing (sin), or non-decreasing on `[-sec, -0]`, non-increasing on `[+0, sec]` and `f(-0) = f(+0)` (cos) |
| `pow_mono_spec` = `pow_pos_spec`, `pow_neg_spec` (even and odd), `pow_nonint_spec` | `pow_sound` | pow separately monotone, in either direction, on `[+0, +inf] x` (non-NaN), on `[-inf, -0] x` (even integers and infinities) with results `>= +0`, and on `[-inf, -0] x` (odd integers) with results `<= -0`; on `[-inf, -0] x` (finite non-integers): NaN for finite x < 0, and the F.10.4.4 values for `-inf` and `-0` |

The extracted OCaml receives these functions from its caller: [sig_check.ml](./rocq/sig_check.ml) and [diff_probe.ml](./diff/diff_probe.ml) pass the host libm (OCaml `Float.exp`, `Float.pow`, `Float.rem`, ... which are the C `libm` functions) for binary64, and the oracle table of [c99_builtins_float_oracle.c](./diff/c99_builtins_float_oracle.c) for binary32. **The premises are checked on the run-time libm** by the oracle (Part A of [run_diff.sh](./diff/run_diff.sh)): `14` premise families over all edge points (signed zeros, subnormals, infinities, NaN), monotonicity grids, and the ulp-level form of `mono_on` / `anti_on`: `f(x) <= f(next(x))` (`>=` for acos) on `200,000` seeded adjacent pairs per case for exp, log, log10, atan, asin, acos in binary64 and binary32 (`3.2M` pairs in total). All counts are `0` on glibc, identically in all six builds. A libm that is not monotone at ulp level would violate `mono_on`; the transformers would then need a one-ulp widening, as upstream does for `atan2f`.

**Premises beyond Annex F.** `cos_sin_shape`, `atan2_mono_spec` and the monotonicity parts of `pow_mono_spec` are not guaranteed by C99: no libm is required to be monotone. They are the assumptions upstream `cos_sin`, `atan2`, `pow_positive_x` and `pow_negative_x` make (the upstream comment on `cos_sin` says nothing proves them); the verified transformers mirror those evaluations, so they are as precise as upstream, and state the assumptions as premises of `cos_sin_sound`, `atan2_sound` and `pow_sound` instead of postulating them. They, and `fmod_neg_spec` / `fmod_small_spec`, are checked on the run-time libm by [c99_transcendental_premises.c](./diff/c99_transcendental_premises.c) ([run_premises.sh](./diff/run_premises.sh), [premises_report.json](./diff/premises_report.json)): `13` families, `29,586,253` checks (pow along every row and column of `[+0, +inf] x` non-NaN, `[-inf, -0] x` even and `[-inf, -0] x` odd boxes over edge values, subnormals, infinities and adjacent floats; the non-integer specials; atan2 rows and columns on both half-planes; cos and sin on `400,000` adjacent pairs of `[-sec, sec]`; the fmod sign and identity facts), `0` violations on glibc `2.41` (gcc `14.2.0`, clang `19.1.7`), byte-identical in six builds (gcc and clang at `-O0` / `-O2`, gcc ASan+UBSan, clang UBSan in trap mode since the image has no clang sanitizer runtime). A libm violating them would make both the upstream and the verified transformers unsound on the affected boxes. `fmod_exact_spec` (fmod is exact) is not sampled: it is a C99 requirement on every conforming libm.

**What is proved rather than assumed.** Upstream's `is_fmod_continuous` (equal floors of the corner quotients rounded toward zero, at most `2^(prec-2)`) implies a constant real quotient `trunc(x / y)` on the whole box: `FloatFmod.floor_div_ZR` proves it from Flocq's `Bdiv` and the exact `flt_floor`, so the corner evaluation of fmod needs only exactness of the libm. Upstream's `split_by_parity` and `contains_finite_noninteger` are proved to cover every even, odd and non-integer exponent (`PowParity`).

What the premises do **not** cover, and the verified transformers therefore do not rely on: the monotonicity of `atan2f` in binary32 (upstream widens its corner evaluation by one ulp because atan2f is not monotone; the verified `atan2` keeps the singleton case and `[-pi_up, pi_up]` there, `atan2_precise Single = false`). The kernel drop-in routes only binary64 to `BuiltinsFloat_core`, so this binary32 precision loss does not reach Track 2.

## 3. Sibling Theory Composition

`BuiltinsFloatVerified` composes read-only on five verified sibling theories declared in [rocq/dune](./rocq/dune):

1. `IvalVerified` ([ival-verified/rocq](../ival-verified/rocq)), through CvalueVerified.
2. `FvalVerified` ([fval-verified/rocq](../fval-verified/rocq)): floats, `fval`, `gamma`, `join`, `narrow`, `sqrt`, `abs`, `floor`/`ceil`/`trunc`/`round`, `flt_next`/`flt_prev`, `FvalCompCertBridge`.
3. `OffsetmapVerified` ([offsetmap-verified/rocq](../offsetmap-verified/rocq)): `vou_top`, `gamma_v`, `cword_all_bits`.
4. `CvalueVerified` ([cvalue-verified/rocq](../cvalue-verified/rocq)): `cval`, `gamma_cval`, `cv_topify_with_origin` (argument model of the builtin wrapper).
5. `ModelVerified` ([model-verified/rocq](../model-verified/rocq)): `m_add_binding` and `m_add_binding_sound` (`Frama_C_make_unknown`).

No sibling file is modified. Gate 2 compiles the six theories together from scratch and checks for zero `.lia.cache` / `.nia.cache` / `.nra.cache` files.

## 4. Upstream CompCert 3.18 Bridge Boundary

[BuiltinsFloatCompCertBridge.v](./rocq/BuiltinsFloatCompCertBridge.v) imports `compcert.lib.Integers`, `compcert.lib.Floats` and `compcert.common.Values` directly and reuses FvalVerified's `Binary.B2BSN` homomorphisms (`Float_abs_B2BSN`, `Float_sqrt_B2BSN`, `Float32_*`), with no CompCert mirror. Covered: `Float.abs`, `Float.sqrt`, `Float32.abs`, `Float32.sqrt` (transformers and end-to-end through the Cvalue wrapper on `Vfloat` / `Vsingle`), and `Int64.signed` (the split-level crash is reachable from a C `long long`).

## 5. OCaml Extraction and Shim Boundary

- **Extractor:** Rocq 9.2 OCaml extraction ([Extract.v](./rocq/Extract.v)), directives identical to [fval-verified/rocq/Extract.v](../fval-verified/rocq/Extract.v), output [builtins_float_core_rocq.ml](./rocq/extracted/builtins_float_core_rocq.ml) and [builtins_float_core_rocq.mli](./rocq/extracted/builtins_float_core_rocq.mli).
- **Hygiene (Gate 4):** `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` `ref` / `:=` / `mutable`. With `EXPECT_COMMITTED_EXTRACTION=1` Gate 4 fails unless the fresh extraction is byte-identical to the committed files.
- **Shims:** [zarith_shim.ml](./rocq/zarith_shim.ml), [float_shim.ml](./rocq/float_shim.ml) and [float_shim_stubs.c](./rocq/float_shim_stubs.c) are byte-identical (`cmp -s`, checked by verify.sh and the tests) to the fval-verified ones. The float shim maps Flocq `BinarySingleNaN` binary32/binary64 to OCaml `float`; its directed-rounding C stubs are compiled with `-frounding-math -Wall -Wextra -Werror`.
- **Gate 5:** compiles shims and extraction with OCaml `5.5.2` and Zarith `1.14`, checks the `BUILTINS_FLOAT_CORE` signature (`35` operations plus `api_exported_ops`) and runs the witness smoke checks of #106, #107, #110, the wrapper, fmod and the contracts.

## 6. Modelling Scope and Known Boundaries

- **What the six upstream files contain.** `IEEE754.ml` is the exact / absolute / relative error functor `IEEE754.Make`, instantiated by the Numerors domain (`numerors/core/value.ml`), not a bit-level helper; `next_float` / `prev_float` and the transcendental transformers live in the kernel (`fc_float.ml`, `float_interval.ml`). `builtins_float.ml` registers the float builtins; `builtins.ml` is the registration and dispatch layer; `builtins_split.ml` holds split and `Frama_C_abstract_*`; `builtins_misc.ml` holds `Frama_C_assert`; `builtins_watchpoint.ml` holds the watchpoints. `Frama_C_interval`, `Frama_C_float_interval`, `Frama_C_double_interval` and `Frama_C_make_unknown` are not OCaml builtins in 34.0~beta: Eva interprets their ACSL contracts in `__fc_builtin.h`, and they are modelled as those contracts. `fabs` is not a registered builtin; it is verified as a transformer. `Frama_C_show_each` is handled in `transfer_stmt.ml` and is outside this stage.
- **IEEE754 model.** [IEEE754Helpers.v](./rocq/IEEE754Helpers.v) models `elementary` (the elementary absolute error bound) and `is_linear_exact` over `R` with Flocq's FLT rounding to nearest-even; the relative-error reduced product and `Field_interval` are not modelled. These definitions are proof-only and not extracted; their live behaviour is checked through Numerors (Part B).
- **Builtin wrapper.** The argument projection follows `Cvalue.V.project_ival` and `Ival.project_float`. Upstream `Ival.project_float` raises `Assert_failure` on a non-zero integer `Ival`; the verified projection answers `top`. No live program reached that case (Part C and the hunt reinterpret integer bits as floats before the call).
- **Interval contracts.** ACSL compares floats in IEEE order (`-0 = +0`). The verified contract decides `requires order` with `flt_ieee_le` (total order, or two zeros) and widens zero bounds to both zeros, so `Frama_C_double_interval(0.0, -0.0)` is not an alarm and may return `-0.0` or `+0.0`, as Eva does.
- **next_float / prev_float.** The verified functions are the total-order successor and predecessor of `Fc_float.next_float` / `prev_float`, which `Float_interval` uses (`next(-0) = +0`). The kernel also exports `Fval.F.next_float`, an IEEE successor (`next(-0) = 4.9e-324`, `next(-inf) = -inf`); Part E reports the `37` points where they differ as information.
- **Split.** The split value is a small integer set with its uninitialized flag; one lvalue is modelled, `split_all` repeats it on each gathered lvalue. The split condition is `cardinal <= level`, as in `V.cardinal_less_than` (checked live: level `4` splits `{0; 1; 2; 3}`, level `3` does not). An uninitialized value belongs to every piece, so a concrete state is in at least one piece.
- **Watchpoints.** Only the registration (`add_watch`) is modelled; the statement hook `watch_hook` (a debugging aid that aborts on countdown by design) is not.

## 7. Differential Cross-Check

[run_diff.sh](./diff/run_diff.sh) cross-checks every boundary above ([diff_report.json](./diff/diff_report.json)) - produced before cos, sin, atan2, pow and fmod mirrored upstream, so its precision counts for those transformers predate that change; their end-to-end comparison with upstream is Track 2 of [dropin-integration](../dropin-integration/README.md):

1. **Part A:** the C99 oracle built 6 ways (gcc and clang at `-O0` / `-O2` with `-lm`, gcc and clang with ASan+UBSan), byte-identical on `8,824` lines, Annex F premises with `0` violations.
2. **Part B:** live reproducers of #106-#110, all reproduced.
3. **Part C:** `40` seeded C programs (`232` float builtin calls, `1,160` concrete results) analysed by Frama-C and executed: `0` crashes, `0` soundness failures.
4. **Parts D-E:** `79,898` direct cases (`3,533,017` samples) on the live `Fval` transformers and on the extraction: the live transformers fail only on the `400` samples of #106; the extraction has `0` soundness failures and `0` crashes.
5. **Part E, other operations:** `124,884` checks of next/prev float, the interval contract, split, watchpoints, min/max and `remove_special` on the extraction, `0` failures.
