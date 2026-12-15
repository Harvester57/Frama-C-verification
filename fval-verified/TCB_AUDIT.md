# Trusted Computing Base (TCB) Audit & Precision Report (`Fval_core`)

Independent TCB, extraction, precision, and C99 oracle audit for the formally verified `Fval_core` floating-point interval abstract domain in [`./README.md`](./README.md) (45 exported operations across IEEE-754 `Single` / binary32 and `Double` / binary64).

All figures below were independently verified offline (`--network=none`) from clean container executions recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq 9.2.0 + Flocq 4.2.2 + CompCert 3.18 Proof & Axiom Boundary

### Toolchain & Proof Inventory

- **Container image:** `fval-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, `OCaml 5.5.2`, `dune`, and `ocamlfind`.
- **Clean build time:** `51.298s` in an isolated temporary dune workspace via [`./rocq/verify.sh`](./rocq/verify.sh) (zero `.lia.cache` / `.nia.cache` / `.nra.cache` files written to the repository tree).
- **Proof holes & custom declarations:** **`0` `Admitted`**, **`0` `Axiom` / `Axioms`**, **`0` `Parameter` / `Parameters`**, **`0` `Conjecture`**, **`0` `Variable`** across all 10 `.v` source files (mechanically enforced in step `[1/6]` of [`./rocq/verify.sh`](./rocq/verify.sh) and in [`./tests/test_fval_verified.py`](./tests/test_fval_verified.py)).

| Rocq Source File | LoC | Theorems | Lemmas | `Print Assumptions` Checked | `Closed under the global context` | Flocq `Stdlib.Reals`-Only |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`./rocq/FvalFloat.v`](./rocq/FvalFloat.v) | 2,823 | 39 | 96 | *(helper library)* | — | — |
| [`./rocq/FvalSpec.v`](./rocq/FvalSpec.v) | 638 | 32 | 1 | 32 | 32 | 0 |
| [`./rocq/FvalLattice.v`](./rocq/FvalLattice.v) | 445 | 9 | 8 | 9 | 9 | 0 |
| [`./rocq/FvalArith.v`](./rocq/FvalArith.v) | 1,420 | 22 | 19 | 22 | 12 | 10 |
| [`./rocq/FvalBackward.v`](./rocq/FvalBackward.v) | 1,951 | 15 | 43 | 15 | 11 | 4 |
| [`./rocq/FvalCast.v`](./rocq/FvalCast.v) | 768 | 22 | 6 | 22 | 6 | 16 |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 571 | 10 | 10 | 10 | 4 | 6 |
| [`./rocq/FvalApi.v`](./rocq/FvalApi.v) | 285 | 4 | 0 | 4 | 0 | 4 |
| [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) | 1,047 | 48 | 49 | 48 | 18 | 30 |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 490 | 0 | 0 | *(driver)* | — | — |
| **Total** | **10,438** | **201** | **232** | **162** | **92** | **70** |

### Exact `Print Assumptions` Breakdown (162 Top-Level Theorems)

[`./rocq/Extract.v`](./rocq/Extract.v) runs `Print Assumptions` on all `162` top-level well-formedness, soundness, completeness, refutation, and upstream CompCert `3.18` bridge theorems, and [`./rocq/verify.sh`](./rocq/verify.sh) mechanically verifies every block against a strict partition:

1. **92 Completely Axiom-Free Theorems (`Closed under the global context`):**
   - All `32` theorems in [`./rocq/FvalSpec.v`](./rocq/FvalSpec.v) (constructors, `add_nan`/`add_*_infinity`, and all 11 predicates).
   - All `9` theorems in [`./rocq/FvalLattice.v`](./rocq/FvalLattice.v) (`is_included`, `join`, `narrow`, `widen` wf/soundness/completeness).
   - `12` discrete theorems in [`./rocq/FvalArith.v`](./rocq/FvalArith.v) (`neg`, `abs`, `floor`, `ceil`, `trunc`, `round` wf and soundness).
   - `11` discrete theorems in [`./rocq/FvalBackward.v`](./rocq/FvalBackward.v) (`forward_comp`, `backward_comp_left_true`/`false`, `backward_is_nan`, `backward_is_infinite`, `backward_is_finite`).
   - `6` discrete theorems in [`./rocq/FvalCast.v`](./rocq/FvalCast.v) (`forward_cast_id`, `backward_cast_id`, `cast_float_to_int` wf and soundness).
   - All `4` core bug refutations in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`refute_buggy_backward_cast_d2s`, `refute_buggy_backward_cast_d2s_pos_inf`, `refute_buggy_backward_add`, `refute_buggy_backward_sub`).
   - `18` discrete upstream CompCert `3.18` bridge theorems in [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) (`Float` and `Float32`: `neg`, `abs`, `forward_comp`, `backward_comp_left_true`, `backward_comp_left_false`, `to_int`, `to_intu`, `to_long`, `to_longu`).
2. **70 Flocq Real-Arithmetic Theorems (`Stdlib.Reals`-Only, `unexpected_axioms: []`):**
   - `10` theorems in [`./rocq/FvalArith.v`](./rocq/FvalArith.v) (`sqrt`, `add`, `sub`, `mul`, `div` wf and soundness).
   - `4` theorems in [`./rocq/FvalBackward.v`](./rocq/FvalBackward.v) (`backward_add`, `backward_sub` wf and soundness).
   - `16` theorems in [`./rocq/FvalCast.v`](./rocq/FvalCast.v) (general / Single->Double / Double->Single `forward_cast` & `backward_cast`, `cast_int_to_float`).
   - `6` Flocq instantiation/fix theorems in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v).
   - `4` dispatched `FvalApi` cast theorems in [`./rocq/FvalApi.v`](./rocq/FvalApi.v).
   - `30` Flocq-backed upstream CompCert `3.18` bridge theorems in [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) (`Float` and `Float32`: `sqrt`, `add`, `sub`, `mul`, `div`, `backward_add`, `backward_sub`, `Float.of_single`/`Float.to_single`/`Float32.of_double`/`Float32.to_double` forward and backward casts, and `of_int`/`of_intu`/`of_long`/`of_longu`).
   - Every one of these `70` theorems depends **exclusively** on the standard 4 axioms of Rocq's `Stdlib.Reals` required by Flocq `4.2.2`'s `R`-valued floating-point rounding specification (`B2R` / `round radix2`):
     1. `ClassicalDedekindReals.sig_forall_dec`
     2. `ClassicalDedekindReals.sig_not_dec`
     3. `Classical_Prop.classic`
     4. `FunctionalExtensionality.functional_extensionality_dep`

### Upstream CompCert `3.18` `Floats` C99 Semantics Bridge

- **Direct upstream linking (zero manual mirror):** `fval-rocq:local` installs upstream `coq-compcert.3.18` directly on `rocq-core.9.2.0` / `coq-flocq.4.2.2` / `OCaml 5.5.2`. [`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v) (`1,047` LoC, `48` Theorems, `49` Lemmas) imports `compcert.lib.Integers`, `compcert.lib.Floats`, and `compcert.lib.IEEE754_extra` directly.
- **Proof-irrelevance-free UIP & architecture-independent `B2BSN` homomorphisms:** Uses constructive `Eqdep_dec.UIP_dec` on `Datatypes.comparison` (0 axioms) to align Flocq `Prec_gt_0` / `Prec_lt_emax` proof terms between CompCert and `FvalFloat`, and quantifies all generic `B2BSN` homomorphism lemmas over arbitrary NaN payload propagation functions (`opp_nan`, `abs_nan`, `sqrt_nan`, `plus_nan`, `minus_nan`, `mult_nan`, `div_nan`, `conv_nan`).
- **Concrete coverage ([`./rocq/FvalCompCertBridge.v`](./rocq/FvalCompCertBridge.v), `48` Theorems):** Connects `Fval_core` via `gamma_cc64 v x := gamma v (B2BSN 53 1024 x)` and `gamma_cc32 v x := gamma v (B2BSN 24 128 x)` for forward arithmetic (`14`, including `Float.sqrt` and `Float32.sqrt`), comparisons across all 6 CompCert `Integers.comparison` operators (`6`), backward add/sub (`4`), `Float <-> Float32` forward and backward casts (`8`), and ISO C99 §6.3.1.4 integer conversions (`16`, with explicit `to_* = Some n` undefined-behavior guards).

---

## 2. OCaml Extraction & Shim Audit

### Extracted Code Hygiene ([`./rocq/extracted/fval_core_rocq.ml`](./rocq/extracted/fval_core_rocq.ml))

- **Size:** `1,605` LoC `.ml` + `325` LoC `.mli`.
- **Zero unsafe constructs:** `0` `Obj.magic` (`zero_obj_magic: true` — achieved by uniform precision dispatch through `prec_of` / `emax_of` in [`./rocq/FvalApi.v`](./rocq/FvalApi.v) with no dependent casts), `0` `assert false` (no unreachable `B754_finite` destructors or pruned Stdlib helpers leak into extracted code), `0` physical equality (`==`), `0` mutable references (`ref`, `:=`).
- **Compile-time signature check:** Compiles with `ocamlfind ocamlopt -package zarith` on OCaml `5.5.2` with zero warnings and satisfies the exact 45-op `FVAL_CORE` module signature (`ocaml_compile_ok: true`, `signature_check_ok: true`).

### Symbol-by-Symbol Audit of [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (121 LoC)

Exactly **`10` `Zarith_shim.*` symbols** are referenced in the extracted [`./rocq/extracted/fval_core_rocq.ml`](./rocq/extracted/fval_core_rocq.ml) (all pure, total over `Z.t`, matching Rocq `Stdlib.ZArith.BinInt.Z`):

| Extracted Symbol | Shim Implementation | Rocq Semantics & Edge-Case Audit |
| :--- | :--- | :--- |
| `Zarith_shim.z` | `type z = Z.t` | Arbitrary-precision Zarith integer (no overflow). |
| `Zarith_shim.z_zero`, `z_one` | `Z.zero`, `Z.one` | Exact constants `0`, `1`. |
| `Zarith_shim.z_2p`, `z_2p1` | `Z.shift_left p 1`, `Z.add (Z.shift_left p 1) Z.one` | Binary positive constructors `xO` / `xI` used for compile-time integer literals (`24`, `53`, `128`, `1024`, etc.). |
| `Zarith_shim.z_opp`, `z_sub` | `Z.neg`, `Z.sub` | Exact negation and subtraction on `Z.t`. |
| `Zarith_shim.z_leb`, `z_ltb` | `Z.leq`, `Z.lt` | Exact total ordering predicates `<=`, `<`. |
| `Zarith_shim.z_pow` | `if Z.lt b Z.zero then Z.zero else Z.pow a (Z.to_int b)` | Matches Rocq `Z.pow` (`0` for `b < 0`, `a^b` for `b >= 0`). Only invoked in `cast_float_to_int` on C integer bit-width bounds (`size >= 1`, bounded in practice). |

### Symbol-by-Symbol Audit of [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (361 LoC)

Exactly **`27` `Float_shim.*` symbols** (`3` rounding-mode constructors + `24` functions) are referenced in [`./rocq/extracted/fval_core_rocq.ml`](./rocq/extracted/fval_core_rocq.ml):

| Extracted Symbol(s) | Shim Implementation | Flocq `BinarySingleNaN` Equivalence Audit |
| :--- | :--- | :--- |
| `NE`, `DN`, `UP` | Constructors of `rmode = NE \| ZR \| DN \| UP \| NA` | Map via `mode_code` to C99 `FE_TONEAREST` (`0`), `FE_DOWNWARD` (`2`), `FE_UPWARD` (`3`); `NA` (ties-away) is handled in pure arbitrary-precision Zarith (`binary_normalize_z`). |
| `f_zero`, `f_inf`, `f_nan` | `neg_zero_f` (`Int64.min_int`) / `0.0`; `neg_infinity` / `infinity`; `nan` | Exact IEEE-754 sign bits for `-0.0`, `+0.0`, `-inf`, `+inf`, and canonical quiet `NaN`. |
| `f_max_fin` | `0x7f7fffffl` (`FLT_MAX`) for `prec=24`, `0x7fefffffffffffffL` (`DBL_MAX`) for `prec=53` | Exact IEEE-754 maximum finite constants for binary32 and binary64. |
| `f_is_nan`, `f_is_inf`, `f_sign` | `classify_float x = FP_nan` / `FP_infinite`; `Int64.compare (Int64.bits_of_float x) 0L < 0` | Bit-exact IEEE-754 classification and sign bit inspection (distinguishes `-0.0` from `+0.0`). |
| `f_total_compare`, `f_ieee_compare` | Sign-magnitude `total_order_key` over `Int64.bits_of_float` with `NaN` ordered smallest; IEEE-754 `<`/`>`/`=` returning `None` on `NaN` | `f_total_compare` matches `flt_total_compare` (`NaN < -inf < ... < -0.0 < +0.0 < ... < +inf`); `f_ieee_compare` treats `-0.0 == +0.0` and returns `None` on any `NaN`. |
| `f_neg`, `f_abs` | Bitwise XOR with `Int64.min_int` / AND with `Int64.max_int` | Pure IEEE-754 sign-bit flip/clear (`abs(-0.0) = +0.0`, `neg(+0.0) = -0.0`), no FPU rounding side effects. |
| `f_next`, `f_prev` | `f_next_f32` (`Int32.bits_of_float` ± 1, `-0.0 -> +0.0`, `+inf -> +inf`) and `f_next_f64` (`Int64.bits_of_float` ± 1); `f_prev x = f_neg (f_next (f_neg x))` | Exact format-specific ULP neighbor matching `flt_next` / `flt_prev` on both binary32 and binary64 (note `f_next(-0.0) = +0.0`, preserving signed-zero separation). |
| `f_add`, `f_sub`, `f_mul`, `f_div`, `f_sqrt` | Dispatch `Single` -> `c_binop_f32` / `c_sqrt_f32`, `Double` -> `c_binop_f64` / `c_sqrt_f64` (and exact Zarith `f_*_na` for `NA`) | Native binary32 hardware/libm C `float` execution avoids double-rounding on binary32 subnormals, division, and square root. |
| `f_floor`, `f_ceil`, `f_trunc`, `f_round` | `c_round_int 0..3` -> C99 `floor`, `ceil`, `trunc`, `round` | Preserves signed zero (`ceil(-0.5) = -0.0`, `trunc(-0.5) = -0.0`, `round(-0.25) = -0.0`, `floor(-0.0) = -0.0`) and leaves `±inf`/`NaN` invariant. |
| `f_conv` | `Double -> Single` dispatches to `c_conv_f64_to_f32` (directed rounding) or `binary_normalize_z` (`NA`); `Single -> Double` and identity return `x` | Every binary32 value is already represented exactly as an OCaml IEEE-754 `float` (binary64), so widening `Single -> Double` is exact identity; narrowing `Double -> Single` rounds once under the requested mode. |
| `f_of_Z` | `binary_normalize_z (is_single prec emax) mode z 0 false` | **Double-rounding-free Zarith normalization:** computes exact `(q, half_bit, sticky)` directly on unbounded `Z.t` (`Z.numbits`, `Z.shift_right`, `Z.testbit`, `Z.trailing_zeros`), handles subnormals, carry-out, and directed overflow without ever converting through an intermediate binary64 float. |
| `f_trunc_to_Z` | Exact IEEE-754 bit extraction (`Int64.bits_of_float`), returning `None` for `exp_bits = 2047` (`±inf`/`NaN`), `Some 0` for `|x| < 1`, and `Some (±(mant << (e-52)) or ±(mant >> (52-e)))` | Exact truncation toward zero into arbitrary-precision `Z.t` over the entire binary64 finite range (up to `±DBL_MAX`), immune to `int64` overflow. |

### Audit of [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (125 LoC)

Compiled with `gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror` (in both [`./rocq/verify.sh`](./rocq/verify.sh) and [`./diff/run_diff.sh`](./diff/run_diff.sh)):

- **6 `CAMLprim` entry points:** `fval_shim_binop_f32`, `fval_shim_binop_f64`, `fval_shim_sqrt_f32`, `fval_shim_sqrt_f64`, `fval_shim_conv_f64_to_f32`, `fval_shim_round_int`.
- **Directed-rounding discipline:** Every directed-rounding stub wraps the operation in `enter_round` / `leave_round`, which reads `fegetround()`, calls `fesetround(fe)` only when the target mode differs, and unconditionally restores the caller's rounding mode before returning to OCaml (`FE_TONEAREST` preserved across all OCaml/Frama-C runtime calls).
- **Anti-reordering & anti-folding barriers:** Inputs and outputs are declared `volatile float` / `volatile double`, combined with `-frounding-math`, preventing GCC from hoisting, constant-folding, or reordering floating-point instructions across `fesetround()`.
- **Native binary32 execution:** `fval_shim_binop_f32`, `fval_shim_sqrt_f32`, and `fval_shim_conv_f64_to_f32` operate on native C `float` (`+`, `-`, `*`, `/`, `sqrtf`, `(float)va`) before widening the already-rounded single-precision result to OCaml `double` (`(double)res`, which is exact), completely eliminating binary64->binary32 double-rounding on subnormals, division, and `sqrt`.

### TCB Summary & Caveats

The remaining Trusted Computing Base consists of:
1. The **Rocq `9.2.0` kernel** + OCaml extraction mechanism + Flocq `4.2.2` IEEE-754 definitions + upstream `coq-compcert.3.18` `compcert.lib` definitions + the 4 standard `Stdlib.Reals` axioms (used only by the 70 real-valued Flocq/CompCert theorems; 0 axioms for the 92 discrete theorems).
2. The **OCaml `5.5.2` compiler**, **Zarith `1.14` / GMP**, **GCC `14.2.0` + glibc `libm`**, and the audited `607`-LoC shim layer (`zarith_shim.ml` + `float_shim.ml` + `float_shim_stubs.c`).
3. Note on `c99_float_oracle.c` vs. shim trust: the independent C99 oracle (Section 4) executes the concrete C99 IEEE-754 operations directly under both `gcc` and `clang` (`-O2` and `-O0`) without invoking `float_shim_stubs.c`, closing the gap between Flocq's mathematical model, the OCaml/C99 shims, and real x86-64/SSE hardware execution.

### Frama-C-Facing Surface and Native Paths

The fork links `fval_core_rocq.ml`, extracted by [`./rocq/Extract.v`](./rocq/Extract.v) from the operations `float_interval.ml`, `fval.ml` and `ival.ml` call; the differential harness links `fval_diff_rocq.ml`, extracted by [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) under the same directives, and [`./rocq/verify.sh`](./rocq/verify.sh) checks that every definition of the first appears verbatim in the second. The native paths that remain in the fork are named in [`./README.md`](./README.md#what-frama-c-links-and-what-the-harness-links): the `Long_Double`/`Real` fallback to `Fc_native` (through `with_prec`, `binop` and the two casts), the identity `next_float`/`prev_float` and the `Real` top of `fval.ml` for those precisions, and the `Kernel.fatal` branches of `inject`, `singleton` and `check_representability`. The constructor-copy conversion between `FRange.t` and the core's `fval` is property-tested in both directions by [`./diff/diff_probe.ml`](./diff/diff_probe.ml).

---

## 3. Precision Comparison vs. Live Frama-C 34.0~beta (45 Operations)

Measured live by [`./diff/run_diff.sh`](./diff/run_diff.sh) running [`./diff/diff_probe.ml`](./diff/diff_probe.ml) inside `framac-analysis:latest` (`Frama-C 34.0~beta`, `OCaml 5.5.2`, `DIFF_SEED=42`, `DIFF_RANDOM_CASES=150`, elapsed `0.206s`, recorded in [`./diff/diff_report.json`](./diff/diff_report.json)):

### Overall Reliability Summary

| Implementation | Ops Tested | Total Cases | WF Failures | Soundness Failures | Crashes |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **Verified `Fval_core` (Rocq + Flocq)** | 45 | 20,537 | **0** | **0** | **0** |
| **Frama-C `34.0~beta` (live `Fval` / `Ival`)** | 45 | 20,537 | 0 | **9** | **30** |

### Overall Precision Comparison (`Fval_core` vs. Frama-C `34.0~beta`)

| Metric | Count | Share of 20,537 Cases |
| :--- | ---: | ---: |
| **Exact equality (`equal`)** | 19,722 | 96.03% |
| **`Fval_core` strictly tighter (`fval_core_tighter`)** | 750 | 3.65% |
| **Frama-C strictly tighter (`framac_tighter`)** | 26 | 0.13% |
| **Incomparable (`incomparable`)** | 0 | 0.00% |
| **Skipped (Frama-C unsound or crashed)** | 39 | 0.19% |

### Per-Operation Breakdown

- **41 of 45 operations achieve 100.00% exact equality** with live Frama-C `34.0~beta` (`0` wf failures, `0` soundness failures, `0` crashes, `0` precision differences):
  - Constructors & constants: `nan` (1), `pos_infinity` (2), `neg_infinity` (2), `singleton` (82), `inject` (18), `top` (2), `top_finite` (2)
  - Predicates: `is_finite` (202), `is_infinite` (202), `is_not_nan` (202), `is_negative` (202), `contains_a_zero` (202), `contains_pos_zero` (202), `contains_neg_zero` (202), `contains_non_zero` (202), `contains_pos_infinity` (202), `contains_neg_infinity` (202), `contains_nan` (202)
  - Lattice (excluding `widen`): `is_included` (784), `join` (784), `narrow` (784)
  - Forward arithmetic & unary: `neg` (202), `abs` (202), `sqrt` (202), `floor` (202), `ceil` (202), `trunc` (202), `round` (202), `add` (784), `sub` (784), `mul` (784), `div` (784)
  - Comparisons & backward predicates: `forward_comp` (2,532), `backward_comp_left_true` (2,532), `backward_comp_left_false` (2,532), `backward_is_finite` (404), `backward_is_infinite` (404), `backward_is_nan` (404)
  - Casts (excluding `backward_cast`): `cast_int_to_float` (24), `cast_float_to_int` (364), `forward_cast` (252)
- **4 operations with differences (all explained below):**

| Operation | Cases | Equal | `Fval_core` Tighter | Frama-C Tighter | Incomparable | Frama-C Failures (Skipped) | Reason for Difference |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `widen` | 784 | 702 | 56 | 26 | 0 | 0 | Both are 100% sound; `Fval_core` jumps to the nearest threshold hint or `±max_fin` before `±inf`, whereas Frama-C `Fval.widen` applies its own built-in threshold progression. |
| `backward_add` | 410 | 48 | 346 | 0 | 0 | 16 crashes | `Fval_core` narrows `other` to finite values (eliminating Frama-C's `16` `(-inf)-(-inf)=-nan` crashes) and intersects the pre-image directly with `left`/`right`, whereas Frama-C `Fval.backward_add` returns the un-intersected pre-image for callers to narrow. |
| `backward_sub` | 410 | 48 | 348 | 0 | 0 | 14 crashes | Same root cause as `backward_add` via negated right operand (`14` crashes eliminated, `348` tighter outputs). |
| `backward_cast` | 252 | 243 | 0 | 0 | 0 | 9 unsound | 100% identical on all `243` sound cases; on the `9` `Double -> Single` cases involving `-inf` or `+inf`, Frama-C drops `±inf` while `Fval_core` preserves them soundly. |

---

## 4. Real C99 `gcc`/`clang` Ground-Truth Oracle Audit

[`./diff/c99_float_oracle.c`](./diff/c99_float_oracle.c) (`586` LoC) validates `Fval_core` against real compiled C99 IEEE-754 hardware/libm execution inside `framac-analysis:latest` (`GCC 14.2.0` and `Clang 19.1.7`):

- **Four-way compiler/optimization cross-check ([`./diff/run_diff.sh`](./diff/run_diff.sh)):**
  - `gcc -std=c99 -O2 -Wall -Wextra -Werror -frounding-math`
  - `gcc -std=c99 -O0 -Wall -Wextra -Werror -frounding-math`
  - `clang -std=c99 -O2 -Wall -Wextra -Werror`
  - `clang -std=c99 -O0 -Wall -Wextra -Werror`
  - All 4 compiled binaries agree **bit-for-bit** (`cmp` exit 0) on **`33,877` concrete C99 IEEE-754 execution records**, using `volatile` operands to defeat compile-time constant folding and printing exact hex bit patterns (`0x%08x` for `float`, `0x%016llx` for `double`, canonical `NAN` for NaNs).
- **Undefined-behavior hygiene (UBSan-clean by construction):**
  - Every `float`/`double` -> integer cast (`int8_t`, `uint8_t`, `int16_t`, `uint16_t`, `int32_t`, `uint32_t`, `int64_t`, `uint64_t`) in `emit_f2i_f32` and `emit_f2i_f64` explicitly checks `isfinite(x)` and exact truncated integer range bounds (`tx >= min && tx <= max` / `tx < upper`) before executing the C cast, strictly excluding ISO C99 §6.3.1.4 float-to-integer undefined behavior.
  - NaN sign bits (implementation-defined in C99 and untracked by `Fval`) are excluded from `signbit` records.
- **Concrete coverage:**
  - `40` `float` (binary32) values (`27` canonical boundaries: `±inf`, `±FLT_MAX`, `±min_norm`, `±max_sub`, `±min_sub`, `±0.0`, `NaN`, ±powers-of-2/half-integers + `13` seeded random subnormal/normal/ULP values) and `40` `double` (binary64) values (`27` canonical boundaries + `13` seeded random values).
  - Unary ops (`neg`, `abs`, `sqrt`, `floor`, `ceil`, `trunc`, `round`), predicates (`isfinite`, `isinf`, `isnan`, `signbit`), binary ops (`+`, `-`, `*`, `/`), all 6 IEEE-754 comparisons (`<`, `<=`, `>`, `>=`, `==`, `!=`), `float <-> double` casts (including 25 critical `double -> float` overflow/subnormal/tie-to-even edge values), `float/double -> int8_t..uint64_t` casts, and `int8_t..uint64_t -> float/double` casts (including `±2^24 ± 1`, `±2^53 ± 1`, `±2^63 ± 1`, `INT64_MIN/MAX`, `UINT64_MAX`).
- **Verification result ([`./diff/diff_report.json`](./diff/diff_report.json)):**
  - [`./diff/diff_probe.ml`](./diff/diff_probe.ml) checks every concrete C99 record against `Fval_core` on both singleton intervals and non-trivial enclosing interval shapes (bounded, zero-straddling, infinite, NaN-flagged) as well as backward constraints: **`119,644` checks in `0.043s`, `0` failures** (`c99_oracle.enabled: true`, `c99_oracle.fval_core_failures: 0`).
