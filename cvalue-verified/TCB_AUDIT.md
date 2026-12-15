# Trusted Computing Base (TCB) Audit & Precision Report (`Cvalue_core`)

Independent TCB, extraction, precision, and C99 oracle audit for the formally verified `Cvalue_core` unified integer/float/pointer abstract value domain in [`./README.md`](./README.md) (106 exported operations across `Int_set`, unified `Ival`, `Addresses.Bytes`, `Cvalue.V`, `Cvalue_forward`, and `Cvalue_backward`).

All differential and C99 oracle figures below were verified offline (`--network=none`) from clean container executions recorded in [`./diff/diff_report.json`](./diff/diff_report.json). Final `Print Assumptions` totals, `NegativeWitnesses.v` theorem counts, and clean build timing are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh).

---

## 1. Rocq 9.2.0 + Flocq 4.2.2 + Upstream CompCert 3.18 Proof & Axiom Boundary

### Toolchain & Proof Inventory

- **Container image:** `cvalue-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, `OCaml 5.5.2`, `dune`, and `ocamlfind` (byte-identical `ARG`/`FROM`/`RUN`/`ENV` layers before `LABEL` to [`../offsetmap-verified/docker/Dockerfile.rocq`](../offsetmap-verified/docker/Dockerfile.rocq)).
- **Isolated multi-theory dune build:** [`./rocq/verify.sh`](./rocq/verify.sh) stages `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, and `CvalueVerified` into a clean temporary workspace (excluding sibling `Extract.v` drivers) and compiles with `dune build`, writing zero `.lia.cache` / `.nia.cache` / `.nra.cache` files to the repository tree.
- **Proof holes & custom declarations:** **`0` `Admitted`**, **`0` `Axiom` / `Axioms`**, **`0` `Parameter` / `Parameters`**, **`0` `Conjecture`**, **`0` `Variable`** across all 12 `.v` source files (mechanically enforced in step `[1/6]` of [`./rocq/verify.sh`](./rocq/verify.sh) and in [`./tests/test_cvalue_verified.py`](./tests/test_cvalue_verified.py)).

| Rocq Source File | LoC | Theorems | Lemmas | Role & Axiom Class |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/CvalTypes.v`](./rocq/CvalTypes.v) | 392 | 0 | 5 | Shared core types, `wf`, and `gamma` definitions |
| [`./rocq/IntSet.v`](./rocq/IntSet.v) | 856 | 35 | 17 | Canonical sorted finite integer sets (100% discrete, `Closed under the global context`) |
| [`./rocq/IvalUnified.v`](./rocq/IvalUnified.v) | 3,314 | 93 | 36 | Unified `Ival` (`Set \| Float32 \| Float64 \| Top`), Flocq bit reinterpretation, inverse float/int casts (discrete closed; Flocq float theorems `Stdlib.Reals`-only) |
| [`./rocq/CvalSpec.v`](./rocq/CvalSpec.v) | 1,602 | 54 | 33 | `Addresses.Bytes` & `Cvalue.V` constructors, predicates, base transforms (100% discrete, `Closed under the global context`) |
| [`./rocq/CvalLattice.v`](./rocq/CvalLattice.v) | 1,647 | 22 | 25 | Lattice (`is_included`, `join`, `narrow`, `widen`) & `Offsetmap_lattice_with_isotropy.S` bit-slice ops (100% discrete, `Closed under the global context`) |
| [`./rocq/CvalPointerArith.v`](./rocq/CvalPointerArith.v) | 1,307 | 42 | 13 | Pointer/scalar arithmetic, pointer-preserving `cast_int_to_int`, bitwise, shifts, comparisons |
| [`./rocq/CvalForwardBackward.v`](./rocq/CvalForwardBackward.v) | 3,619 | 61 | 37 | Alarm guards (`assume_*`), `forward_*`, and `backward_*` (incl. overflow-guarded `Mult` & `Shiftlt`) |
| [`./rocq/CvalApi.v`](./rocq/CvalApi.v) | 267 | 8 | 1 | Unified 106-operation non-dependent extraction API (`sc_default = 8`) |
| [`./rocq/CvalCompCertBridge.v`](./rocq/CvalCompCertBridge.v) | 1,720 | 60 | 16 | Direct upstream CompCert `3.18` `compcert.common.Values` bridge (0 manual mirrors) |
| [`./rocq/CvalOffsetmapBridge.v`](./rocq/CvalOffsetmapBridge.v) | 826 | 54 | 7 | End-to-end M4 `Offsetmap_core` composition bridge (100% discrete, `Closed under the global context`) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 714 | 18 | 0 | Formal refutations + fixed-spec proofs for `int_val.ml:549` & live Frama-C `34.0~beta` bugs (18/18 `Closed under the global context`) |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 809 | 0 | 0 | `Print Assumptions` audit on 100% of top-level theorems (`447/447`) + OCaml extraction directives |
| **Total (`12` `.v` files)** | **17,073** | **447** | **190** | **`637` proved statements** (`366` `Closed under the global context` + `81` `Stdlib.Reals`-only, `0` custom axioms) |

### Axiom Partition Policy (`Print Assumptions` Audit)

[`./rocq/Extract.v`](./rocq/Extract.v) executes `Print Assumptions` on 100% of top-level theorems across all theorem-bearing modules, and gate `[3/6]` of [`./rocq/verify.sh`](./rocq/verify.sh) mechanically enforces a strict partition (`zero_custom_axioms: true`, `zero_axioms_core: true`, `unexpected_axioms: []`):

1. **Completely Axiom-Free (`Closed under the global context`):** All discrete integer, `IntSet`, `CvalSpec`, `CvalLattice`, `CvalOffsetmapBridge`, `NegativeWitnesses`, discrete `CvalPointerArith`/`CvalForwardBackward`, and discrete CompCert `Values` (`Vint`/`Vlong`/`Vptr`) theorems.
2. **Flocq / CompCert Real-Arithmetic Theorems (`Stdlib.Reals`-Only, `unexpected_axioms: []`):** Only theorems that invoke Flocq `4.2.2`'s real-valued IEEE-754 rounding specification (`B2R` / `round radix2` / `Float`/`Float32` arithmetic & casts) may depend on the 4 standard `Stdlib.Reals` axioms:
   1. `ClassicalDedekindReals.sig_forall_dec`
   2. `ClassicalDedekindReals.sig_not_dec`
   3. `Classical_Prop.classic`
   4. `FunctionalExtensionality.functional_extensionality_dep`

### Direct Upstream CompCert 3.18 `Values` Bridge & `Offsetmap_core` Composition

- **Zero manual CompCert mirrors:** [`./rocq/CvalCompCertBridge.v`](./rocq/CvalCompCertBridge.v) (`1,720` LoC, `60` Theorems, `16` Lemmas) imports upstream `coq-compcert.3.18` directly (`compcert.common.Values`, `compcert.lib.Integers`, `compcert.lib.Floats`, `compcert.lib.IEEE754_extra`, `compcert.common.Memdata`, `compcert.common.Memory`), defining `gamma_cc_val` over `Vint`, `Vlong`, `Vsingle`, `Vfloat`, and `Vptr b ofs` (with `Vundef` excluded under explicit C99 no-UB preconditions) and composing [`IvalCompCertBridge`](../ival-verified/rocq/IvalCompCertBridge.v) and [`FvalCompCertBridge`](../fval-verified/rocq/FvalCompCertBridge.v).
- **End-to-end M4 `Offsetmap_core` composition:** [`./rocq/CvalOffsetmapBridge.v`](./rocq/CvalOffsetmapBridge.v) (`826` LoC, `54` Theorems, `7` Lemmas, 100% discrete) wraps `cval` with `VOrUninit.v_flags` (`cval_or_uninit`), proves all `OFFSETMAP_VALUE` / `Offsetmap_lattice_with_isotropy.S` lattice and bit-slice soundness laws, and proves scalar embedding homomorphisms (`vou_of_cvou` / `cvou_of_vou`) across `OffsetmapRead.om_find` and `OffsetmapWrite.om_update`.

---

## 2. OCaml Extraction & Shim Audit

### Extracted Code Hygiene ([`./rocq/extracted/cvalue_core_rocq.ml`](./rocq/extracted/cvalue_core_rocq.ml))

- **Size:** `9,069` LoC `.ml` + `1,358` LoC `.mli`.
- **Zero unsafe constructs:** **`0` `Obj.magic`** (`zero_obj_magic: true`), **`0` `assert false`** (`zero_assert_false: true`), **`0` physical equality (`==`)** (`zero_physical_equality: true`), **`0` mutable references (`ref`, `:=`, `mutable`)** (`zero_mutable_refs: true`) — enforced mechanically in [`./rocq/verify.sh`](./rocq/verify.sh) and [`./tests/test_cvalue_verified.py`](./tests/test_cvalue_verified.py).
- **Byte-identical shim parity:** [`./tests/test_cvalue_verified.py`](./tests/test_cvalue_verified.py) asserts byte-for-byte identity of [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), and [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC) against [`../fval-verified/rocq/`](../fval-verified/rocq/), eliminating shim drift across domains.
- **Compile-time signature check:** Compiles cleanly with `ocamlfind ocamlopt -package zarith` on OCaml `5.5.2` and passes the full 106-op `CVALUE_CORE` signature & smoke check (`ocaml_compile_ok: true`, `signature_check_ok: true`).

### Symbol-by-Symbol Audit of [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (121 LoC)

Exactly **`37` `Zarith_shim.*` symbols** are referenced in [`./rocq/extracted/cvalue_core_rocq.ml`](./rocq/extracted/cvalue_core_rocq.ml) (all pure, total over `Z.t`, matching Rocq `Stdlib.ZArith.BinInt.Z`):

| Extracted Symbol(s) | Shim Implementation | Rocq Semantics & Edge-Case Audit |
| :--- | :--- | :--- |
| `z` | `type z = Z.t` | Arbitrary-precision Zarith integer (no machine-word overflow). |
| `z_zero`, `z_one`, `z_2p`, `z_2p1` | `Z.zero`, `Z.one`, `Z.shift_left p 1`, `Z.add (Z.shift_left p 1) Z.one` | Exact constants and binary positive literal constructors (`xO` / `xI`). |
| `z_pos_case`, `z_n_case`, `z_case` | Sign / parity case eliminators on `Z.t` | Exact eliminators for Rocq `positive`, `N`, and `Z`. |
| `z_succ`, `z_pred`, `z_double`, `z_succ_double`, `z_pred_double` | `Z.succ`, `Z.pred`, `Z.shift_left a 1`, `2*a + 1`, `2*a - 1` | Exact unary arithmetic and `Pos`/`Z` doubling helpers. |
| `z_add`, `z_sub`, `z_mul`, `z_opp`, `z_abs`, `z_min`, `z_max` | `Z.add`, `Z.sub`, `Z.mul`, `Z.neg`, `Z.abs`, `Z.min`, `Z.max` | Exact arbitrary-precision ring & order operations. |
| `z_eqb`, `z_leb`, `z_ltb`, `z_geb`, `z_gtb` | `Z.equal`, `Z.leq`, `Z.lt`, `Z.geq`, `Z.gt` | Exact total comparison predicates. |
| `z_fdiv`, `z_fmod`, `z_quot` | Totalized `Z.fdiv` (`b = 0 -> 0`), `a - b * fdiv(a, b)` (`b = 0 -> a`), and truncated `Z.div` (`b = 0 -> 0`) | Matches Rocq `Z.div`, `Z.modulo`, and `Z.quot` with total division-by-zero behavior. |
| `z_gcd`, `z_lcm` | Non-negative `Z.abs (Z.gcd a b)` (`(0,0) -> 0`) and `Z.abs (Z.lcm a b)` | Exact non-negative `gcd`/`lcm` matching Rocq `Z.gcd`/`Z.lcm`. |
| `z_land`, `z_lor`, `z_lxor`, `z_lnot` | `Z.logand`, `Z.logor`, `Z.logxor`, `Z.lognot` | Exact infinite two's-complement bitwise operations matching Rocq `Z.land`/`Z.lor`/`Z.lxor`/`Z.lnot`. |
| `z_log2` | `if Z.leq a Z.one then Z.zero else Z.of_int (Z.log2 a)` | Matches Rocq `Z.log2` (`0` for `a <= 1`, `floor(log2 a)` for `a >= 2`). |
| `z_pow`, `z_shiftr` | `Z.pow a (Z.to_int b)` (`0` for `b < 0`) and overflow-safe `Z.shift_right` / `Z.shift_left` | Matches Rocq `Z.pow` (bounded bit-widths) and `Z.shiftr` without `Z.Overflow` on large shifts. |

### Symbol-by-Symbol Audit of [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (361 LoC) & [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (125 LoC)

Exactly **`22` `Float_shim.*` symbols** (`3` rounding modes + `19` functions) are referenced in [`./rocq/extracted/cvalue_core_rocq.ml`](./rocq/extracted/cvalue_core_rocq.ml). Because both files are byte-identical to [`../fval-verified/rocq/`](../fval-verified/rocq/), the full audit in [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md) applies directly:

| Extracted Symbol(s) | Implementation | Flocq `BinarySingleNaN` Equivalence Audit |
| :--- | :--- | :--- |
| `NE`, `DN`, `UP` | Rounding modes mapping to C99 `FE_TONEAREST`, `FE_DOWNWARD`, `FE_UPWARD` | Exact directed rounding with `enter_round`/`leave_round` restoring `FE_TONEAREST`. |
| `f_zero`, `f_inf`, `f_max_fin`, `f_is_nan`, `f_sign`, `f_neg` | Bit-exact IEEE-754 constants, sign-bit inspection/flip, `classify_float` | Preserves `-0.0` vs. `+0.0` (`Int64.min_int` sign bit) and exact `FLT_MAX`/`DBL_MAX`. |
| `f_total_compare`, `f_ieee_compare` | Sign-magnitude total order (`NaN < -inf < ... < -0.0 < +0.0 < ... < +inf`) and IEEE-754 partial order | Matches `flt_total_compare` and `flt_ieee_compare` (`None` on `NaN`, `-0.0 == +0.0`). |
| `f_next`, `f_prev` | Format-specific ULP neighbor (`Int32` for `Single`, `Int64` for `Double`; `f_next(-0.0) = +0.0`) | Matches `flt_next`/`flt_prev` on both binary32 and binary64. |
| `f_add`, `f_sub`, `f_mul`, `f_div`, `f_floor`, `f_ceil`, `f_conv` | Native C `float`/`double` stubs in `float_shim_stubs.c` compiled with `-std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror` and `volatile` barriers | Eliminates binary64->binary32 double-rounding on `Single` arithmetic and casts; preserves signed zero on `floor`/`ceil`. |
| `f_of_Z`, `f_trunc_to_Z` | Pure arbitrary-precision Zarith `binary_normalize_z` and exact `Int64.bits_of_float` mantissa extraction | Double-rounding-free `Z -> float` and overflow-free `float -> option Z` across the entire `±DBL_MAX` range. |

### Frama-C-Facing Surface and Native Paths

The fork links `cvalue_core_rocq.ml`, extracted by [`./rocq/Extract.v`](./rocq/Extract.v) from the operations called by `int_val.ml`, `ival.ml`, `cvalue.ml`, `cvalue_forward.ml`, and `cvalue_backward.ml`; the differential harness links `cvalue_diff_rocq.ml`, extracted by [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) under identical directives, and [`./rocq/verify.sh`](./rocq/verify.sh) verifies block-for-block parity between the two modules. Remaining upstream-dictated native paths in the fork adapters are documented in [`./README.md`](./README.md#what-frama-c-links-and-what-the-harness-links): physical/structural equality shortcuts in `int_val.ml` (`join`, `narrow`, `widen`) and `ival.ml` (`narrow`), the `is_isotropic` fast path and weak-base / cardinality guards in `cvalue.ml` (`anisotropic_cast`, `diff_if_one`, `forward_comp_int`, `backward_comp_int_left`), `Bottom` / `Int -> Int_val.*` fast paths and untyped-`top` / `Long_Double` / exact-range float guards in `ival.ml`, and the `map_lookup` helper branch inside `cvalue_forward.ml` (`decode_assume_pointer_null`).

---

## 3. Precision Comparison vs. Live Frama-C 34.0~beta (106 Operations)

Measured live by [`./diff/run_diff.sh`](./diff/run_diff.sh) running [`./diff/diff_probe.ml`](./diff/diff_probe.ml) inside `framac-analysis:latest` (`Frama-C 34.0~beta`, `OCaml 5.5.2`, `DIFF_SEED=42`, `DIFF_RANDOM_CASES=150`, elapsed `0.057s`, recorded in [`./diff/diff_report.json`](./diff/diff_report.json)):

### Overall Reliability Summary

| Implementation | Ops Tested | Total Cases | WF Failures | Soundness Failures | Crashes |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **Verified `Cvalue_core` (Rocq + Flocq)** | 106 | 5,991 | **0** | **0** | **0** |
| **Frama-C `34.0~beta` (live `Frama_c_kernel` + `Eva`)** | 106 | 5,991 | 0 | **40** | **16** |

Every single one of Frama-C `34.0~beta`'s `56` sweep failures (`40` soundness failures in `api_iv_narrow` + `14` crashes in `api_iv_widen` + `1` crash in `api_cv_cast_int_to_int` + `1` crash in `api_cv_bitwise_not`) plus the `8` targeted bug witnesses in `known_bugs` is eliminated in `Cvalue_core` (`0` failures, `0` crashes).

### Overall Precision Comparison (`Cvalue_core` vs. Frama-C `34.0~beta`)

| Metric | Count | Share of 5,991 Cases |
| :--- | ---: | ---: |
| **Exact equality (`equal`)** | 5,128 | 85.60% |
| **`Cvalue_core` strictly tighter (`cvalue_core_tighter`)** | 264 | 4.41% |
| **Frama-C strictly tighter (`framac_tighter`)** | 514 | 8.58% |
| **Incomparable (`incomparable`)** | 29 | 0.48% |
| **Skipped (Frama-C unsound or crashed)** | 56 | 0.93% |

### Per-Operation Summary

- **58 of 106 operations achieve 100.00% exact equality** with live Frama-C `34.0~beta` (`0` wf failures, `0` soundness failures, `0` crashes, `0` precision differences):
  - Unified `Ival` (`19/43` ops): `api_iv_bottom` (1), `api_iv_zero` (1), `api_iv_one` (1), `api_iv_top` (1), `api_iv_inject_singleton` (6), `api_iv_inject_set` (20), `api_iv_inject_range` (7), `api_iv_inject_interval` (4), `api_iv_inject_float32` (9), `api_iv_inject_float64` (6), `api_iv_is_bottom` (55), `api_iv_contains_zero` (55), `api_iv_contains_non_zero` (55), `api_iv_project_small_set` (55), `api_iv_cast_int_to_int` (42), `api_iv_bitwise_not` (42), `api_iv_backward_mult_int_left` (64), `api_iv_cast_int_to_float` (28), `api_iv_cast_float_to_int` (30)
  - `Cvalue.V` (`32/48` ops): `api_cv_bottom` (1), `api_cv_top` (1), `api_cv_top_int` (1), `api_cv_singleton_zero` (1), `api_cv_merge_neutral_element` (1), `api_cv_inject_int` (4), `api_cv_inject_ival` (10), `api_cv_inject_float32` (9), `api_cv_inject_float64` (6), `api_cv_inject_ptr` (8), `api_cv_is_bottom` (16), `api_cv_contains_zero` (16), `api_cv_contains_non_zero` (16), `api_cv_cardinal_zero_or_one` (16), `api_cv_may_reach` (16), `api_cv_filter_base` (16), `api_cv_remove_escaping_locals` (16), `api_cv_replace_base` (16), `api_cv_is_included` (100), `api_cv_join` (100), `api_cv_narrow` (100), `api_cv_anisotropic_cast` (10), `api_cv_extract_bits` (10), `api_cv_sub_untyped_pointwise` (36), `api_cv_div` (36), `api_cv_forward_comp_int` (150), `api_cv_backward_comp_int_left` (150), `api_cv_backward_comp_float32_left_true` (6), `api_cv_backward_comp_float32_left_false` (6), `api_cv_backward_comp_float64_left_true` (6), `api_cv_backward_comp_float64_left_false` (6), `api_cv_backward_mult_int_left` (9)
  - `Cvalue_forward` & `Cvalue_backward` (`7/15` ops): `api_assume_non_zero` (10), `api_assume_pointer` (10), `api_assume_not_nan` (4), `api_forward_unop` (9), `api_forward_binop_float` (5), `api_rewrap_integer` (3), `api_reinterpret` (3)
- **Key precision & soundness highlights across the remaining 48 operations (all 100% sound on `Cvalue_core`):**
  - **Soundness/crash fixes:** `api_iv_narrow` (`40` Frama-C unsound on `{0}` vs `{-0.0}` / int vs float, `4` `Cvalue_core` tighter), `api_iv_widen` (`14` Frama-C crashes on int vs float, `46` `Cvalue_core` tighter), `api_cv_cast_int_to_int` (`1` Frama-C crash on float, `4` `Cvalue_core` tighter), `api_cv_bitwise_not` (`1` Frama-C crash on float).
  - **`Cvalue_core` strictly tighter (`264` total cases):** `api_iv_forward_comp_int` (`52` tighter, fixing `int_val.ml:549` `intersects i2 i2`), `api_iv_shift_right` (`38` tighter), `api_iv_bitwise_xor` (`37` tighter), `api_iv_bitwise_or` (`22` tighter), `api_iv_bitwise_and` (`15` tighter), `api_iv_widen` (`46` tighter), `api_cv_widen` (`9` tighter), `api_iv_cast_float_to_int_inverse` (`6` tighter), `api_cv_merge_distinct_bits` (`6` tighter), `api_assume_bounded` (`5` tighter), `api_assume_aligned` (`4` tighter), `api_backward_unop`/`api_backward_binop`/`api_backward_cast` (`2` tighter each).
  - **Frama-C strictly tighter (`514` total cases):** Primarily driven by `api_iv_widen` (`108`, threshold progression heuristics), `api_iv_join` (`70`, float-vs-int union representation), `api_iv_bitwise_{and,or,xor}` (`36`/`46`/`34`, bit-by-bit `BitwiseOperator`), `api_cv_merge_distinct_bits` (`44`, Frama-C's `Ival.merge_distinct_bits` bit-level set specialization), and arithmetic on small finite sets (`api_iv_{add,sub,mul,div,c_rem}`: `14`–`20` each).
  - **Representation differences (`29` incomparable cases):** Predominantly `F32(+0.0)` vs integer `{0}` classification (`api_iv_is_zero`/`is_int`/`is_float`/`cardinal_zero_or_one`: `2` each; `api_iv_is_included`: `3`), where `Cvalue_core` keeps `IFloat32` and `ISet [0]` canonically distinct so IEEE-754 `-0.0` vs `+0.0` bit patterns never conflate with integer `0`.

---

## 4. Real C99 `gcc`/`clang` Ground-Truth Oracle Audit

[`./diff/c99_cvalue_oracle.c`](./diff/c99_cvalue_oracle.c) (`1,415` LoC) validates `Cvalue_core` against real compiled C99 execution inside `framac-analysis:latest` (`GCC 14.2.0` and `Clang 19.1.7`):

- **Four-way compiler/optimization cross-check ([`./diff/run_diff.sh`](./diff/run_diff.sh)):**
  - `gcc -std=c99 -O2 -Wall -Wextra -Werror`
  - `gcc -std=c99 -O0 -Wall -Wextra -Werror`
  - `clang -std=c99 -O2 -Wall -Wextra -Werror`
  - `clang -std=c99 -O0 -Wall -Wextra -Werror`
  - All 4 compiled binaries agree **bit-for-bit** (`cmp` exit 0) on **`18,231` concrete C99 execution records**.
- **Undefined-behavior hygiene (strictly UB-free by construction):**
  - All float/int bit reinterpretations execute via `memcpy` between `float`/`uint32_t` and `double`/`uint64_t` (avoiding strict-aliasing UB).
  - All float-to-integer casts explicitly guard finiteness and representable target ranges (excluding ISO C99 §6.3.1.4 UB).
  - All pointer arithmetic, same-base pointer subtraction, and pointer comparisons stay strictly within allocated array bounds and one-past-the-end (`NULL` and distinct-base objects tested only with `==`/`!=`).
  - All signed integer arithmetic and shifts avoid signed overflow and out-of-range shift counts.
- **Concrete coverage (`18,231` records across `15` tags):**
  - `ENDIAN`: `1`, `REINT_F32`: `1,000`, `REINT_F64`: `1,000`
  - `F2I`: `2,026`, `I2F`: `1,052` (explicitly covering `±2^24`, `±2^53`, tie-to-even, and `(-1.0, +1.0)` including `-0.0`)
  - `IARITH`: `5,101`, `IBIT`: `1,719`, `IBIT1`: `37`, `ICAST`: `874`, `ICMP`: `996`, `ISHIFT`: `1,562`
  - `PTR_ADD`: `656`, `PTR_SUB_OFF`: `656`, `PTR_DIFF`: `736`, `PTR_CMP`: `816`
- **Verification result ([`./diff/diff_report.json`](./diff/diff_report.json)):**
  - [`./diff/diff_probe.ml`](./diff/diff_probe.ml) verifies every concrete C99 record against `Cvalue_core` on both exact singletons and enclosing abstract values: **`54,618` checks in `0.050s`, `0` failures** (`c99_oracle.enabled: true`, `c99_oracle.cvalue_core_failures: 0`, `c99_oracle.framac_failures: 0`).
