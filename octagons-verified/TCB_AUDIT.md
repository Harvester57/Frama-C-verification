# Trusted Computing Base (TCB) Audit & Precision Report (`Octagons_core`)

Independent TCB, extraction, precision, and C99 oracle audit for the formally verified `Octagons_core` relational octagon abstract domain in [`./README.md`](./README.md) (`145` API operations: `57` core differential + `88` extended C-expression / `HptmapVerified` parametric `*_hc` adapter operations over [`../hptmap-verified/README.md`](../hptmap-verified/README.md), integer congruence intervals `IvalVerified`, and IEEE-754 binary64 intervals `FvalVerified`).

All figures below were independently verified offline (`--network=none`) from clean container executions recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq 9.2.0 + Flocq 4.2.2 + `HptmapVerified` + Upstream CompCert 3.18 Proof & Axiom Boundary

### Toolchain & Proof Inventory

- **Container image:** `octagons-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, `OCaml 5.5.2`, `dune`, and `ocamlfind` (identical Track B layers before `LABEL` as [`../offsetmap-verified/docker/Dockerfile.rocq`](../offsetmap-verified/docker/Dockerfile.rocq)).
- **Clean build time:** `181.39s` in an isolated temporary multi-theory dune workspace (`HptmapVerified` + `IvalVerified` + `FvalVerified` + `OctagonsVerified`) via [`./rocq/verify.sh`](./rocq/verify.sh) (zero `.lia.cache` / `.nia.cache` / `.nra.cache` files written to the repository tree).
- **Proof holes & custom declarations:** **`0` `Admitted`**, **`0` `Axiom` / `Axioms`**, **`0` `Parameter` / `Parameters`**, **`0` `Conjecture`**, **`0` `Variable`** across all 10 `.v` source files (mechanically enforced in step `[1/6]` of [`./rocq/verify.sh`](./rocq/verify.sh) and in [`./tests/test_octagons_verified.py`](./tests/test_octagons_verified.py)).

| Rocq Source File | LoC | Theorems | Lemmas | `Print Assumptions` Checked |
| :--- | ---: | ---: | ---: | ---: |
| [`./rocq/OctTypes.v`](./rocq/OctTypes.v) | 801 | 0 | 36 | *(types, `HptmapVerified` maps, `oct_hc_hooks` & invariants)* |
| [`./rocq/OctDiamond.v`](./rocq/OctDiamond.v) | 1,755 | 71 | 40 | 71 |
| [`./rocq/OctLattice.v`](./rocq/OctLattice.v) | 3,737 | 74 | 36 | 74 |
| [`./rocq/OctTransfer.v`](./rocq/OctTransfer.v) | 2,458 | 43 | 46 | 43 |
| [`./rocq/OctCexp.v`](./rocq/OctCexp.v) | 2,860 | 30 | 39 | 30 |
| [`./rocq/OctApi.v`](./rocq/OctApi.v) | 782 | 27 | 0 | 27 |
| [`./rocq/OctCompCertBridge.v`](./rocq/OctCompCertBridge.v) | 1,220 | 54 | 10 | 54 |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 419 | 8 | 4 | 8 |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 588 | 0 | 0 | *(audit & extraction of `octagons_core_rocq`, the 40 values Frama-C names)* |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | 365 | 0 | 0 | *(extraction of `octagons_diff_rocq`, 148 roots, same directives)* |
| **Total** | **14,985** | **307** | **211** | **307** |

### Exact `Print Assumptions` Audit (307 Top-Level Theorems -- 0 Custom Axioms)

[`./rocq/Extract.v`](./rocq/Extract.v) executes `Print Assumptions` on all `307` top-level well-formedness, soundness, parametric `*_hc` equivalence, negative-witness, and upstream CompCert `3.18` bridge theorems across all `7` theorem-bearing modules, and step `[3/6]` of [`./rocq/verify.sh`](./rocq/verify.sh) mechanically verifies a strict partition (`zero_custom_axioms: true`, `zero_axioms_core: true`, `unexpected_axioms: []`):

1. **103 Completely Axiom-Free Theorems (`Closed under the global context`):**
   - All `8` theorems in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): formal refutations (`refute_buggy_self_indirect_sub_delta`, `refute_buggy_minuspp_unscaled`, `refute_buggy_eval_ne_missing`) and matching fixed-implementation soundness/witness theorems for all 3 live Frama-C `34.0~beta` `octagons.ml` defects.
   - All discrete integer-only, Patricia-map (`HptmapVerified`), bit-level memory-zone (`oct_mzone`), reverse-index (`oes_rev`), and parametric `wf_oct_hc_hooks` equivalence theorems across [`./rocq/OctDiamond.v`](./rocq/OctDiamond.v), [`./rocq/OctLattice.v`](./rocq/OctLattice.v), [`./rocq/OctTransfer.v`](./rocq/OctTransfer.v), [`./rocq/OctCexp.v`](./rocq/OctCexp.v), [`./rocq/OctApi.v`](./rocq/OctApi.v), and [`./rocq/OctCompCertBridge.v`](./rocq/OctCompCertBridge.v) whose definitions do not traverse Flocq's real-valued floating-point arithmetic (`B2R` / `round radix2`).
2. **204 `Stdlib.Reals`-Only Theorems (`unexpected_axioms: []`):**
   - Theorems over unified `oct_val` (`OVInt | OVFloat`), `diamond`, `oct_state`, `oct_ext_state`, and CompCert `Float`/`Float32`/`Vfloat`/`Vsingle` operations that reference Flocq `4.2.2`'s `R`-valued IEEE-754 rounding specification (`fval_add_real`, `fval_sub_real`, `gamma_fval_real`, `Floats.Float`, `Floats.Float32`).
   - Every one of these `204` theorems depends **exclusively** on the 4 standard `Stdlib.Reals` axioms required by Flocq `4.2.2`:
     1. `ClassicalDedekindReals.sig_forall_dec`
     2. `ClassicalDedekindReals.sig_not_dec`
     3. `Classical_Prop.classic`
     4. `FunctionalExtensionality.functional_extensionality_dep`

### Parametric `HptmapVerified` Hash-Consing Soundness (`oct_hc_hooks`)

- Every Patricia-backed state and memory-zone operation in [`./rocq/OctLattice.v`](./rocq/OctLattice.v), [`./rocq/OctTransfer.v`](./rocq/OctTransfer.v), and [`./rocq/OctCexp.v`](./rocq/OctCexp.v) is parameterized by `oct_hc_hooks` carrying `intern` functions (returning semantically equivalent `ptree`s) and sound `fast_eq` / `val_eq` predicates (`fast_eq a b = true -> a = b`).
- Under `wf_oct_hc_hooks h`, every `*_hc` operation is formally proved to preserve `wf_oct` / `wf_oct_ext` and produce the exact same mathematical meaning as its pure default counterpart (for example, `oct_join_hc_sound`, `oct_widen_hc_sound`, `oct_narrow_hc_sound`, `oct_is_included_hc_sound`, `oct_assign_self_shift_hc_sound`, `oct_ext_join_hc_sound`, `oct_ext_kill_mzone_hc_sound`, `oct_assign_cexp_hc_sound`).
- Therefore, passing OCaml physical equality `(==)` as `fast_eq` and weak hash-consing `intern` in the unverified adapter (`verified_octagon.ml`) never violates soundness, while the extracted core itself remains 100% pure (`0 ==`, `0` mutable references).

### Direct Upstream CompCert 3.18 `Integers`, `Floats` & `Values` Bridge

- **Zero manual CompCert mirrors:** [`./rocq/OctCompCertBridge.v`](./rocq/OctCompCertBridge.v) (`1,220` LoC, `54` Theorems, `10` Lemmas, `zero_custom_axioms: true`) imports upstream `coq-compcert.3.18` directly (`compcert.lib.Coqlib`, `compcert.lib.Integers`, `compcert.lib.Floats`, `compcert.common.Values`) alongside `IvalCompCertBridge` and `FvalCompCertBridge`.
- **Concrete coverage (`54` Theorems, `10` Lemmas):**
  - **32-bit `Integers.Int` (`18` theorems):** signed no-overflow, signed wraparound, and unsigned `add`/`sub`/`neg`; `Int.cmp` and `Int.cmpu` forward evaluation and backward guard assumption; checked signed/unsigned assignment; `sign_ext` and `zero_ext` assignments; copy-offset and self-shift assignments.
  - **64-bit `Integers.Int64` (`16` theorems):** signed no-overflow, signed wraparound, and unsigned `add`/`sub`/`neg`; `Int64.cmp` and `Int64.cmpu` forward evaluation and backward guard assumption; checked signed/unsigned assignment; copy-offset and self-shift assignments.
  - **IEEE-754 `Floats.Float` & `Floats.Float32` (`9` theorems):** `diamond_from_intervals`, `diamond_neg`, `eval_cmp`, interval `add`/`sub`/`neg`, `Float32.to_double` diamond lifting, `oct_add_diamond`, and `oct_assign_const`.
  - **CompCert `Values.val` environments & `oct_cexp` bridge (`11` theorems):** relational assignment, guard preservation, and `MinusPP`/`PlusPI` C-expression soundness across `Vint`, `Vlong`, `Vfloat`, and `Vsingle`.

---

## 2. OCaml Extraction & Shim Audit

### Extracted Code Hygiene ([`./rocq/extracted/octagons_core_rocq.ml`](./rocq/extracted/octagons_core_rocq.ml), [`./rocq/extracted/octagons_diff_rocq.ml`](./rocq/extracted/octagons_diff_rocq.ml))

- **Two modules, one set of directives:** [`./rocq/Extract.v`](./rocq/Extract.v) extracts the `40` values that a Frama-C file names (`37` `OctApi.api_*` operations, `IvalSpec.make_or_bottom`, `OctCexp.oct_ctyp_kind` and `OctCexp.oct_cexp_typ`) to `octagons_core_rocq`, the module Frama-C links. [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) states the same `143` directives and extracts `148` roots, the `145` `OctApi.api_*` values and those three values (so every root of `Extract.v`), to `octagons_diff_rocq`, which the differential harness links. Gate 4 of [`./rocq/verify.sh`](./rocq/verify.sh) checks that both fresh extractions are identical to the committed files, that both files state the same directives, that every root of `Extract.v` is a root of `ExtractDiff.v`, and that every block of `octagons_core_rocq.{ml,mli}` appears verbatim in `octagons_diff_rocq.{ml,mli}` (`738` and `401` blocks), so the code Frama-C links is code of the module the harness links. The differential probe runs `57` operations; `8` of the `40` values of `Extract.v` are among them (`api_ov_top`, `api_ov_is_top`, `api_ov_singleton_int`, `api_ov_narrow`, `api_ov_add`, `api_ov_sub`, `api_oct_related_diamonds`, `api_oct_entries`).
- **Size:** `octagons_core_rocq`: `4,284` LoC `.ml` + `1,084` LoC `.mli`; `octagons_diff_rocq`: `5,588` LoC `.ml` + `1,545` LoC `.mli`.
- **Zero unsafe constructs (both modules):** **`0` `Obj.magic`** (`zero_obj_magic: true`), **`0` `assert false`** (`zero_assert_false: true`), **`0` physical equality (`==`)** (`zero_physical_equality: true`), **`0` mutable references (`ref`, `:=`, `mutable`)** (`zero_mutable_refs: true`) -- achieved by exporting clean non-dependent types in [`./rocq/OctApi.v`](./rocq/OctApi.v) and pruning unreachable Stdlib/Flocq helpers in [`./rocq/Extract.v`](./rocq/Extract.v) and [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v).
- **Compile-time signature check:** Compiles cleanly with `ocamlfind ocamlopt -package zarith` on OCaml `5.5.2` linked against `float_shim_stubs.o` (`-lm`), passing the typed 40-value `OCTAGONS_CORE` signature on `octagons_core_rocq`, the 148-value `OCTAGONS_DIFF` signature on `octagons_diff_rocq` (its `145` `api_*` names checked against `OctApi.v`) & the `*_hc` `(==)` runtime smoke check on `octagons_diff_rocq` in [`./rocq/verify.sh`](./rocq/verify.sh) (`ocaml_compile_ok: true`, `signature_check_ok: true`).

### Audited Shims (Byte-Identical to `fval-verified/rocq/`)

All three shim files are mechanically verified byte-identical to the audited shims in [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md) (enforced by [`./tests/test_octagons_verified.py`](./tests/test_octagons_verified.py)):

1. **[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC, `31` referenced symbols):**
   - Symbols referenced by `octagons_diff_rocq.ml` (`octagons_core_rocq.ml` references all of them except `z_pow`): `z`, `z_zero`, `z_one`, `z_2p`, `z_2p1`, `z_pos_case`, `z_n_case`, `z_pred_double`, `z_double`, `z_add`, `z_sub`, `z_mul`, `z_opp`, `z_abs`, `z_min`, `z_max`, `z_compare`, `z_eqb`, `z_leb`, `z_ltb`, `z_geb`, `z_gtb`, `z_fdiv`, `z_fmod`, `z_gcd`, `z_lcm`, `z_pow`, `z_land`, `z_lxor`, `z_log2`, `z_shiftl`, `z_shiftr`.
   - All pure, total arbitrary-precision operations over `Z.t` matching Rocq `Stdlib.ZArith.BinInt.Z` (including total floor division `a / 0 = 0`, `a mod 0 = a`, non-negative `gcd`/`lcm`, `z_pow` returning `0` for negative exponents, and bitwise operations powering `HptmapVerified` branching-bit computation).
2. **[`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC, `11` referenced symbols):**
   - Symbols referenced by `octagons_diff_rocq.ml` and by `octagons_core_rocq.ml`: `DN`, `UP`, `f_zero`, `f_inf`, `f_max_fin`, `f_is_nan`, `f_is_finite`, `f_total_compare`, `f_ieee_compare`, `f_neg`, `f_add`.
   - Provides bit-exact IEEE-754 binary64 classification, sign-magnitude total ordering (`NaN < -inf < ... < -0.0 < +0.0 < ... < +inf`), IEEE-754 comparison (`-0.0 == +0.0`, `None` on `NaN`), pure sign-bit negation, and directed-rounding `f_add` (`DN`/`UP`) via `float_shim_stubs.c`.
3. **[`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC):**
   - Compiled with `gcc -std=c99 -O2 -fPIC -frounding-math -Wall -Wextra -Werror`.
   - Wraps every directed-rounding operation in `enter_round` / `leave_round` (`fegetround()` / `fesetround()`), unconditionally restoring the caller's rounding mode (`FE_TONEAREST`) and using `volatile` operands + `-frounding-math` to prevent compiler constant folding or instruction reordering across rounding-mode changes.

### TCB Summary & Caveats

The remaining Trusted Computing Base consists of:
1. The **Rocq `9.2.0` kernel** + OCaml extraction mechanism + `HptmapVerified` Patricia-map theory + Flocq `4.2.2` IEEE-754 definitions + upstream `coq-compcert.3.18` `Integers`/`Floats`/`Values` definitions + the 4 standard `Stdlib.Reals` axioms (used only by the `204` Flocq/float-backed theorems; `0` axioms for the `103` discrete, Patricia-map, and negative-witness theorems).
2. The **OCaml `5.5.2` compiler**, **Zarith `1.14` / GMP**, **GCC `14.2.0` + glibc `libm`**, and the audited `607`-LoC shim layer (`zarith_shim.ml` + `float_shim.ml` + `float_shim_stubs.c`).
3. The independent compiled C99 relational oracle (Section 4) executes concrete C99 integer and IEEE-754 relational sequences directly under both `gcc` and `clang` (`-O2` and `-O0`) without invoking `float_shim_stubs.c`, validating that `Octagons_core` matches real compiled C99 semantics end-to-end.

---

## 3. Precision Comparison vs. Live Frama-C 34.0~beta (57 Operations)

Measured live by [`./diff/run_diff.sh`](./diff/run_diff.sh) running [`./diff/diff_probe.ml`](./diff/diff_probe.ml) inside `framac-analysis:latest` (`Frama-C 34.0~beta`, `OCaml 5.5.2`, `DIFF_SEED=42`, `DIFF_RANDOM_CASES=150`, elapsed `0.691s`, recorded in [`./diff/diff_report.json`](./diff/diff_report.json)):

### Overall Reliability Summary

| Implementation | Ops Tested | Total Cases | WF Failures | Soundness Failures | Crashes |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **Verified `Octagons_core` (Rocq + Flocq)** | 57 | 7,443 | **0** | **0** | **0** |
| **Frama-C `34.0~beta` (live `Frama_c_kernel` + Eva octagon)** | 57 | 7,445 | 0 | **2** | 0 |

Frama-C `34.0~beta`'s `2` soundness failures correspond directly to the live `frama-c -eva -eva-domains octagon` C-program reproductions of `bug_octagon_self_indirect_sub_delta` (`oct_assign_self_shift`) and `bug_octagon_minuspp_unscaled` (`oct_assume_rel`).

### Overall Precision Comparison (`Octagons_core` vs. Frama-C `34.0~beta`)

| Metric | Count | Share of 7,443 Cases |
| :--- | ---: | ---: |
| **Exact equality (`equal`)** | 6,948 | 93.35% |
| **`Octagons_core` strictly tighter (`octagons_core_tighter`)** | 9 | 0.12% |
| **Frama-C strictly tighter (`framac_tighter`)** | 484 | 6.50% |
| **Incomparable (`incomparable`)** | 3 | 0.04% |
| **Skipped (Frama-C unsound)** | 2 | 0.03% |

### Per-Operation Breakdown

- **43 of 57 operations achieve 100.00% exact equality** with live Frama-C `34.0~beta` (`0` wf failures, `0` soundness failures, `0` crashes, `0` precision differences):
  - Canonical pairs & scalar `oct_val` (`8/15` ops): `make_pair` (25), `ov_top` (2), `ov_is_top` (43), `ov_kind` (43), `ov_singleton_int` (41), `ov_range_int` (5), `ov_singleton_float` (14), `ov_neg` (43)
  - Relational `diamond` (`7/11` ops): `diamond_top` (2), `diamond_is_top` (11), `diamond_make` (26), `diamond_swap` (11), `diamond_neg` (11), `diamond_is_included` (65), `diamond_from_intervals` (36)
  - Octagon state, lattice & invalidation (`19/19` ops): `oct_top` (1), `oct_is_top` (150), `oct_find` (150), `itv_find` (150), `rel_find` (150), `dep_find` (150), `oct_related_diamonds` (150), `oct_set_interval` (150), `oct_narrow_interval` (150), `oct_set_deps` (150), `oct_add_diamond` (150), `oct_add` (150), `oct_is_included` (150), `oct_join` (150), `oct_narrow` (150), `oct_widen` (150), `oct_forget_var` (150), `oct_kill_zone` (150), `oct_kill_zones` (150)
  - Evaluation, guards & assignments (`9/12` ops): `oct_eval_add` (150), `oct_eval_sub` (150), `oct_infer_var_interval` (150), `oct_assume_cmp` (150), `oct_reduce_from_intervals` (150), `oct_assign_const` (150), `oct_assign_copy_offset` (150), `oct_assign_unknown` (150), `oct_assign_int_checked` (150)
- **14 operations with precision differences or Frama-C soundness failures (all 100% sound on `Octagons_core`):**

| Operation | Cases | Equal | `Octagons_core` Tighter | Frama-C Tighter | Incomparable | Frama-C Failures (Skipped) | Reason for Difference |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `ov_is_included` | 288 | 285 | 0 | 0 | 3 | 0 | `3` cases reflect discrete `Ival.Set` vs single congruence-interval hull / signed-zero inclusion boundary differences. |
| `ov_join` | 288 | 262 | 0 | 26 | 0 | 0 | Frama-C `Ival` retains small discrete sets (`Set`), whereas `IvalVerified` forms the sound congruence-interval hull `[min..max] r%m`. |
| `ov_narrow` | 288 | 278 | 6 | 4 | 0 | 0 | `IvalVerified` modular congruence narrowing is tighter on `6` integer cases; `fval_narrow_real` preserves `[-0.0, +0.0]` on real-0 intersections (`4` Frama-C tighter). |
| `ov_widen` | 288 | 283 | 0 | 5 | 0 | 0 | Minor threshold progression differences between `IvalVerified`/`FvalVerified` and Frama-C widening heuristics (both 100% sound). |
| `ov_add` | 288 | 177 | 0 | 111 | 0 | 0 | `fval_add_real` conservatively falls back to `FvalSpec.top` whenever an endpoint is infinite or `NaN` may be present, whereas Frama-C `Fval.add` tracks infinite bounds and NaN flags separately. |
| `ov_sub` | 288 | 178 | 0 | 110 | 0 | 0 | Same `fval_sub_real` infinite/NaN fallback to `FvalSpec.top` (100% real-sound). |
| `ov_apply` | 576 | 355 | 0 | 221 | 0 | 0 | Direct dispatch to `ov_add` (`111`) and `ov_sub` (`110`). |
| `diamond_join` | 65 | 63 | 0 | 2 | 0 | 0 | Inherited from `ov_join` (`Ival.Set` vs congruence-interval hull). |
| `diamond_narrow` | 65 | 63 | 2 | 0 | 0 | 0 | Inherited from tighter `ov_narrow` integer congruence narrowing (`2` tighter). |
| `diamond_widen` | 65 | 64 | 0 | 1 | 0 | 0 | Inherited from `ov_widen` threshold heuristic (`1` case). |
| `diamond_transitive` | 65 | 61 | 0 | 4 | 0 | 0 | Inherited from `fval_add_real` / `fval_sub_real` infinite/NaN fallback on float diamonds. |
| `oct_eval_cmp` | 150 | 150 | 1 | 0 | 0 | 0 | `bug_octagon_eval_ne_missing`: on `y = x + 1`, `Octagons_core` proves `x != y` is `OTrue` while Frama-C `34.0~beta` leaves it `{0; 1}`. |
| `oct_assume_rel` | 150 | 150 | 0 | 0 | 0 | **1 unsound** | `bug_octagon_minuspp_unscaled`: live Frama-C marks reachable `p - q == 1` branch dead code (unscaled `MinusPP`), while `Octagons_core` is sound. |
| `oct_assign_self_shift` | 150 | 150 | 0 | 0 | 0 | **1 unsound** | `bug_octagon_self_indirect_sub_delta`: live Frama-C proves `diff == 1` valid on `a[a[0]] = a[a[0]] + 1` (concrete `diff == 2`), while `Octagons_core` returns `Top`. |

---

## 4. Real C99 `gcc`/`clang` Relational Ground-Truth Oracle Audit

[`./diff/c99_octagons_oracle.c`](./diff/c99_octagons_oracle.c) (`1,322` LoC) validates `Octagons_core` against real compiled C99 relational integer and IEEE-754 floating-point execution inside `framac-analysis:latest` (`GCC 14.2.0` and `Clang 19.1.7`):

- **Four-way compiler/optimization cross-check ([`./diff/run_diff.sh`](./diff/run_diff.sh)):**
  - `gcc -std=c99 -O2 -Wall -Wextra -Werror`
  - `gcc -std=c99 -O0 -Wall -Wextra -Werror`
  - `clang -std=c99 -O2 -Wall -Wextra -Werror`
  - `clang -std=c99 -O0 -Wall -Wextra -Werror`
  - All 4 compiled binaries agree **bit-for-bit** (`cmp` exit 0) on **`25,254` concrete C99 execution records**.
- **Undefined-behavior hygiene (strictly conforming C99, zero UB, no `-lm` / no `__int128`):**
  - Exact 128-bit signed arithmetic is implemented in pure C99 (`i128_t` struct over `int64_t hi; uint64_t lo`) to compute mathematical sums, differences, and overflow flags without signed integer overflow UB.
  - All IEEE-754 `float` (binary32) and `double` (binary64) bit patterns are converted via `memcpy` (no strict-aliasing UB) and canonicalized (`NAN` for all NaNs) for bit-exact 4-way comparison.
- **Concrete coverage (`25,254` records across 5 categories / 11 tags):**
  1. **Relational integer assignments (`i8`, `u8`, `i16`, `u16`, `i32`, `u32`, `i64`, `u64`):** `IASSIGN_CONST`, `IASSIGN_COPY_OFF`, `IASSIGN_SELF_SHIFT`, and `IASSIGN_CAST` (both mathematical and wrapped C99 values with explicit overflow flags).
  2. **Transitive chains (`(x, y) + (y, z) -> (x, z)`, all 4 sign combinations `pp`/`pm`/`mp`/`mm`):** `ITRANS` (all 8 integer types) and `FTRANS` (`f32`/`f64`).
  3. **Branch guards (`x +- y cmp c` across `lt`/`le`/`gt`/`ge`/`eq`/`ne`, taken and not-taken):** `IGUARD` and `FGUARD`.
  4. **IEEE-754 float edge cases (`-0.0`, `+0.0`, subnormals, large finite values, `+/-inf`, `NaN`, exact vs. rounded round-trips):** `FEDGE`.
  5. **Join/merge diamond patterns (`parallel_shift`, `anti_shift`, `same_diff`, `same_sum`, `neg_swap`, plus seeded random joins):** `IJOIN` and `FJOIN`.
- **Verification result ([`./diff/diff_report.json`](./diff/diff_report.json)):**
  - [`./diff/diff_probe.ml`](./diff/diff_probe.ml) replays all `25,254` concrete C99 records against `Octagons_core`: **`34,126` checks in `0.047s`, `0` failures** (`c99_oracle.enabled: true`, `c99_oracle.octagons_core_failures: 0`).
