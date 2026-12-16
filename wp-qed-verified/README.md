# `WpQed_core`: Formally Verified Model of Frama-C WP and Qed Simplifier

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A term language with integer terms, integer-indexed array terms and boolean terms, with constructor functions that rewrite terms, an evaluator over an environment, and substitution. Further modules define functions on concrete integers for fixed-width conversions and bitwise operations, on floating-point bit patterns, and on addresses given as a base and an offset with a memory that maps an address to an integer.
>
> **Central types:** `qint` (inductive type, `10` constructors, [`QedCore.v`](./rocq/QedCore.v)); `qarr` (inductive type, `3` constructors, [`QedCore.v`](./rocq/QedCore.v)); `qbool` (inductive type, `13` constructors, [`QedCore.v`](./rocq/QedCore.v)); `wp_addr` (record, `2` fields, [`WpMemory.v`](./rocq/WpMemory.v)).
>
> **Limits of the model:**
>
> - Terms are integer terms, arrays from integers to integers and boolean terms; real-valued terms, records, function applications and quantifiers are not constructors. (`qint` in [`QedCore.v`](./rocq/QedCore.v))
> - The integer-conversion, bitwise, floating-point and memory operations take concrete integers, booleans and addresses, not terms. (`api_to_cint` in [`WpQedApi.v`](./rocq/WpQedApi.v))
> - Memory is a function from an address (a base and an offset) to an integer. (`typed_mem` in [`WpMemory.v`](./rocq/WpMemory.v))
> - Floating-point values use a representation with a single NaN; NaN payloads are not modelled. (`f32` in [`WpFloat.v`](./rocq/WpFloat.v))
>
> **Operations:** `111` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `37` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `16` class B, `94` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `3` of the operations that analyses call received the same arguments in every counted call. Analyses also call `2` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

`WpQed_core` is a Rocq `9.2.0` formal model, verification suite, and extracted OCaml core covering the **Frama-C `34.0~beta` (Selenium) WP and Qed simplifier** across 14 upstream modules (`qed/term.ml`, `wp/Cint.ml`, `wp/Cmath.ml`, `wp/TacBitrange.ml`, `wp/Cfloat.ml`, `wp_share/why3/frama_c_wp/cfloat.mlw`, `wp/CodeSemantics.ml`, `wp/MemBytes.ml`, `wp/MemAddr.ml`, `wp/MemMemory.ml`, `wp/MemTyped.ml`, `wp/MemVar.ml`, `wp/MemLoader.ml`, `wp/RefUsage.ml`, `wp/Cstring.ml`) spanning four subsystems:

- **Qed Core & WP Integer Arithmetic** ([`./rocq/QedCore.v`](./rocq/QedCore.v), [`./rocq/WpArith.v`](./rocq/WpArith.v)): term normalization, contextual `consequence`, affine/GCD congruence rules, truncated `cdiv`/`cmod`, array `Aget`/`Aset`/`Acst` equality and alpha-safe substitution, `Cint` range/conversion simplification, `CBool` downcast guard, and `a > 0`-guarded `Cmath.pow`.
- **WP Bitwise, Shifts & Bitmasks** ([`./rocq/WpBitwise.v`](./rocq/WpBitwise.v)): arbitrary-precision two's-complement `Z` bitwise algebra (`lnot`, `land`, `lor`, `lxor`, `lsl`, `lsr`, `bit_test`), overflow-safe guarded shift/bit-test rewrites, strict-sign `smp_cmp_with_lsl`, non-negative-shift `smp_eq_with_lsl_cst`, `TacBitrange.land_leq`, and the 3-valued `Masks` domain.
- **WP Floating-Point Simplifier** ([`./rocq/WpFloat.v`](./rocq/WpFloat.v)): IEEE-754 `binary32` and `binary64` semantics via Flocq `4.2.2`, preserving `-0.0` vs. `+0.0`, `NaN`, `+/-inf`, subnormals, exact RNE overflow thresholds (`max_real + 1/2 ulp`), `RTZ`/`RTN`/`RTP` clamping, `option sign`, `f_to_bool`, single-rounding conversions, and `is_uint32`-guarded `MemBytes` float codecs.
- **WP Memory Models (`Typed`, `Typed+ref`, `Typed+cast`)** ([`./rocq/WpMemory.v`](./rocq/WpMemory.v)): `MemAddr` ranges/validity/separation/inclusion and pointer-width-truncated `int_of_addr`, collision-free `Chunk.rank` (including 128-bit integers), `eqmem`/`memcpy`/`havoc`, order-preserving and in-bounds-guarded 2D `MemLoader`, padding- and pointer-depth-aware `Layout.fits`, `MemVar` 2D range checks, `loc_compare`, `CREF` initialization, `const`-aware `valid_base`, `RefUsage` fixpoint, `Cstring` signed-char bounds, and explicit `Typed+cast` aliasing soundness characterization.

The theory stands directly on upstream `Stdlib`, `coq-flocq 4.2.2`, and `coq-compcert 3.18` (`Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, `ClightBigstep`) with zero manual CompCert mirrors, zero `Admitted`, and zero custom axioms.

Verification and differential metrics are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (generated by [`./rocq/verify.sh`](./rocq/verify.sh)) and [`./diff/diff_report.json`](./diff/diff_report.json) (generated by [`./diff/run_diff.sh`](./diff/run_diff.sh)), and audited by [`./tests/test_wp_qed_verified.py`](./tests/test_wp_qed_verified.py).

---

## Verification Summary

| Metric | Value | Source |
| :--- | :--- | :--- |
| Rocq gates passed | `6/6` (`0` `Admitted`, `0` custom axioms, `0` unexpected axioms) | [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| Proved statements | `448` (`353` Theorems + `95` Lemmas) across `9` `.v` files (`7,124` LoC) | [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| Assumption classes | `274` closed, `77` Stdlib.Reals-only, `2` Stdlib.Reals + CompCert `Events` (`WpQedCompCertBridge.v` only) | [`./rocq/rocq_report.json`](./rocq/rocq_report.json) |
| CompCert `3.18` bridge | `41` Theorems + `21` Lemmas (`17` closed, `22` Reals, `2` `ClightBigstep`) | [`./rocq/WpQedCompCertBridge.v`](./rocq/WpQedCompCertBridge.v) |
| Exported OCaml API | `148` operations (`111` verified + `37` `_upstream`), zero `Obj.magic`/`assert false`/`==`/mutable refs/`Rdefinitions`/`Classical` | [`./rocq/extracted/wp_qed_core_rocq.mli`](./rocq/extracted/wp_qed_core_rocq.mli) |
| Part A (C99 oracle) | `519` lines (`18/18` facts + `501` parameterized records), 4-way byte-identical (`gcc`/`clang` x `-O0`/`-O2`) + ASan/UBSan clean | [`./diff/diff_report.json`](./diff/diff_report.json) |
| Part B (live CLI WP) | `24/24` live CLI defect reproducers + `24/24` sound sibling controls passed | [`./diff/diff_report.json`](./diff/diff_report.json) |
| Part C (seeded C99+ACSL) | `44/44` seeded programs (`seed=42`) verified under both `frama-c -wp` and native `gcc`, `0` crashes | [`./diff/diff_report.json`](./diff/diff_report.json) |
| Part D (live OCaml API) | `10/10` direct OCaml API defects reproduced + `1,290/1,290` randomized comparisons (`0` mismatches) | [`./diff/diff_report.json`](./diff/diff_report.json) |
| Part E (extracted replay) | `148/148` exported ops covered, `13,425` checks (`0` failures), `8/8` deliberate mutants caught | [`./diff/diff_report.json`](./diff/diff_report.json) |

---

## File Index

| File | Role |
| :--- | :--- |
| [`./rocq/QedCore.v`](./rocq/QedCore.v) | Qed boolean/logical normalization, contextual `consequence`, affine/GCD congruence, `cdiv`/`cmod`, array `Aget`/`Aset`/`Acst` equality and substitution (`22` Theorems, `28` Lemmas; `100%` closed) |
| [`./rocq/WpArith.v`](./rocq/WpArith.v) | `Cint` range/conversion simplification, `CBool` downcast guard, Euclidean `cdiv`/`cmod`, `Cmath` `abs` and `a > 0`-guarded `pow` (`14` Theorems, `11` Lemmas; `100%` closed) |
| [`./rocq/WpBitwise.v`](./rocq/WpBitwise.v) | Two's-complement `Z` bitwise/shift/bit-test rewrites, overflow-safe shifts, strict-sign `smp_cmp_with_lsl`, `TacBitrange.land_leq`, and `Masks` domain (`38` Theorems, `23` Lemmas; `100%` closed) |
| [`./rocq/WpFloat.v`](./rocq/WpFloat.v) | Flocq `4.2.2` IEEE-754 `binary32`/`binary64` constant folding, `round_of_real`, `cfloat.mlw` overflow/rounding/sign models, `f_to_bool`, and `MemBytes` codec (`75` Theorems, `10` Lemmas) |
| [`./rocq/WpMemory.v`](./rocq/WpMemory.v) | `MemAddr`, `MemTyped`, `MemMemory`, `MemLoader`, `Cstring`, `RefUsage`, `MemVar`, `Layout.fits`, and `Typed+cast` soundness (`90` Theorems, `2` Lemmas; `100%` closed) |
| [`./rocq/WpQedApi.v`](./rocq/WpQedApi.v) | Flat `WP_QED_CORE` extraction boundary (`148` `api_*` operations: `111` verified + `37` `_upstream`) and `5` API-level theorems |
| [`./rocq/WpQedCompCertBridge.v`](./rocq/WpQedCompCertBridge.v) | Direct upstream CompCert `3.18` bridge (`Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, `ClightBigstep`; `41` Theorems, `21` Lemmas) |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `34` paired `refute_buggy_*` and `fixed_*_satisfies_spec` witnesses (`68` Theorems) covering all `26` live-reproduced defects plus `8` model-level refutations |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all `353` Theorems and native OCaml + Zarith extraction directives for the `27` Frama-C-facing operations (`wp_qed_core_rocq`) |
| [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) | Identical extraction directives for all `151` differential-harness roots (`3` helpers + `148` `api_*` operations into `wp_qed_diff_rocq`) |
| [`./rocq/extracted/wp_qed_core_rocq.ml`](./rocq/extracted/wp_qed_core_rocq.ml), [`./rocq/extracted/wp_qed_core_rocq.mli`](./rocq/extracted/wp_qed_core_rocq.mli) | Committed Frama-C-facing OCaml extraction (`1,354` / `360` LoC; byte-identical to fresh Rocq extraction) |
| [`./rocq/extracted/wp_qed_diff_rocq.ml`](./rocq/extracted/wp_qed_diff_rocq.ml), [`./rocq/extracted/wp_qed_diff_rocq.mli`](./rocq/extracted/wp_qed_diff_rocq.mli) | Committed differential-harness OCaml extraction (`4,303` / `1,183` LoC; byte-identical to fresh Rocq extraction) |
| [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) | Extraction shims, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml), [`../fval-verified/rocq/float_shim.ml`](../fval-verified/rocq/float_shim.ml), and [`../fval-verified/rocq/float_shim_stubs.c`](../fval-verified/rocq/float_shim_stubs.c) |
| [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json) | Offline 6-gate verification script and audited report |
| [`./diff/c99_wp_qed_oracle.c`](./diff/c99_wp_qed_oracle.c), [`./diff/diff_driver.py`](./diff/diff_driver.py), [`./diff/seeded_snippets.py`](./diff/seeded_snippets.py), [`./diff/diff_probe_upstream.ml`](./diff/diff_probe_upstream.ml), [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml), [`./diff/run_diff.sh`](./diff/run_diff.sh), [`./diff/diff_report.json`](./diff/diff_report.json) | Offline 5-part differential suite, `24` live CLI reproducers + `24` controls under `./diff/live/`, and report |
| [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) | Track B verification image `wp-qed-rocq:local` |
| [`./tests/test_wp_qed_verified.py`](./tests/test_wp_qed_verified.py) | Host QA test suite and optional offline Docker integration replay |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base audit and explicit scope/modeling caveats |
| [`../docs/PLAN_WP_QED_VERIFIED.md`](../docs/PLAN_WP_QED_VERIFIED.md) | Verification plan, defect catalog, and shipped results |

---

## Confirmed Live Defects (Frama-C `34.0~beta` Selenium)

All `26` live-reproduced defects are tracked as open GitHub issues (`#154`..`#179`, labeled `upstream-pending`) on `Harvester57/Frama-C-verification`. Together, Part B (`24` CLI reproducers covering `20` distinct issues) and Part D (`10` direct OCaml API probes covering `6` additional issues plus `4` overlapping issues) reproduce all `26` defects against live Frama-C `34.0~beta`.

| Issue | Defect ID | Class | Upstream Location | Reproduced In | Rocq Witness |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [#154](https://github.com/Harvester57/Frama-C-verification/issues/154) | `bug_qed_acst_aset_eq` | Soundness | `qed/term.ml:1869-1870,1934-1935` | Part D | `refute_buggy_qed_acst_aset_eq` |
| [#155](https://github.com/Harvester57/Frama-C-verification/issues/155) | `bug_qed_consequence_or_imply` | Soundness | `qed/term.ml:1750-1770` | Part D | `refute_buggy_qed_consequence_or_imply` |
| [#156](https://github.com/Harvester57/Frama-C-verification/issues/156) | `bug_qed_acst_subst_alpha` | Soundness | `qed/term.ml:2170,2256` | Part D | `refute_buggy_qed_acst_subst_alpha` |
| [#157](https://github.com/Harvester57/Frama-C-verification/issues/157) | `bug_cmath_pow_nonpos` | Soundness | `wp/Cmath.ml:252-257` | Part B | `refute_buggy_cmath_pow_nonpos` |
| [#158](https://github.com/Harvester57/Frama-C-verification/issues/158) | `bug_cint_lsl_cmp_nonzero` | Soundness | `wp/Cint.ml:715-720` | Part B + Part D | `refute_buggy_cint_lsl_cmp_nonzero` |
| [#159](https://github.com/Harvester57/Frama-C-verification/issues/159) | `bug_cint_bittest_neg_k` | Soundness | `wp/Cint.ml:449-496,816` | Part D | `refute_buggy_cint_bittest_neg_k` |
| [#160](https://github.com/Harvester57/Frama-C-verification/issues/160) | `bug_cint_lsl_cst_unconstrained_shift` | Soundness | `wp/Cint.ml:690-699` | Part B + Part D | `refute_buggy_cint_lsl_cst_unconstrained_shift` |
| [#161](https://github.com/Harvester57/Frama-C-verification/issues/161) | `bug_cint_shift_overflow_crash` | Fatal crash (`Z.Overflow`) | `wp/Cint.ml:538` | Part B + Part D | `refute_buggy_cint_shift_overflow_crash` |
| [#162](https://github.com/Harvester57/Frama-C-verification/issues/162) | `bug_cfloat_neg_zero_fold` | Soundness | `wp/Cfloat.ml:134,330,400-408`, `qed/term.ml:824` | Part B (`div`+`mul`) + Part D | `refute_buggy_cfloat_neg_zero_fold` |
| [#163](https://github.com/Harvester57/Frama-C-verification/issues/163) | `bug_cfloat_round_of_real_uncond` | Soundness | `wp/Cfloat.ml:388-396` | Part D | `refute_buggy_cfloat_round_of_real_uncond` |
| [#164](https://github.com/Harvester57/Frama-C-verification/issues/164) | `bug_cfloat_mlw_conv_overflow_inconsistent` | Soundness | `cfloat.mlw:58-67,90-93` | Part B (`overflow`+`neg0`+`nan`) | `refute_buggy_cfloat_mlw_conv_overflow_inconsistent` |
| [#165](https://github.com/Harvester57/Frama-C-verification/issues/165) | `bug_cfloat_mlw_sign_nan_false` | Soundness | `cfloat.mlw:28,170-183` | Part B | `refute_buggy_cfloat_mlw_sign_nan_false` |
| [#166](https://github.com/Harvester57/Frama-C-verification/issues/166) | `bug_cfloat_mlw_round_rtz_overflow` | Soundness | `cfloat.mlw:76-80` | Part B | `refute_buggy_cfloat_mlw_round_rtz_overflow` |
| [#167](https://github.com/Harvester57/Frama-C-verification/issues/167) | `bug_cfloat_bool_if_why3_error` | Crash / Why3 `TypeMismatch` | `wp/CodeSemantics.ml:153-158,195,382` | Part B | `refute_buggy_cfloat_bool_struct_neg_zero` |
| [#168](https://github.com/Harvester57/Frama-C-verification/issues/168) | `bug_memloader_2d_index_reversal` | Soundness | `qed/term.ml:2066-2071`, `wp/MemLoader.ml:285-311` | Part B | `refute_buggy_memloader_2d_index_reversal` |
| [#169](https://github.com/Harvester57/Frama-C-verification/issues/169) | `bug_memloader_oob_vs_framed` | Soundness | `wp/MemLoader.ml:93-117,303-317` | Part B | `refute_buggy_memloader_oob_vs_framed` |
| [#170](https://github.com/Harvester57/Frama-C-verification/issues/170) | `bug_memtyped_chunk_rank_u128_f32` | Soundness + Why3 `TypeMismatch` | `wp/MemTyped.ml:120-150,193-205` | Part B | `refute_buggy_memtyped_chunk_rank_u128_f32` |
| [#171](https://github.com/Harvester57/Frama-C-verification/issues/171) | `bug_memaddr_range_drop_offset` | Soundness | `wp/MemAddr.ml:375-417` | Part B | `refute_buggy_memaddr_range_drop_offset` |
| [#172](https://github.com/Harvester57/Frama-C-verification/issues/172) | `bug_memvar_2d_range_check` | Soundness | `wp/MemVar.ml:694-712` | Part B | `refute_buggy_memvar_2d_range_check` |
| [#173](https://github.com/Harvester57/Frama-C-verification/issues/173) | `bug_memvar_loc_compare_lt` | Soundness | `wp/MemVar.ml:626-639` | Part B | `refute_buggy_memvar_loc_compare_lt` |
| [#174](https://github.com/Harvester57/Frama-C-verification/issues/174) | `bug_memvar_cref_always_initialized` | Soundness | `wp/MemVar.ml:541,899`, `wp/Cvalues.ml:175` | Part B | `refute_buggy_memvar_cref_always_initialized` |
| [#175](https://github.com/Harvester57/Frama-C-verification/issues/175) | `bug_memtyped_obj_drops_len` | Soundness | `wp/MemTyped.ml:1061-1084` | Part B | `refute_buggy_memtyped_obj_drops_len` |
| [#176](https://github.com/Harvester57/Frama-C-verification/issues/176) | `bug_memvar_const_local_valid` | Soundness | `wp/MemVar.ml:745-755` | Part B | `refute_buggy_memvar_const_local_valid` |
| [#177](https://github.com/Harvester57/Frama-C-verification/issues/177) | `bug_memtyped_layout_fits_padding_ptr` | Soundness | `wp/MemTyped.ml:662,755-903` | Part B (`tail_pad`+`ptr_ptr`) | `refute_buggy_memtyped_layout_fits_padding_ptr` |
| [#178](https://github.com/Harvester57/Frama-C-verification/issues/178) | `bug_memtyped_cast_type_pun` | Soundness | `wp/MemTyped.ml:933-937` | Part B | `refute_buggy_memtyped_cast_type_pun` |
| [#179](https://github.com/Harvester57/Frama-C-verification/issues/179) | `bug_memaddr_int_of_addr_trunc` | Soundness | `wp/MemAddr.ml:293-300`, `wp/CodeSemantics.ml:260-263` | Part D | `refute_buggy_memaddr_int_of_addr_trunc` |

### Additional Model-Level Refutations (Not Counted as Live Defects)

In addition to the `26` live-reproduced defects above, [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) proves `8` model-level refutation pairs (`34` pairs = `68` theorems total) whose upstream code paths were audited in source but did not trigger at the Frama-C `34.0~beta` CLI (either returning `Unknown`/`Timeout`, requiring interactive tactic invocation, or masked by CLI preprocessing): `cint_bool_downcast`, `tac_bitrange_land_leq`, `cfloat_double_rounding`, `membytes_float_codec_false`, `memvar_included_none_empty`, `memvar_loc_compare_nullable`, `refusage_byaddr_escape`, and `cstring_signed_char_false`. These `8` pairs are documented for completeness and are **not** counted among the `26` live-reproduced GitHub issues.

---

## Reproducing Offline

```sh
# 1. Rocq 6-gate offline verification (inside wp-qed-rocq:local, --network=none, with fval-verified/rocq shims):
bash wp-qed-verified/rocq/verify.sh

# 2. 5-part differential suite (inside framac-analysis:latest, --network=none):
bash wp-qed-verified/diff/run_diff.sh

# 3. Host QA suite:
pytest wp-qed-verified/tests/test_wp_qed_verified.py
```
