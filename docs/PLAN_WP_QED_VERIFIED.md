# Verification Plan: `WpQed_core` (`wp-qed-verified/`)

## 1. Objective

Formally verify the **Frama-C `34.0~beta` WP / Qed simplifier** (`qed/term.ml`, `wp/Cint.ml`, `wp/Cmath.ml`, `wp/Cfloat.ml`, `wp/cfloat.mlw`, `wp/MemAddr.ml`, `wp/MemMemory.ml`, `wp/MemTyped.ml`, `wp/MemVar.ml`, `wp/MemLoader.ml`, `wp/RefUsage.ml`, `wp/CodeSemantics.ml`, `wp/Cstring.ml`, `wp/MemBytes.ml`) across four core subsystems against upstream **CompCert `3.18` `Clight`** (`Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, `ClightBigstep`) on unified Track B (`Rocq 9.2.0`, `Flocq 4.2.2`, `CompCert 3.18`, `OCaml 5.5.2`, `Zarith 1.14`):

1. **Qed Core & WP Integer Arithmetic (`QedCore.v`, `WpArith.v`)**:
   - Qed term algebra, boolean/logical normalization, fixed contextual `consequence`, affine normalization and GCD congruence (`relation`), truncated `cdiv`/`cmod`, array `Aget`/`Aset`/`Acst` equality and substitution (`lc_alpha`/`rebuild`), record `Rget`/`Rdef`.
   - WP `Cint` range/conversion rules (`to_<cint>`, `is_<cint>`, `simplify_range_comp`, `simplify_leq`, `CBool` downcast guard), `Cmath` (`abs`, guarded `pow` requiring `a > 0`).
2. **WP / Qed Bitwise & Shift Simplifier (`WpBitwise.v`)**:
   - Two's-complement arbitrary-precision `Z` bitwise algebra (`lnot`, `land`, `lor`, `lxor`, `lsl`, `lsr`, `bit_test`) with explicit uninterpreted-on-negative parameters (`lsl_undef`, `lsr_undef`, `bittest_undef`).
   - Verified `Cint` bitwise rewrites: `to_uintN`/`is_uintN` + `land`/`lor`/`lnot`, guarded `smp_bitk_positive` (`k >= 0`), guarded `smp_shift` (`n >= 0`, overflow-safe), fixed `smp_cmp_with_lsl` (strict `a > 0`), fixed `smp_eq_with_lsl_cst` (`is_nonneg e`), `smp_eq_with_lsr`/`smp_leq_with_lsr`, `smp_eq_with_land`/`lor`/`lxor`/`lnot`, fixed `TacBitrange.land_leq`, and `Masks` 3-valued bitmask domain.
3. **WP / Qed Floating-Point Simplifier (`WpFloat.v`)**:
   - IEEE-754 `binary32` and `binary64` semantics via Flocq `4.2.2` preserving `-0.0` vs `+0.0`, `NaN`, `+/-inf`, subnormals, and all rounding modes (`RNE`, `RNA`, `RTP`, `RTN`, `RTZ`).
   - Sign-preserving constant folding (`fneg`, `fadd`, `fsub`, `fmul`, `fdiv`), guarded `round` (`to_f*(of_f* b)` only under `is_finite` and IEEE equality), exact IEEE-754 RNE overflow threshold (`max_real + 1/2 ulp`), sound `RTZ`/`RTN`/`RTP` rounding clamping, `option sign` (`None` on `NaN`), sound `f_to_bool` (`fneq x (+0.0)`), single-rounding `q_to_float32`, and `is_uint32`-guarded `MemBytes` float codec.
4. **WP Memory Models -- `Typed`, `Typed+ref`, `Typed+cast` (`WpMemory.v`)**:
   - `MemAddr`: `addr = {base; offset}`, `shift`, `eq_shift`, `valid_rd`/`valid_rw`/`valid_obj` (preserving range length `n`), `invalid`, `separated`, `included` (handling empty and semi-infinite ranges with base offset), pointer-width-truncated `int_of_addr`/`addr_of_int`.
   - `Typed` (`MemTyped`, `MemMemory`, `MemLoader`, `Cstring`): collision-free `Chunk.rank` including `UInt128`/`SInt128`, `eqmem`, `memcpy` read-over-write, `havoc`, signed-char string literals, order-preserving 2D `MemLoader` array access (`[k1; k2]`), in-bounds-guarded `Array_get` consistent with `Array_framed`, and byte-offset/padding-aware `Layout.fits` rejecting tail-padding mismatch and `T1 **`/`T2 **` punning.
   - `Typed+ref` (`MemVar`, `RefUsage`): `ByAddr`-preserving `RefUsage` fixpoint, `SINIT` tracking for `CREF` pointees, fixed 2D `range_check`, fixed `loc_compare` on `<`/`<=` and `nullable_args`, and `const`-aware `valid_base`.
   - `Typed+cast`: explicit soundness characterization distinguishing byte-compatible casts from unsound type-punning rewrites under `MemTyped.Unsafe`.

## 2. Module Decomposition

All Rocq modules under [`../wp-qed-verified/rocq/`](../wp-qed-verified/rocq/) target <= 1,000 lines each:

1. `QedCore.v` -- Qed core term algebra, semantics, boolean/affine/div/mod/array/record simplifier rules, soundness proofs (100% closed).
2. `WpArith.v` -- WP `Cint` + `Cmath` integer arithmetic simplifier rules and soundness proofs (100% closed).
3. `WpBitwise.v` -- WP `Cint` bitwise/shift/bit-test/mask simplifier rules and soundness proofs (100% closed).
4. `WpFloat.v` -- WP `Cfloat` + `cfloat.mlw` IEEE-754 `binary32`/`binary64` simplifier rules and Flocq soundness proofs.
5. `WpMemory.v` -- WP `Typed`, `Typed+ref`, and `Typed+cast` memory-model rewrite rules and soundness proofs (100% closed).
6. `WpQedApi.v` -- Flat OCaml-extractable API exporting verified simplifier operations and `_upstream` differential bug models.
7. `WpQedCompCertBridge.v` -- Direct bridge to upstream CompCert `3.18` `Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, and `ClightBigstep`.
8. `NegativeWitnesses.v` -- Paired `refute_buggy_*` and `fixed_*_satisfies_spec` theorems for every confirmed live Frama-C `34.0~beta` WP/Qed defect.
9. `Extract.v` -- OCaml extraction to `extracted/wp_qed_core_rocq.{ml,mli}` using byte-identical `fval-verified` shims (`zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c`).

## 3. Target Live Frama-C `34.0~beta` Defects to Refute & Reproduce

1. **Qed Core (`qed/term.ml`)**:
   - `bug_qed_acst_aset_eq`: `eq_symb`/`neq_symb` rewrites `Aset(m, k, v) = Acst(_, v0)` to `v = v0 /\ m = Acst(_, v0)` (soundness).
   - `bug_qed_consequence_or_imply`: `consequence` calls `consequence_and` on `Or` and returns `e_false` on contradictory `Imply` premise (soundness).
   - `bug_qed_acst_subst_alpha`: `lc_alpha`/`rebuild` omit recursing into `Acst(t, v)`, leaving bound variables dangling (soundness).
2. **WP Arithmetic (`wp/Cmath.ml`, `wp/Cint.ml`)**:
   - `bug_cmath_pow_nonpos`: `builtin_pow` rewrites `pow(a, 0) -> 1` and `pow(a, 1) -> a` without `a > 0` (soundness).
   - `bug_cint_bool_downcast`: `Cint.downcast CBool` skips `to_bool` under `-warn-unsigned-downcast` (checked live; model if confirmed).
3. **WP Bitwise (`wp/Cint.ml`, `wp/TacBitrange.ml`)**:
   - `bug_cint_lsl_cmp_nonzero`: `smp_cmp_with_lsl` checks `not zero && pos` instead of `gt_zero`, proving `((a << 0) <= (a << 1))` for negative `a` (soundness).
   - `bug_cint_bittest_neg_k`: `smp_bitk_positive` omits `k >= 0`, deriving a congruence contradiction on `k = -1` (soundness).
   - `bug_cint_lsl_cst_unconstrained_shift`: `smp_eq_with_lsl_cst` checks `is_negative ~strict:true e` instead of `not (is_positive ~strict:false e)`, proving `(1 << k) != 0` for unconstrained `k` (soundness).
   - `bug_cint_shift_overflow_crash`: `smp_shift`/`smp_bitk_positive`/`Masks` raise uncaught `Z.Overflow` on large shift counts (fatal crash).
   - `bug_tac_bitrange_land_leq`: `TacBitrange.land_leq` uses `p_any` instead of `p_all` for negative upper bounds (soundness).
4. **WP Float (`wp/Cfloat.ml`, `wp_share/why3/frama_c_wp/cfloat.mlw`, `wp/CodeSemantics.ml`, `wp/MemBytes.ml`)**:
   - `bug_cfloat_neg_zero_fold`: `-0.0` collapsed to `+0.0` in literals and constant folding (`1.0f / (-0.0f)` proved `+inf`, soundness).
   - `bug_cfloat_round_of_real_uncond`: `Cfloat.round` unconditionally rewrites `to_f*(of_f* b) -> b` (unsound on `NaN`, `-0.0`, `+/-inf`).
   - `bug_cfloat_mlw_conv_overflow_inconsistent`: `cfloat.mlw` `to_f32_plus_infinity` + `f32_to_f64`/`f64_to_f32` derive `False` on `NaN`, `-0.0`, and `(F32.max_real, F32.max_real + 2^103)` (soundness).
   - `bug_cfloat_mlw_sign_nan_false`: `cfloat.mlw` `sign_f32`/`sign_f64` 2-constructor axioms derive `False` on `NaN` (soundness).
   - `bug_cfloat_mlw_round_rtz_overflow`: `round_float`/`round_double` overflow to `+inf` under `RTZ`/`RTN`/`RTP` instead of `max_real` (soundness).
   - `bug_membytes_float_codec_false`: `MemBytes.ml` unconditional `encode_decode` + `encode_bounds` derive `False` (soundness).
5. **WP Memory Models (`MemLoader.ml`, `qed/term.ml`, `MemTyped.ml`, `MemAddr.ml`, `MemVar.ml`, `RefUsage.ml`, `Cstring.ml`)**:
   - `bug_memloader_2d_index_reversal`: `qed/term.ml:2066-2071` `getmatrix` reverses indices for `MemLoader` 2D array access (soundness).
   - `bug_memloader_oob_vs_framed`: unconditional `MemLoader` `set_builtin_get` contradicts `Array_*_framed` (soundness).
   - `bug_memtyped_chunk_rank_u128_f32`: `Chunk.rank` maps `M_int UInt128` = `rank M_f32` (`9`) and `SInt128` = `M_f64` (`10`) (soundness / Why3 type-mismatch failure).
   - `bug_memaddr_range_drop_offset`: `MemAddr.range` drops base offset on semi-infinite ranges and `range_set` confuses half-open/closed intervals (soundness).
   - `bug_memvar_included_none_empty`: `MemVar.included_delta` treats `None` bounds as unconditionally satisfied and ignores empty ranges (soundness).
   - `bug_memvar_2d_range_check`: `MemVar.range_check` passes outer dim `n` instead of `1` into inner dimension check, proving OOB `\valid` (soundness).
   - `bug_memvar_loc_compare_lt_nullable`: `MemVar.loc_compare` proves `&x < &y && &y < &x` and `p != q` for `NULL` `nullable_args` (soundness).
   - `bug_memvar_cref_always_initialized`: `Typed+ref` applies `always_initialized` to `CREF` pointees, proving `\false` from `!\initialized(p)` (soundness).
   - `bug_memtyped_obj_drops_len`: `MemTyped.s_valid OBJ` drops range length `n` (soundness).
   - `bug_memvar_const_local_valid`: `MemVar.valid_base` omits `const` check on non-global variables, contradicting `MemTyped` negative bases (soundness).
   - `bug_memtyped_layout_fits_padding_ptr`: `Layout.fits` ignores struct tail padding and conflates `T1 **`/`T2 **` in default `Typed` (soundness).
   - `bug_memtyped_cast_type_pun`: `Typed+cast` (`MemTyped.Unsafe`) silently aliases disjoint typed chunks, proving `x == 1` after `*(unsigned*)&x = 2` (soundness).
   - `bug_memaddr_int_of_addr_trunc`: `int_of_addr(addr_of_int(a)) -> a` omits pointer-width truncation (soundness).
   - `bug_cstring_signed_char_false`: `Cstring.export_literal` emits `0..255` contradicting `is_sint8_chunk` under `-wp-literals` (soundness).

## 4. Verification Gates & Orchestration Topology

- **Subagent 1 (`QedCore & WpArith Engineer`)**: Author & verify `QedCore.v` and `WpArith.v`.
- **Subagent 2 (`WpBitwise Engineer`)**: Author & verify `WpBitwise.v`.
- **Subagent 3 (`WpFloat Engineer`)**: Author & verify `WpFloat.v` (Flocq `4.2.2` IEEE-754).
- **Subagent 4 (`WpMemory Engineer`)**: Author & verify `WpMemory.v` (`Typed`, `Typed+ref`, `Typed+cast`).
- **Subagent 5 (`Bridge, Witnesses & Extraction Engineer`)**: Author & verify `WpQedApi.v`, `WpQedCompCertBridge.v`, `NegativeWitnesses.v`, `Extract.v`, and 6-gate `verify.sh` (`rocq_report.json`).
- **Subagent 6 (`Diff, C99 Oracle & Host QA Engineer`)**: Author & run 5-part differential suite (`diff/run_diff.sh`, C99 4-way oracle, live Frama-C WP reproducers + controls, seeded C programs, direct OCaml Qed/WP probe, extracted replay + mutant check), `tests/test_wp_qed_verified.py`, `README.md`, and `TCB_AUDIT.md`.

All gates follow [`../AGENTS.md`](../AGENTS.md): zero `Admitted`, zero custom axioms, 6/6 offline Docker verification gates, byte-identical shims, LF line endings, explicit `./`/`../` Markdown relative links, zero emojis, and GitHub issue creation for every confirmed live defect.

## 5. Shipped Results & Plan Deviations

- **Rocq Verification (`6/6` gates passed)**: Shipped `9` `.v` files (`7,124` LoC) with `448` proved statements (`353` Theorems + `95` Lemmas), `0` `Admitted`, `0` custom axioms, and `0` unexpected axioms (`274` closed, `77` Stdlib.Reals-only, `2` Stdlib.Reals + CompCert `Events` parameters confined to [`../wp-qed-verified/rocq/WpQedCompCertBridge.v`](../wp-qed-verified/rocq/WpQedCompCertBridge.v)). Exported `148` OCaml operations (`111` verified + `37` `_upstream`) with byte-identical extraction and shims. Metrics recorded in [`../wp-qed-verified/rocq/rocq_report.json`](../wp-qed-verified/rocq/rocq_report.json).
- **Differential Suite (`5/5` parts passed)**: Part A (`519`-line 4-way byte-identical C99 oracle + ASan/UBSan clean), Part B (`24/24` live Frama-C `34.0~beta` CLI reproducers + `24/24` sound controls), Part C (`44/44` seeded C99+ACSL programs, `0` crashes), Part D (`10/10` direct OCaml API defects + `1,290/1,290` random checks), and Part E (`148/148` exported ops, `13,425` checks, `8/8` mutants caught). Metrics recorded in [`../wp-qed-verified/diff/diff_report.json`](../wp-qed-verified/diff/diff_report.json).
- **Live Defects Tracked (`26` GitHub issues, `#154`..`#179`)**: All `26` live-reproduced defects are open on `Harvester57/Frama-C-verification` with `upstream-pending` (see [`../wp-qed-verified/README.md`](../wp-qed-verified/README.md)). Compared to Section 3:
  - Added live CLI Why3 `TypeMismatch` defect `#167` (`bug_cfloat_bool_if_why3_error`, `wp/CodeSemantics.ml:153-158,195,382`).
  - Split `bug_memvar_loc_compare_lt_nullable` into live-reproduced `#173` (`bug_memvar_loc_compare_lt`) and model-level `memvar_loc_compare_nullable`.
  - Eight additional model-level refutation pairs proved in [`../wp-qed-verified/rocq/NegativeWitnesses.v`](../wp-qed-verified/rocq/NegativeWitnesses.v) (`cint_bool_downcast`, `tac_bitrange_land_leq`, `cfloat_double_rounding`, `membytes_float_codec_false`, `memvar_included_none_empty`, `memvar_loc_compare_nullable`, `refusage_byaddr_escape`, `cstring_signed_char_false`) did not trigger at the Frama-C `34.0~beta` CLI and are therefore excluded from the `26` live GitHub issues (documented in [`../wp-qed-verified/TCB_AUDIT.md`](../wp-qed-verified/TCB_AUDIT.md)).
- **Module Size Deviation**: [`../wp-qed-verified/rocq/WpMemory.v`](../wp-qed-verified/rocq/WpMemory.v) shipped at `1,032` LoC (slightly above the `1,000`-line soft target in Section 2, well below the `1,500`-line hard limit enforced in host QA); all other `.v` files are under `1,000` LoC.
