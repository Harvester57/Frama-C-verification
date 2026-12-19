# Trusted Computing Base Audit: `pipeline_compat_v18_patch` (Layer 23)

This audit documents the OCaml adapter and patch boundary for Layer 23 (`pipeline_compat_v18_patch`), which integrates 19 Bucket 2+3 soundness fixes and 36 Bucket 4 ergonomics/runtime fixes across 4 pairwise-disjoint sub-patches on top of the 22-layer stack ([`../tcb_class_b_v17_patch/README.md`](../tcb_class_b_v17_patch/README.md)).

## 1. Extracted Core Provenance & Composition Guarantees

- **Zero vendored extracted code and zero `dune` edits**: Layer 23 adds no `src/verified_*_cores/` directory and no vendored `.ml`/`.mli` files. All wired operations link read-only into existing extracted cores:
  - [`../../acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq.ml`](../../acsl-typing-verified/rocq/extracted/acsl_typing_core_rocq.ml) (`Acsl_typing_core_rocq`)
  - [`../../parser-verified/rocq/extracted/parser_core_rocq.ml`](../../parser-verified/rocq/extracted/parser_core_rocq.ml) (`Parser_core_rocq`)
  - [`../../wp-gap-verified/rocq/extracted/wp_gap_core_rocq.ml`](../../wp-gap-verified/rocq/extracted/wp_gap_core_rocq.ml) (`Wp_gap_core_rocq`)
  - [`../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.ml`](../../wp-backend-verified/rocq/extracted/wp_backend_core_rocq.ml) (`Wp_backend_core_rocq`)
  - [`../../eacsl-verified/rocq/extracted/eacsl_core_rocq.ml`](../../eacsl-verified/rocq/extracted/eacsl_core_rocq.ml) (`Eacsl_core_rocq`)
- **Pairwise-disjoint 4-patch partition**:
  1. [`./cil_acsl_v18.patch`](./cil_acsl_v18.patch) (`6` files under `src/kernel/`)
  2. [`./wp_soundness_v18.patch`](./wp_soundness_v18.patch) (`12` files: `plugins/eva/src/values/cvalue_backward.ml` and `11` files under `plugins/wp/src/`)
  3. [`./eacsl_runtime_v18.patch`](./eacsl_runtime_v18.patch) (`26` files under `plugins/e-acsl/` and `src/kernel/services/ast_transformations/demote_string_literal.ml{,i}`)
  4. [`./libc_soundness_v18.patch`](./libc_soundness_v18.patch) (`17` C headers under `share/libc/`)
- **Specification-level libc models**: The 7 Bucket 3 `share/libc` soundness fixes (`#44`, `#72`, `#93`, `#96`, `#97`, `#101`, `#102`) are formalized in [`../../kernel-stdlib-aux-verified/rocq/KsaLibcSoundnessV18.v`](../../kernel-stdlib-aux-verified/rocq/KsaLibcSoundnessV18.v) (`Kernel_stdlib_aux_core_rocq`) and realized directly as ACSL annotations in `share/libc/*.h` without OCaml runtime hooks.

## 2. Live-Data Rocq Hook Traceability Matrix

<!-- BEGIN GENERATED: hooks-1 (python tools/ledger/render_docs.py) -->
| Issue | Upstream File & Function | Extracted Rocq Symbol(s) (Live Inputs) | Live Behavior Fixed |
| :--- | :--- | :--- | :--- |
| `#56` | `src/kernel/services/ast_queries/cil.ml` (`Cil.isExactFloat`) | `Acsl_typing_core_rocq.api_is_exact_float` (live `lreal` record with literal, rounded, lower, upper rationals and finiteness flag) | Checks single-precision rounding exactness and literal value equality before dropping `(float)` casts in logic. |
| `#57` | `src/kernel/services/ast_queries/cil.ml` (`Cil.fitsInInt`, `Cil.truncateInteger64`) | `Acsl_typing_core_rocq.api_fits_in_int_width`, `Acsl_typing_core_rocq.api_truncate_int_width` (live `is_bool`, `signed`, bit width, and `Z.t` integer value) | Restricts `IBool` range checks to `{0, 1}` and normalizes nonzero integers cast to `_Bool` to `1` instead of preserving non-boolean integers. |
| `#59` | `src/kernel/internals/parsing/logic_lexer.mll` (`Logic_lexer.chr_codes`), `src/kernel/internals/parsing/logic_lexer.mli` | `Parser_core_rocq.api_lex_acsl_hex_code`, `Parser_core_rocq.api_lex_acsl_oct_code`, `Parser_core_rocq.api_lex_acsl_simple_escape` (live escape digit bytes and range bounds) | Decodes multi-digit hex escapes, 1-to-3 digit octal escapes, and standard simple escapes cleanly without `Char.chr` crashes or bogus code points. |
| `#59` | `src/kernel/services/ast_queries/logic_typing.ml` (`Logic_typing.parseInt`) | `Acsl_typing_core_rocq.api_type_acsl_wchar`, `Acsl_typing_core_rocq.api_check_acsl_narrow_char_codes` (live `wchar_t` signedness, bit width, and decoded `int64` token list) | Truncates wide character literals modulo `wchar_t` width/signedness and rejects out-of-range narrow character escapes. |
| `#67` | `plugins/wp/src/Cfloat.ml` (`Cfloat.qmake`, `float_lit`, `const_float`) | `Wp_gap_core_rocq.api_q_to_float32`, `Wp_gap_core_rocq.api_q_to_float64` (live exact `Q.t` numerator and denominator) | Rounds rational constants directly to IEEE-754 binary32/binary64 nearest-even without intermediate `Q.to_float` double rounding. |
| `#68` | `plugins/wp/src/Cfloat.ml` (`Cfloat.fmake`, `Cfloat.parse_literal`, `acsl_lit`, `Cfloat.code_lit`) | `Wp_gap_core_rocq.api_f64_bits_is_finite`, `Wp_gap_core_rocq.api_q_is_finite`, `Wp_backend_core_rocq.api_parse_literal` (live IEEE-754 bit patterns, rational constants, and literal strings) | Rejects non-finite float constants from becoming infinite reals or crashing Why3 export and parses `f32`/`f64` suffixed literals accurately. |
| `#19` | `plugins/wp/src/cfgWP.ml` (`probe_vc`) | `Wp_gap_core_rocq.api_probe_vc_vars` (live indexed `pvars` and `vc.vars` sets) | Merges probe term variables with existing `vc.vars` instead of overwriting `vc.vars` and dropping passive frame equalities. |
| `#64` | `plugins/wp/src/MemBytes.ml` (`BASE.sizeof`), `plugins/wp/src/MemTyped.ml` (`BASE.sizeof`), `plugins/wp/src/MemVar.ml` (`block_length`), `plugins/wp/src/ctypes.ml` (`object_of`) | `Wp_gap_core_rocq.api_allow_var_alloc_sizeof`, `Wp_gap_core_rocq.api_memvar_fun_uses_mem`, `Wp_gap_core_rocq.api_void_fun_object_kind` (live `is_fun`, `is_void`, and machine `sizeof(void)` / `sizeof(fun)` settings) | Treats `TVoid` and `TFun` objects as `char`/pointer-sized rather than `int`-sized, omits fixed variable allocation sizes on functions, and delegates function `block_length` to memory. |
| `#65` | `plugins/wp/src/Cmath.ml` (`builtin_truncate`) | `Wp_gap_core_rocq.api_q_truncate` (live truncation op `TR_Floor`/`TR_Ceil`/`TR_Truncate` and exact `Q.t` numerator/denominator) | Evaluates `\floor`, `\ceil`, and `\truncate` on rational constants with exact Zarith arithmetic instead of `int_of_float (Q.to_float r)`. |
| `#66` | `plugins/wp/src/Cvalues.ml` (`shift`), `plugins/wp/src/Vset.ml` (`range_comb_action`, `range_comb`), `plugins/wp/src/Vset.mli` | `Wp_gap_core_rocq.api_range_comb_action` (live range non-emptiness classification for both operand intervals) | Guards range addition/subtraction and pointer range shifts on range non-emptiness instead of synthesizing nonempty bounds from empty intervals. |
| `#95` | `plugins/wp/src/LogicCompiler.ml` (`polarity_of_core`, `compile_lemma`, `compile_lbpred`, `compile_lbinduction`) | `Wp_gap_core_rocq.api_pred_def_polarity` (live `is_def_or_ind_case` flag) | Compiles predicate definitions and inductive cases under `NoPolarity` and propagates `ERR` warnings on unsupported constructs so unsupported predicates do not prove `\false`. |
| `#43` | `plugins/e-acsl/src/code_generator/gmp.ml` (`Gmp.Q.normalize_str`) | `Eacsl_core_rocq.api_parse_real_constant` (live ACSL real constant byte list) | Parses exponent (`1e-5`) and hex (`0x1.00000000000001p0`) real constants into exact GMP fractions and rejects non-double suffixed constants (`0.1L`) cleanly. |
| `#52` | `plugins/e-acsl/src/code_generator/gmp.ml` (`Gmp.Q.add_cast`) | `Eacsl_core_rocq.api_q_cast_decision` (live `is_float` flag and target precision bits) | Dispatches rational casts to `mpq_get_f` (`float`/`_Float32`) and `mpq_get_d` (`double`/`_Float64`) for single nearest-even rounding without double rounding or toward-zero truncation. |
<!-- END GENERATED: hooks-1 -->

## 3. Residual Unverified Adapter Assumptions

- **AST and numeric marshaling**: Converting `Cil_types`, `Qed.Term.term`, `Z.t`, `Q.t`, and `Int64` bit patterns into extracted Rocq values and translating returned algebraic constructors back to Frama-C OCaml terms/warnings remains in the unverified OCaml adapter code.
- **C runtime and libc headers**: E-ACSL's C runtime (`plugins/e-acsl/share/e-acsl/`) and `share/libc/*.h` ACSL contracts are verified against their Rocq models via differential testing and the 19 Bucket 2+3 reproducer/control pairs rather than direct OCaml extraction.
