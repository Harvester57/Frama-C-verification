# Drop-In Layer 23 (`pipeline_compat_v18_patch`)

This layer integrates P0 pipeline-compatibility and soundness fixes across CIL/ACSL typing, WP, E-ACSL, and `share/libc` on top of the 22-layer verified Frama-C stack ([`../tcb_class_b_v17_patch/README.md`](../tcb_class_b_v17_patch/README.md)).

## Sub-patches (4 Pairwise-Disjoint Subsystems)

- [`./cil_acsl_v18.patch`](./cil_acsl_v18.patch) (6 files):
  - Delegates `Cil.isExactFloat`, `Cil.fitsInInt`, and `Cil.truncateInteger64` to [`Acsl_typing_core_rocq`](../../acsl-typing-verified/README.md) (`#56`, `#57`).
  - Delegates ACSL hex/octal/simple character escape decoding in `Logic_lexer.chr_codes` to [`Parser_core_rocq`](../../parser-verified/README.md) and wide/narrow char typing in `Logic_typing.parseInt` to [`Acsl_typing_core_rocq`](../../acsl-typing-verified/README.md) (`#59`).
  - Includes 3 Bucket 4 CIL/ACSL fixes (`#20`, `#25`, `#51`) in `cabs2cil.ml` and `cil_printer.ml`.
- [`./wp_soundness_v18.patch`](./wp_soundness_v18.patch) (12 files):
  - Routes `Cfloat.qmake` / `float_lit` / `const_float` rounding and `fmake` / `acsl_lit` / `code_lit` finiteness checks through [`Wp_gap_core_rocq`](../../wp-gap-verified/README.md), alongside `parse_literal` `f32`/`f64` suffix support in [`Wp_backend_core_rocq`](../../wp-backend-verified/README.md) (`#67`, `#68`).
  - Routes `cfgWP.probe_vc` variable frame merging (`#19`), `MemBytes` / `MemTyped` / `MemVar` / `ctypes` void/function sizing (`#64`), `Cmath.builtin_truncate` (`#65`), `Cvalues` / `Vset` range non-emptiness guards (`#66`), and `LogicCompiler` predicate polarity (`#95`) through [`Wp_gap_core_rocq`](../../wp-gap-verified/README.md).
  - Includes 3 Bucket 4 WP/Eva fixes in `cvalue_backward.ml`, `Cfloat.ml`, and `LogicCompiler.ml`.
- [`./eacsl_runtime_v18.patch`](./eacsl_runtime_v18.patch) (26 files):
  - Routes `Gmp.Q.normalize_str` real constant parsing (`#43`) and `Gmp.Q.add_cast` rational-to-float/double rounding dispatch (`#52`) through [`Eacsl_core_rocq`](../../eacsl-verified/README.md).
  - Includes 23 Bucket 4 E-ACSL ergonomics, analysis, script, and C runtime fixes across `plugins/e-acsl/` and `demote_string_literal.ml(i)`.
- [`./libc_soundness_v18.patch`](./libc_soundness_v18.patch) (17 headers):
  - Fixes 7 Bucket 3 `share/libc` ACSL contract soundness defects (`#44`, `#72`, `#93`, `#96`, `#97`, `#101`, `#102`) modeled in [`kernel-stdlib-aux-verified`](../../kernel-stdlib-aux-verified/README.md) (`KsaLibcSoundnessV18.v`).
  - Includes 7 Bucket 4 `share/libc` header specification fixes.

## Scope Summary

- **Bucket 2+3 soundness fixes**: 19 defects across CIL/ACSL (3), WP (7), E-ACSL (2), and `share/libc` (7), each paired with reproducers and passing controls under [`./reproducers/`](./reproducers/).
- **Bucket 4 fixes**: 36 ergonomics, runtime, and rebased fixes across the 4 sub-patches.
- **Audit and verification helper**: see [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the wired Rocq hook matrix and [`./pipeline_compat_v18_report.py`](./pipeline_compat_v18_report.py) for composition and reproducer-pair checks.
