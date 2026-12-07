# Plan: Formal Verification of Eva Apron Glue, Locations_product, and Context_product (`ApronGlue_core`)

## 1. Scope and Upstream Targets

This stage formally verifies Frama-C Eva's Apron numerical domain translation/glue layer alongside Eva's location-product and context-product functors (upstream Frama-C 34.0~beta / master `438c6df4`):

- `plugins/eva/src/domains/apron/apron_domain.ml` (749 LoC) and `fc_internal_apron/fc_internal_apron.ml` (12 LoC)
- `plugins/eva/src/locations/locations_product.ml` (119 LoC)
- `plugins/eva/src/contexts/context_product.ml` (14 LoC) and `abstract_context.ml` (46 LoC)

Mirroring [MultidimGlue_core](../multidim-glue-verified/README.md), the Apron C library (`boxMPQ`, `octMPQ`, `polkaMPQ`) remains cleanly at the TCB boundary behind an explicit abstract numerical manager interface (`ApronManager`), paired with a verified executable reference box manager (`BoxManager`) for OCaml extraction and differential replay.

## 2. Confirmed Upstream Frama-C Defects

Static audit and formalization uncovered five confirmed defect groups in `apron_domain.ml`, tracked on GitHub (`upstream-pending`):

1. **DEF-APRON-01 ([#118](https://github.com/Harvester57/Frama-C-verification/issues/118), Soundness, Critical)**: `translate_expr` on `CastE (typ, e)` (`apron_domain.ml:251-252`) omits `coerce eval e.typ` on the operand before coercing to `typ`, losing unsigned wraparound (`(unsigned long long)(a + 1u)`) and unsigned unary negation (`(long long)(-u)`) across widening casts.
2. **DEF-APRON-02 ([#119](https://github.com/Harvester57/Frama-C-verification/issues/119), Soundness, Critical)**: `start_call` (`apron_domain.ml:636-637`) omits `coerce` on call arguments, assigning out-of-range mathematical values to formal parameters (`f(a + 1u)`, `f(-u)`), which `expr_fits_in_range` then trusts as in-range and `truncate_interval` collapses to `Bottom`.
3. **DEF-APRON-03 ([#120](https://github.com/Harvester57/Frama-C-verification/issues/120), Soundness, High)**: `truncate_interval` (`apron_domain.ml:289-307`) inverts the `Kernel.SignedOverflow` / `Kernel.UnsignedOverflow` guards, clamping intervals when wraparound is enabled (dropping wrapped values and producing spurious `Interval.bottom`) instead of when overflow is UB.
4. **DEF-APRON-04 ([#121](https://github.com/Harvester57/Frama-C-verification/issues/121), Crash, High)**: `reduce_apron_itv` (`apron_domain.ml:730-745`) injects `Some Ival.bottom` into `Main_values.Interval.t` when Cvalue and Apron intervals have empty intersection, raising uncaught `Abstract_interp.Error_Bottom` in `ival_to_interval` (`apron_domain.ml:324`).
5. **DEF-APRON-05 ([#122](https://github.com/Harvester57/Frama-C-verification/issues/122), Crash / Contract, Medium-High)**: Unchecked environment mismatches in `is_included`/`widen`/`narrow`/`compare` (`apron_domain.ml:375-411`), non-antisymmetric `compare` (`:375-380`), duplicate-variable crash in `enter_scope` (`:529-536`), and dead `Mpzf.sub min max` check / uncaught half-bounded `Out_of_Scope` in `reduce` (`:137-161`).

## 3. Rocq 9.2 Modular Verification Architecture

All theories live under [apron-glue-verified/rocq/](../apron-glue-verified/rocq/) and compose read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified` using the unified Track B stack (`rocq-core.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`):

- `ApronTypes.v`: Integer ranges, overflow policies, C99 arithmetic/wrapping/bool semantics, Apron expression/constraint ASTs and denotational semantics, C expression AST and evaluation.
- `ApronTranslate.v`: Verified `reduce_fixed`, `coerce_fixed`, `translate_expr_fixed`, `constraint_expr_fixed`, `truncate_interval_fixed`, `reduce_apron_itv_fixed`, and `ival`/`apron_itv` conversions with full soundness theorems.
- `ApronDomain.v`: Parameterized `ApronManager` interface, verified executable `BoxManager`, environment-reconciled lattice operations (`is_included`, `join`, `widen`, `narrow`), transfer functions (`assign`, `assume`, `update`, `start_call`, `finalize_call`, `enter_scope`, `leave_scope`, `kill_location`, `logic_assign`), and MemExec (`relate`, `filter`, `reuse`, `overwrite`).
- `LocationsContextProduct.v`: Functorial soundness of `Locations_product.Make` (including `is_volatile`, `size`, `enumerate_valid_bits`, `replace_base`, `assume_no_overlap`, `assume_valid_location`, `to_value`, forward/backward transfers) and `Context_product.Make` (`top`, `narrow`, dependency trees).
- `ApronGlueApi.v`: Flat extraction API surface.
- `ApronGlueCompCertBridge.v`: Direct upstream CompCert 3.18 `Clight` / `ClightBigstep` bridge (zero manual mirrors) proving soundness of wrapping, cast/negation lowering, `Div`/`Mod`, assignment, branch assumptions, scope entry/exit, and call-frame binding.
- `NegativeWitnesses.v`: Formal `refute_*` and `fixed_*_satisfies_spec` theorem pairs for all 8 confirmed defect sub-witnesses and 3 design traps.
- `Extract.v`: Complete `Print Assumptions` audit over 100% of theorems plus Zarith OCaml extraction to `extracted/apron_glue_core_rocq.{ml,mli}`.

## 4. Differential Validation and Acceptance Gates

- **6-gate offline Rocq verification** (`apron-glue-verified/rocq/verify.sh`): source hygiene, clean 6-theory dune build, 3-class `Print Assumptions` audit, byte-identical extraction hygiene, native OCaml smoke test, and witness metadata check writing `rocq/rocq_report.json`.
- **5-part offline differential suite** (`apron-glue-verified/diff/run_diff.sh` inside `framac-analysis:latest`, where optional Apron opam packages are not compiled into Frama-C):
  - Part A: 4-way C99 oracle (`gcc`/`clang`, `-O2`/`-O0`) + ASan/UBSan.
  - Part B: Live Frama-C Eva reproducers with controls, registering both a faithful OCaml replay of upstream `apron_domain.ml` and extracted `Apron_glue_core_rocq` as live Eva domains (`-load-module`) alongside direct calls into compiled upstream `Eva__Private.Locations_product` and `Eva__Private.Context_product`.
  - Part C: Seeded generated C99 snippets (4-way + ASan/UBSan) tested under live Eva.
  - Part D: Direct OCaml checks of upstream `Locations_product`/`Context_product` and randomized invariant/soundness checks of extracted `Apron_glue_core_rocq`.
  - Part E: Extracted `Apron_glue_core_rocq` replay on all defect reproducers and oracle programs.
- **Host tests and hygiene**: `apron-glue-verified/tests/test_apron_glue_verified.py` passing `pytest`, `ruff check`, and `mypy`.
