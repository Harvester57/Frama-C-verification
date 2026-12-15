# Non-Eva Verified Drop-In Layer -- TCB Audit

This document audits the trusted computing base (TCB) of [`./verified-non-eva.patch`](./verified-non-eva.patch) and [`./verified_non_eva_cores.dune`](./verified_non_eva_cores.dune), separating what is proved in Rocq (`coq-compcert.3.18` / `rocq-core.9.2.0`) from the OCaml/Why3 glue shims and documenting candid upstream integration boundaries.

## 1. Verified Cores Linked into `frama-c.verified_non_eva_cores`

All 7 extracted modules are copied verbatim (read-only) from their sibling `*-verified/rocq/extracted/` directories, sharing the identical 121-line `zarith_shim.ml` (SHA-256 `63301c0e...`, zero `Obj.magic`, zero `assert false`, zero mutable references, zero C stubs):

1. `rte_core_rocq.{ml,mli}` ([`../../rte-verified/`](../../rte-verified/))
2. `acsl_typing_core_rocq.{ml,mli}` ([`../../acsl-typing-verified/`](../../acsl-typing-verified/))
3. `cil_core_rocq.{ml,mli}` ([`../../cil-verified/`](../../cil-verified/))
4. `cil_transform_core_rocq.{ml,mli}` ([`../../cil-transform-verified/`](../../cil-transform-verified/))
5. `wp_qed_core_rocq.{ml,mli}` ([`../../wp-qed-verified/`](../../wp-qed-verified/))
6. `wp_vc_core_rocq.{ml,mli}` ([`../../wp-vc-verified/`](../../wp-vc-verified/))
7. `wp_region_why3_core_rocq.{ml,mli}` ([`../../wp-region-why3-verified/`](../../wp-region-why3-verified/))

## 2. Call-Site Wiring Audit (23 Patched Upstream Files)

### Direct Rocq-Extracted Delegates
- `plugins/rte/src/rte.ml` (`#196`, `#197`): constant left-shift overflow check delegated to `Rte_core_rocq.api_shl_exceeds`.
- `src/kernel/services/ast_queries/logic_const.ml` (`#237`): `pxor` constant-folding cases, a fix informed by a verified model (`Acsl_typing_core_rocq.api_pxor`, whose dummy-glue calls were removed).
- `src/kernel/services/ast_queries/logic_utils.ml` (`#238`, `#240`): `constFoldTermToInt` (`Div`/`Mod`) delegated to `Acsl_typing_core_rocq.api_fold`; `IBool` cast stripping guarded by `Acsl_typing_core_rocq.fits_in_int`.
- `src/kernel/services/ast_queries/logic_typing.ml` (`#298`): `partial_unif` occurs check delegated to `Acsl_typing_core_rocq.occurs`.
- `src/kernel/services/ast_queries/cil.ml` (`#201`, `#211`): 64-bit integer-to-binary32 cast delegated to `Cil_core_rocq.api_long_to_single_bits`; `_Bool` constant cast normalization delegated to `Cil_core_rocq.api_conv_ik`.
- `src/lib/floating_point/typed_float.ml` (`#202`): single-precision hexadecimal floating-point literal parsing delegated to `Cil_core_rocq.api_hex_single_bits`.
- `src/kernel/internals/typing/cabs2cil.ml` (`#244`): `_Bool` return cast collapse decision delegated to `Cil_transform_core_rocq.api_collapse`.
- `src/kernel/internals/typing/cfg.ml` (`#245`): `-simplify-cfg` switch statement ordering delegated to `Cil_transform_core_rocq.verified_order`, dispatching `Default` strictly after all `Case` checks.
- `plugins/wp/src/Cfloat.ml` (`#162`): negative-zero folding guard checked via `Wp_qed_core_rocq.api_f32_is_neg_zero` and `Q.zero` rejection.
- `plugins/wp/src/cfgWP.ml` (`#221`): 64-bit unsigned switch case range check delegated to `Wp_vc_core_rocq.to_int64`.
- `plugins/wp/src/TacLemma.ml` + `TacLemma.mli` + `ProverScript.ml` (`#235`): circular self-lemma application check, a fix informed by a verified model (`Wp_vc_core_rocq.api_tac_lemma`, whose dummy-glue call was removed).

### Verified-Specification Structural Fixes (Unboxed Upstream AST / Why3 Theory)
Where the upstream defect is a structural AST/type/Why3-theory bug whose OCaml/Why3 representation does not pass through a standalone scalar value, the patch implements the exact specification proved in the corresponding Rocq core:
- `src/kernel/services/ast_data/alarms.ml` (`#194`): `Float_to_int` translates `e` via `Logic_utils.expr_to_term` (preserving IEEE-754 rounding per `Rte_core`).
- `plugins/rte/src/visit.ml` & `rte.ml` (`#192`, `#193`, `#195`): unrolls `ty` (`Ast_types.C.unroll`), handles `TEnum`, and preserves `mem_access` fallback on zero-length arrays (`default || Cil.isZero size`).
- `src/kernel/services/ast_queries/logic_utils.ml` (`#236`, `#239`): checks literal exactness via `Typed_float.parse` (`p.lower == p.upper`) before stripping C float casts to `Lreal`; compares `b_allocation` in `is_same_behavior`.
- `src/kernel/services/ast_queries/cil.ml` (`#199`, `#200`, `#210`): guards signed constant overflow (`Neg`, `PlusA`, `MinusA`, `Mult`, `Div`, `Mod`, `Shiftlt`), restricts UB-absorbing `0 * e`, `0 & e`, `0 << e`, `e && 0`, and `e || nonzero` folds to pure constant/variable operands (leaving non-trivial `e` unfolded), and normalizes `LAnd`/`LOr` results to `0`/`1` without wrapping already-boolean comparison/logical expressions in redundant `!= 0`.
- `src/kernel/internals/typing/cabs2cil.ml` (`#243`): restricts direct `ASet` forwarding in conditional expressions to cases where `lvt` matches `tresult`.
- `plugins/wp/src/TacCompute.ml`, `TacSplit.ml`, `WpTac.ml` (`#231`, `#232`, `#233`): aligns `Split(c,a,b)` order, fixes XOR split biconditional subgoals, and fixes `s_cnf_xor` polarity per `WpVc_core`.
- `plugins/wp/share/why3/frama_c_wp/cfloat.mlw` (`#162`, `#164`, `#165`): adds `NaN_Sign` constructor to `type sign` and guards `f32_to_f64`/`f64_to_f32` axioms against non-finite and zero (`-0.0` vs `+0.0`) values so SMT solvers cannot derive `false`.
- `plugins/wp/share/why3/frama_c_wp/membytesgen.ml` (`#282`): fixes `memcpy` slice end index `to_seq ... psrc.offset (psrc.offset + size)` (and matching lemma proof lines) so Dune regenerates sound `membytes_le.mlw` and `membytes_be.mlw`.

## 3. Candid Boundaries & Remaining TCB

- **Not in scope of this patch:** Defects in `substitute_const_globals.ml` (`#203`, `#204`), C99 initializer designator elaboration (`#205`--`#209`), inductive positivity (`#241`), and WP memory-model / `Cmath` / `MemLoader` / `MemTyped` / `MemAddr` / `MemVar` modules (`#163`, `#166`--`#172`, `#283`--`#297`) are formally verified in their sibling `*-verified/` repositories but not wired into this minimal 23-file patch to keep upstream `ptests` churn bounded and patch boundaries auditable.
- **Dune `re_export`:** `src/lib/dune` re-exports `frama-c.verified_non_eva_cores` into `frama-c.fclib` strictly to preserve zero file overlap with `kernel_patch/verified-kernel.patch` (which owns `src/kernel/dune`).
- **Remaining TCB:** OCaml 5.5.2 compiler/runtime, Zarith `1.14`, `zarith_shim.ml` (121 LoC), Dune build system, Why3/Alt-Ergo/Z3 external solvers, unpatched Frama-C kernel/RTE/WP code outside the 23 patched files, and the small OCaml marshaling wrappers at each patched call site.
