# Verification Plan: `WpGap_core` (`wp-gap-verified/`)

## 1. Objective

Stage 49 (`WpGap_core`) closes the remaining formal verification gaps across
Frama-C 35.0~~dev (Bromine, commit `438c6df4c2`) WP (`plugins/wp/src/`,
`plugins/wp/share/why3/frama_c_wp/`), Region (`plugins/region/src/`), and
Qed (`src/lib/qed/`) in Rocq 9.2 against upstream `coq-compcert.3.18`
(Track B: `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`,
`coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`).

It complements without duplicating:
- Stage 32 (`WpQed_core`, [`PLAN_WP_QED_VERIFIED.md`](./PLAN_WP_QED_VERIFIED.md), issues #154-#179, #421): Qed simplifiers and `cfloat.mlw`.
- Stage 38 (`WpVc_core`, [`PLAN_WP_VC_VERIFIED.md`](./PLAN_WP_VC_VERIFIED.md), issues #219-#235): WP VC calculus and core tacticals (`TacCompute`, `TacCongruence`, `TacFilter`, `TacHavoc`, `TacLemma`, `TacNormalForm`, `TacOverflow`, `TacSplit`).
- Stage 39 (`WpRegionWhy3_core`, [`PLAN_WP_REGION_WHY3_VERIFIED.md`](./PLAN_WP_REGION_WHY3_VERIFIED.md), issues #282-#297, #420): 149 Why3 axioms, points-to/Region unification, Alias, and `MemVal`.
- Stage 42 (`WpBackend_core`, [`PLAN_WP_BACKEND_VERIFIED.md`](./PLAN_WP_BACKEND_VERIFIED.md), issues #299-#310): `ProofScript` step-selection depth, Why3 export, multi-behavior status, `asm goto`, `goto`-cycle premature termination, and `__attribute__((constructor))` initializers.

Four genuinely unmodeled gap areas are covered:
1. **Area 1 — Remaining Why3 `.mlw` Lemmas, `MemBytes.ml` `Admit` Axioms, and `#288` Typed Root Cause:**
   All remaining unproved `lemma` declarations in `cmath.mlw` (`sqrt_lin*`, `sqrt_0`, `sqrt_1`, `exp_sum_opposite`, `log2_increasing`, `log10_increasing`, `Pow_*`, `pow_from_int`, `Sin_asin`, `Cos_acos`) and `membytes_{le,be}.mlw` (`decode_uint*`/`decode_sint*` round-trips, `decode_init*`/`encode_init*`, `bread_*bits_bwrite_*bits_{eq,sep}`, `bread_{u,s}int*_bwrite_*_{eq,sep}`); `MemBytes.ml`-generated `Admit` lemma families (`encode_decode_*`/`encode_bounds_*` missing range guard, `pointers_int_range` vs `memaddr.addr_of_int_bijection` cardinality pigeonhole); and exact isolation of `#288` (`wp_from_nothing`) under default `Typed` (`MemVar` + `RefUsage` + `AssignsCompleteness` + `MemoryContext`).
2. **Area 2 — `Sigma` Chunk Lowering & WP Compiler / Logic Modules:**
   Formalizing `Sigma` chunk allocation, `Sigma.writes`, `Sigma.assigned`, `Sigma.merge`/`merge_list`, and heap-chunk substitution connecting `WpVc_core`-style VC predicates to first-order sequents; plus soundness and edge-case models for `CfgCompiler`, `LogicSemantics`, `Cvalues`, `Definitions`, `MemoryContext`, `RefUsage`, `LogicBuiltins`, `AssignsCompleteness`, `wpRTE`, `wpReached`, `Vlist`, `Vset`, `Matrix`, `Why3Import`, and `driver`.
3. **Area 3 — Remaining 11 WP Tacticals, `ProofScript` Replay, and Infinite-Carrier Quantifiers:**
   `TacArray`, `TacBitrange`, `TacBitwised`, `TacChoice`, `TacCompound`, `TacFilter`, `TacInstance`, `TacNormalForm`, `TacRange`, `TacSequence`, `TacUnfold`, plus `ProofScript` step-replay soundness and first-order quantifier soundness over infinite `Z` carriers.
4. **Area 4 — WP Memory & Control-Flow Frontiers:**
   `Caveat` memory hypotheses beyond `Typed+ref` (including `nullable_args` separation in `MemoryContext.ml`), dynamic `malloc`/`free` deallocation liveness (`\fresh`/`\allocable`/`\freeable`), full `Region` `Compound` range / gcd-sized cell / access-flag layout (`plugins/region/src/{access,domain,logic,lookup,services,spec,store}.ml`), unstructured `goto` / variant-based `goto`-cycle termination, and `__attribute__((constructor))` functions with control flow.

## 2. Module Decomposition

All Rocq modules live under [`../wp-gap-verified/rocq/`](../wp-gap-verified/rocq/) in theory `WpGapVerified` (modular, under 1,200 LoC per file, zero `Admitted`, zero custom axioms, LF line endings):

| File | Owner | Content |
|---|---|---|
| [`WgWhy3Math.v`](../wp-gap-verified/rocq/WgWhy3Math.v) | `wp-prover-1` | Models and proofs of remaining unproved `cmath.mlw` lemmas (`abs_def`, `sqrt_lin0/1`, `sqrt_0/1`, `exp_sum_opposite`, `log2/10_increasing`, `Pow_*`, `pow_from_int`, `Sin_asin`, `Cos_acos`) with explicit domain guards (`[-1, 1]`, `x > 0`, `x > 1`, `0 < x < 1`). |
| [`WgWhy3MemBytes.v`](../wp-gap-verified/rocq/WgWhy3MemBytes.v) | `wp-prover-1` | Remaining `membytes_{le,be}.mlw` lemma families (`decode_init*`, `decode_uint*`/`decode_sint*`, `bread_*bits`, `bread_{u,s}int*`), `MemBytes.ml` `Admit` lemma inconsistency proofs (`encode_decode`/`encode_bounds`, `pointers_int_range` vs `addr_of_int_bijection`), and `#288` Typed `\from \nothing` root-cause model (`RefUsage`/`MemVar`/`AssignsCompleteness`/`MemoryContext`). |
| [`WgSigmaLowering.v`](../wp-gap-verified/rocq/WgSigmaLowering.v) | `wp-prover-1` | `Sigma` chunk lowering connecting VC `pred` AST to FO `sequent` AST (chunk allocation, `Sigma.writes`, `Sigma.assigned`, `Sigma.merge`, frame separation, heap-chunk substitution, end-to-end validity preservation). |
| [`WgCompilerLogic.v`](../wp-gap-verified/rocq/WgCompilerLogic.v) | `wp-prover-1` | Soundness models and upstream-vs-fixed checkers for `Cvalues.subset`, `LogicSemantics.Ppointer_comparable`, `wpRTE` status mapping, `RefUsage.param` & fixpoint loop, `Vset.is_empty`/`sub_range`, `wpReached.is_predicate`/`unreachable`, `Vlist`, `Matrix`, `Definitions`, `AssignsCompleteness`, `CfgCompiler`. |
| [`WgWhy3Import.v`](../wp-gap-verified/rocq/WgWhy3Import.v) | `wp-prover-1` | Soundness models for `Why3Import.lt_of_ts` (recursive `Ddata` memoization order and `Range`/`Float` bounds) and `driver.ml` (`BOOLEAN -> B` vs `A` kind mapping against `LogicBuiltins`). |
| [`WgSequent.v`](../wp-gap-verified/rocq/WgSequent.v) | `wp-prover-2` | Infinite-carrier (`Z`) first-order sequent and quantifier semantics shared by Area 3 tacticals and `ProofScript` replay. |
| [`WgTacticalsA.v`](../wp-gap-verified/rocq/WgTacticalsA.v) | `wp-prover-2` | Soundness models for `TacBitrange` (upstream `F.p_any` vs fixed `F.p_all`, `leq_land`, `lor_leq`, `leq_lor`), `TacBitwised`, `TacArray`, `TacCompound`, `TacRange`, `TacSequence`. |
| [`WgTacticalsB.v`](../wp-gap-verified/rocq/WgTacticalsB.v) | `wp-prover-2` | Soundness models for `TacChoice` (`choice`/`absurd`/`contrapose`), `TacFilter`, `TacInstance`, `TacNormalForm`, `TacUnfold`, `ProofScript` step-replay soundness, and infinite-carrier (`Z`) quantifier instantiation/generalization soundness. |
| [`WgMemFrontier.v`](../wp-gap-verified/rocq/WgMemFrontier.v) | `wp-prover-2` | `Caveat` memory hypotheses and `MemoryContext.main_separation` (`nullable_args` bug vs fixed unconditional non-nullable separation), dynamic `malloc`/`free` heap liveness (`\fresh`/`\allocable`/`\freeable`), and full `Region` `Compound` range / gcd-sized cell / access-flag layout (`access`, `domain`, `logic`, `lookup`, `services`, `spec`, `store`). |
| [`WgCfgFrontier.v`](../wp-gap-verified/rocq/WgCfgFrontier.v) | `wp-prover-2` | Unstructured `goto` / variant-based `goto`-cycle termination (well-founded ranking over `Z` extending `WbCfg`) and `__attribute__((constructor))` functions with control flow (interprocedural call/branch write-effect soundness). |
| [`NegativeWitnesses.v`](../wp-gap-verified/rocq/NegativeWitnesses.v) | `wp-prover-2` | `refute_buggy_*` and `fixed_*_satisfies_spec` pairs for all 8 newly confirmed live defects (#422-#429), `#288` Typed root cause, and model-only design findings. |
| [`WpGapApi.v`](../wp-gap-verified/rocq/WpGapApi.v) | `wp-prover-2` | Zarith-friendly executable API exporting verified and `_upstream` checkers across Areas 1-4 for extraction to `wp_gap_core_rocq.ml(i)`. |
| [`WpGapCompCertBridge.v`](../wp-gap-verified/rocq/WpGapCompCertBridge.v) | `wp-prover-2` | Direct upstream `coq-compcert.3.18` bridges (`Integers`, `Coqlib`, `Memory`, `Values`, `Memdata`) linking byte codecs, `Sigma` heap chunks, `malloc`/`free` liveness, `Region` cell layouts, and `TacBitrange`/`TacBitwised` bitwise bounds to CompCert 3.18. |
| [`Extract.v`](../wp-gap-verified/rocq/Extract.v) | `wp-prover-2` | `Print Assumptions` audit and clean OCaml extraction (`extracted/wp_gap_core_rocq.ml`, `.mli`) with zero `Obj.magic`, zero `assert false`, zero `==`, zero mutable references. |

## 3. Confirmed Live Defects (Vanilla Frama-C 35.0~~dev)

All 8 newly discovered live defects were confirmed offline (`--network=none`)
on vanilla Frama-C 35.0~~dev (`framac-dropin-src:local`, commit `438c6df4c2`)
with paired controls and `gcc -std=c99 -O0 -fsanitize=address,undefined` /
`clang -std=c99 -O2` runtime ground truth where executable.

| Issue | Defect ID | Area | Class | Upstream Location | Reproducer / Control (`wp-gap-verified/diff/live/`) | Rocq Negative-Witness Theorems |
|---|---|---|---|---|---|---|
| #422 | `caveat_nullable_missing_sep` | Area 4 | Soundness | `plugins/wp/src/MemoryContext.ml:284-290` | `bug_caveat_nullable.c` / `ctl_caveat_nullable.c` | `refute_buggy_caveat_nullable_missing_sep`, `fixed_caveat_nullable_missing_sep_satisfies_spec` |
| #423 | `wp_subset_union_unsound` | Area 2 | Soundness | `plugins/wp/src/Cvalues.ml:969-982` | `bug_subset_union.c` / `ctl_subset_union.c` | `refute_buggy_wp_subset_union`, `fixed_wp_subset_union_satisfies_spec` |
| #424 | `wp_pointer_comparable_unsound` | Area 2 | Soundness | `plugins/wp/src/LogicSemantics.ml:885-893` | `bug_ptr_comparable.c` / `ctl_ptr_comparable.c` | `refute_buggy_wp_pointer_comparable`, `fixed_wp_pointer_comparable_satisfies_spec` |
| #425 | `tac_bitrange_land_any` | Area 3 | Soundness | `plugins/wp/src/TacBitrange.ml:55,61,65` | `tactics/tac_bitrange/bug_bitrange_zero.c`, `bug_bitrange_neg.c` (+ session `s/`) / no-script control | `refute_buggy_tac_bitrange_land_any`, `fixed_tac_bitrange_land_any_satisfies_spec` |
| #426 | `wprte_special_float_status` | Area 2 | Soundness | `plugins/wp/src/wpRTE.ml:95-97` | `bug_wprte_special_float.c` (pre-computed `-rte` without special-float vs direct `-wp-rte` control) | `refute_buggy_wprte_special_float_status`, `fixed_wprte_special_float_status_satisfies_spec` |
| #427 | `refusage_param_byaddr` | Area 2 | Crash/Abort | `plugins/wp/src/RefUsage.ml:696` | `bug_refusage_param_byaddr.c` / `ctl_refusage_param_byaddr.c` | `refute_buggy_refusage_param_byaddr`, `fixed_refusage_param_byaddr_satisfies_spec` |
| #428 | `why3import_recursive_ddata` | Area 2 | Crash/Abort | `plugins/wp/src/Why3Import.ml:155-169` | `bug_why3import_rec.c` + `my_thy.mlw` / `ctl_why3import.c` + `my_flat.mlw` | `refute_buggy_why3import_recursive_ddata`, `fixed_why3import_recursive_ddata_satisfies_spec` |
| #429 | `driver_boolean_kind` | Area 2 | Bug | `plugins/wp/src/driver.ml:61` | `bug_drv.c` + `bug_drv.driver` / `ctl_drv.c` + `ctl_drv.driver` | `refute_buggy_driver_boolean_kind`, `fixed_driver_boolean_kind_satisfies_spec` |

### Existing Issue `#288` (`wp_from_nothing`) — Typed Root-Cause Isolation

Tracked under existing issue `#288` (do not duplicate; comment posted on `#288`).
- **Root cause in default `Typed` (`Factory.ml:199,354-360` = `MemVar.Make(Factory.Var)(MemTyped)`):**
  1. `RefUsage.compute_usage` (`RefUsage.ml:751-766`) propagates only `called.spec_globals` and `called.spec_formals` from callees to callers, ignoring `called.code` and CIL's `x.vaddrof` flag (unlike `MemVar.Static` at `MemVar.ml:48`).
  2. `AssignsCompleteness.ml:115-126` warns only on `FromAny`, not `From []` (`assigns gp \from \nothing`), and `init.spec_globals` does not mention `x`.
  3. Consequently `RefUsage.get ~kf:main x = ByValue`, so `MemVar.ml:383` places `x` in a private scalar chunk `SVAR x` disjoint from `MemTyped`'s heap `M_int`; `set()` (`assigns *gp \from \nothing`) never havocs `SVAR x`.
  4. `MemoryContext.ml:337-387` omits `\separated(gp, &x)` because `x` is `NotUsed` in `set()` and `out_pointers_separation` ignores directly assigned global pointers (`assigns gp`).
- **Live confirmation:** `bug_wp_from_nothing_typed.c` proves `assert A: x == 1;` Valid under default `-wp` (`Typed`), whereas `-wp-model Typed+raw` (disabling `MemVar`) leaves `A` unproved (`Timeout`). C99 runtime prints `x=2`.
- **Rocq theorems:** `refute_buggy_wp_from_nothing_typed` and `fixed_wp_from_nothing_typed_satisfies_spec`.

### Exact Live Reproducer Commands & Expected Checks

1. **`#422` (`caveat_nullable_missing_sep`):**
   - Bug: `frama-c -wp -wp-model Caveat -wp-no-rte -wp-check-memory-model bug_caveat_nullable.c -wp-prover qed,alt-ergo,z3 -wp-timeout 5 -wp-cache none -then -report` -> `20 Completely validated / 20 Total` (`Post-condition 'A'` Valid, all `wp_typed_caveat` hypotheses Valid; `requires \separated(q, &g)` absent).
   - Control: `frama-c -wp -wp-model Caveat -wp-no-rte -wp-check-memory-model ctl_caveat_nullable.c -wp-prover qed,alt-ergo,z3 -wp-timeout 5 -wp-cache none -then -report` -> emits `requires \separated(q, &g);` and fails call precondition.
   - Runtime: `gcc -std=c99 -O0 -fsanitize=address,undefined` prints `g=1` and exits `1`.
2. **`#423` (`wp_subset_union_unsound`):**
   - Bug: `frama-c -wp bug_subset_union.c -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none -then -report` -> `Post-condition 'F'` (`\false`) Valid by Qed (`4 / 4`).
   - Control: `frama-c -wp ctl_subset_union.c -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none -then -report` -> `Post-condition 'F'` Unknown.
3. **`#424` (`wp_pointer_comparable_unsound`):**
   - Bug: `frama-c -wp bug_ptr_comparable.c -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none -then -report` -> `f_ptr_null` `Post-condition 'F'` (`\false`) Valid (Alt-Ergo) AND `f_ptr_oob` `Post-condition 'OOB'` Valid (Qed).
   - Control: `frama-c -wp ctl_ptr_comparable.c -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none -then -report` -> `Post-condition 'F'` Unknown.
   - Runtime: `(void *)&x == (void *)0` evaluates cleanly to `0` under `gcc -O0 ASan+UBSan` and `clang -O2`.
4. **`#425` (`tac_bitrange_land_any`):**
   - Bug (`n = 0`): `(cd tactics/tac_bitrange && frama-c -wp bug_bitrange_zero.c -wp-prover script,alt-ergo -wp-session s -wp-timeout 5 -wp-cache none -then -report)` -> `4 / 4 Completely validated` (`Script (Tactic) (Qed)`).
   - Bug (`n = -5`): `(cd tactics/tac_bitrange && frama-c -wp bug_bitrange_neg.c -wp-prover script,alt-ergo -wp-session s -wp-timeout 5 -wp-cache none -then -report)` -> `4 / 4 Completely validated` (`Script (Tactic) (Qed)`).
   - Control: same C files with `-wp-prover alt-ergo,z3,cvc5` (no script) -> `Timeout`.
   - Runtime: `(-1 & 1) == 1` (`<= 0` is `0`) and `(-6 & 0) == 0` (`<= -5` is `0`).
5. **`#426` (`wprte_special_float_status`):**
   - Bug: `frama-c bug_wprte_special_float.c -warn-special-float none -rte -rte-float-to-int -then -no-rte -warn-special-float non-finite -wp -wp-rte -wp-prover qed,alt-ergo -wp-cache none -then -print` -> `No goal generated`, `2 / 2 Proved`, `is_nan_or_infinite` assertion absent.
   - Control: `frama-c bug_wprte_special_float.c -warn-special-float non-finite -wp -wp-rte -wp-prover qed,alt-ergo -wp-cache none -then -print` -> emits `assert rte: is_nan_or_infinite: \is_finite(\add_double(x, y));` (`Unknown`).
   - Runtime: `isfinite(1e308 + 1e308) == 0`.
6. **`#427` (`refusage_param_byaddr`):**
   - Bug: `frama-c bug_refusage_param_byaddr.c -wp -wp-prover qed,alt-ergo,z3,cvc5 -wp-timeout 10 -wp-cache none` -> aborts with `User Error: Address of logic value (var:x)`.
   - Control: `frama-c ctl_refusage_param_byaddr.c -wp -wp-prover qed,alt-ergo,z3,cvc5 -wp-timeout 10 -wp-cache none` -> exits `0`, leaves `assert A: x == 1;` `Timeout`.
7. **`#428` (`why3import_recursive_ddata`):**
   - Bug: `frama-c bug_why3import_rec.c -wp -wp-library . -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none` -> aborts with `Redefinition of type my_thy::MyThy::tree` / `logic type my_thy::MyThy::tree is already defined`.
   - Control: `frama-c ctl_why3import.c -wp -wp-library . -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none -then -report` -> `4 / 4 Completely validated`.
8. **`#429` (`driver_boolean_kind`):**
   - Bug: `frama-c bug_drv.c -wp -wp-driver bug_drv.driver -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none -then -report` -> `Warning: Builtin my_not undefined with signature (bool)`, `Unknown (Stronger)`.
   - Control: `frama-c ctl_drv.c -wp -wp-driver ctl_drv.driver -wp-prover qed,alt-ergo -wp-timeout 5 -wp-cache none -then -report` -> `4 / 4 Completely validated`.

## 4. Model-Only & Design Findings (Audited, Not Filed as Separate Live Issues)

These findings were confirmed in upstream source and are formalized on the Rocq
models (`class=cand` / design findings), without opening duplicate or
non-reproducible live issues:

- **`MemBytes.ml:458-486` (`encode_decode_*` / `encode_bounds_*`):** unguarded `forall i: int. i = f32_to_int (int_to_f32 i)` contradicts `is_uint32 (f32_to_int f)` at `i = -1`; SMT solvers did not trigger it live on C99 float loads/stores because ground terms passed to `int_to_f32` come from `read_uint32` (in range).
- **`MemBytes.ml:889-897` (`pointers_int_range` vs `memaddr.addr_of_int_bijection`):** finite-cardinality pigeonhole contradiction on `{ shift (global G) k | k : int }` (all statically allocated, mapped injectively into `[0, 2^64)`); unreachable by SMT solvers in finite time.
- **`RefUsage.ml:787` (`fixpoint state_fp.todo`):** recurses on `state_fp.todo` (emptied at line 767) instead of `state_fp.redo`, rendering the fixpoint loop dead beyond pass 1. Live 3-hop probe (`main -> mid(&x) -> leaf(p)` with `mid` having `assigns gp, *p;` or no spec) confirmed WP proves `assert x == 1` Valid by Qed (`15/15` and `12/12`), which is caused by `kf_calls` reading only immutable `called.spec_globals`/`called.spec_formals` (same root cause as `#288`; iterating `state_fp.redo` alone would not fix it because `spec_globals`/`spec_formals` are never updated during `fixpoint`).
- **`Vset.ml:182` (`is_empty` on `Descr`) and `Vset.ml:105` (`sub_range`):** `is_empty (Descr(xs,t,p))` emits ill-typed `t = Set.empty` instead of `forall xs, not p` (not reached by current `MemAddr`/`MemVal` callers, which construct `Range` only); `sub_range` omits `x <= y` guard for singleton target (currently unused).
- **`wpReached.ml:60-63` & `:166-178`:** `is_predicate false (Por(p,q))` correctly uses `&&` (so `assert \false || \true;` is NOT misclassified as `F_dead`), while `is_predicate true (Por(p,q))` on line 62 uses `&&` instead of `||` (precision-only, and live probing confirmed CIL constant-folds `\false || \true`, `!((x == 0) || \true)`, and `((x == 0) || \true) ==> \false` at parse time before `wpReached` sees them); `unreachable` memoized DFS cycle cut can permanently cache `Some true` on a reachable cycle node when a back-edge precedes the entry edge in `prev` (unreached live because WP rejects non-natural `goto` loops and marks natural `Loop` headers `F_entry`).
- **`TacBitrange.ml:69-80` & `:246`:** `leq_land` has an inverted `Z.leq n zero` guard passing `Z.neg n` to `log2m` on `n > 0`; `Inside(Goal p, e)` passes whole `g` instead of `e` to `select_goal` (precision/dead-code defects accompanying `#425`).
- **`Why3Import.ml:162`:** `Range _ | Float _ -> None` drops Why3 range/float type bounds on import (accompanying `#428`).
- **`plugins/region/src/{logic.ml:60,lookup.ml:153}`:** `TIndex` passes the array type `ty` instead of element type `te` to `Memory.add_index` / `Memory.index` (unlike C `lookup.ml:34`), causing coarser cell sizes until narrowed by scalar `sized`/`add_field`.
- **`LogicSemantics.ml:906-909`:** `\fresh`, `\allocable`, and `\freeable` currently raise `Warning.error "Allocation not yet implemented"`; modeled cleanly in `WgMemFrontier.v` for dynamic `malloc`/`free` liveness.
- **`cmath.mlw`:** all remaining unproved lemmas (`abs_def`, `sqrt_lin0/1`, `sqrt_0/1`, `exp_sum_opposite`, `log2/10_increasing`, `Pow_*`, `pow_from_int`, `Sin_asin`, `Cos_acos`) are mathematically valid under their stated guards (`[-1, 1]`, `x > 0`, etc.); proved in `WgWhy3Math.v`.

## 5. Verification & Differential Gates

1. **Rocq offline verification (`wp-gap-verified/rocq/verify.sh` in `wp-gap-rocq:local`, `--network=none`):**
   - Source hygiene: 0 `Admitted` / `admit` / `Axiom` / `Parameter` / top-level `Variable`, ASCII, LF, modular file size, 0 `.lia.cache`/`.nia.cache`/`.nra.cache`, shim identical to `wp-region-why3-verified`.
   - Clean `dune build` with 0 warnings.
   - `Print Assumptions` audit -> `rocq_report.json` (0 custom axioms).
   - Byte-identical fresh extraction into `rocq/extracted/wp_gap_core_rocq.ml(i)`, 0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs.
   - Standalone `ocamlopt` compile + smoke test of every verified vs `_upstream` operation.
   - Strict cross-check of every `class=bug` witness against `diff/diff_report.json`.
2. **5-part offline differential suite (`wp-gap-verified/diff/run_diff.sh` in `framac-dropin-src:local`, `--network=none`):**
   - Part 1: 4-way gcc/clang C99 + ASan/UBSan ground-truth oracle (`c99_wg_oracle.c`).
   - Part 2: Live vanilla Frama-C 35.0~~dev WP CLI reproducers + paired controls (`diff/live/bug_*.c`, `ctl_*.c`, `tactics/tac_bitrange/`, `manifest.json`) for `#422`-`#429` plus `#288` Typed root-cause reproducer.
   - Part 3: Seeded C99+ACSL differential corpus (`diff/seeded_programs.py`) covering Areas 1-4.
   - Part 4: Direct upstream OCaml API probe (`diff/diff_probe_upstream.ml`).
   - Part 5: Extracted-OCaml replay + deliberate mutant kills (`diff/diff_probe_extracted.ml`) -> `diff/diff_report.json`.
3. **Host Python test & hygiene gates:**
   - `pytest`, `ruff check`, `ruff format --check`, `mypy` on `wp-gap-verified/tests/test_wp_gap_verified.py`.
   - Zero leftover stopped/temp Docker containers, zero solver cache files, explicit `./`/`../` Markdown links, LF line endings, zero emojis.
