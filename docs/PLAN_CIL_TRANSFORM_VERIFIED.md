# Verification Plan: `CilTransform_core` (`cil-transform-verified/`)

## 1. Objective

Formally verify the Frama-C kernel AST lowering and transformation passes against upstream CompCert `3.18` (`Integers`, `Values`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) on unified Track B (`Rocq 9.2.0`, `Flocq 4.2.2`, `CompCert 3.18`, `OCaml 5.5.2`, `Zarith 1.14`), extract the models to OCaml, and run a live differential, C99 oracle and bug-hunting campaign against Frama-C `35.0~~dev (Bromine)` (git `438c6df4c2`, image `framac-dropin-src:local`):

1. `cabs2cil.ml` statement and expression lowering outside Stage 34 (`Cil_core`): assignments of conditionals, calls and short-circuit operators, compound assignments, postfix increments, `for` / `do`-`while` `continue` labels.
2. Kernel passes: `unfold_loops.ml` (`-ulevel`, `loop unfold`), `cfg.ml` (`-simplify-cfg` switch lowering), `oneret.ml`, `rmtmps.ml`, `mergecil.ml`, `alpha.ml`.
3. AST transformations: `inline.ml` (`-inline-calls`), `inline_stmt_contracts.ml`, `contract_special_float.ml` (`-warn-special-float`), `filter.ml`, `clone.ml`, `demote_string_literal.ml`.

Out of scope (covered elsewhere): constant folding, initializers, layout (Stage 34, #199-#211); ghost code, `populate_spec`, `infer_assigns`, `allocates`, `asm_contracts` (Stage 37).

## 2. Module Decomposition

All modules under [`../cil-transform-verified/rocq/`](../cil-transform-verified/rocq/) stay below 1,500 lines:

1. `CtTypes.v`: integer kinds (x86_64, bit-fields), C99 conversions, promotions, usual arithmetic conversions, checked arithmetic.
2. `CtLang.v`: executable CIL target language (pure expressions, `Set` / `Call`, `If`, `Loop`, labelled blocks with forward and backward `goto`, `break` / `continue` / `return`), fuel interpreter, fuel monotonicity.
3. `CtLower.v`: assignment lowering (`low`, `low_up`), `low_sound`, `asg_sound`, `asgop_sound`, `asgop_idx_sound`, `postinc_sound`, `lower_for_sound`, `lower_dowhile_sound`, `collapse_ok_sound`.
4. `CtUnroll.v`: loop unrolling with `break` / `continue` redirection, `unroll_sound`.
5. `CtUnrollAnnot.v`: `LoopEntry` rebinding, invariant establishment, copy naming, goto retargeting.
6. `CtSwitch.v`: `-simplify-cfg` switch dispatch (C99 6.8.4.2).
7. `CtInline.v`: inlining with formal copy-in, shared statics, `Pre` rebinding.
8. `CtSpecialFloat.v`: special-float contract rewriting.
9. `CtOneret.v`: single-return transformation (`oneret_sound`, `oneret_void_sound`).
10. `CtMerge.v`: multi-file linking with alpha-renamed statics, intra-TU tentative+init statics, and cross-TU tentative definitions (`merge_sound`), `rmtmps` reachability and convergence (`rmtmps_sound`, `rmtmps_converges`).
11. `CtScoped.v`: VLA size capture (`vla_size_captured`), compound-literal re-initialization in loops (`compound_literal_reinit`), statement expressions (`stmt_expr_sound`).
12. `CtClone.v`: `clone.ml` copies under an injective renaming (`clone_sound`), `filter.ml` removal of unobserved stores (`filter_sound`).
13. `CtApi.v`: flat extractable operations (`api_*` verified, `api_*_upstream` faithful).
14. `NegativeWitnesses.v`: `WITNESS` catalogue with `refute_buggy_*` / `fixed_*_satisfies_spec` pairs.
15. `CilTransformCompCertBridge.v`: `ClightBigstep.exec_stmt` and `Cop.sem_cast` bridge (universal C99 integer casts, short-circuit lowering linked to `CtLower.low`, universal conditional `tresult` conversion, `_Bool` stores, terminating `while (c) body` unrolling with `Sbreak`).
16. `Extract.v`: `Print Assumptions` of every Theorem and extraction to `extracted/cil_transform_core_rocq.{ml,mli}`.

## 3. Live Defects

Confirmed live (each with reproducer and control; GitHub issues on `Harvester57/Frama-C-verification`, labels `bug`, `upstream-pending`, `soundness` where marked):

| Stem | Issue | Upstream lines | Class |
| --- | --- | --- | --- |
| `cond_assign_tresult` | #243 | `cabs2cil.ml:6214,7342-7365,5472-5490` | soundness |
| `bool_call_collapse` | #244 | `cabs2cil.ml:3366-3378,7105-7113` | soundness |
| `simplify_cfg_default` | #245 | `cfg.ml:547-551,559-590` | soundness |
| `ulevel_residual_loopentry` | #246 | `unfold_loops.ml:259-272,645-648` | soundness |
| `inline_pre_label` | #247 | `inline.ml:56-158` | soundness |
| `special_float_negated_requires` | #248 | `contract_special_float.ml:42-49,93-102` | soundness |
| `special_float_merge_assigns` | #249 | `contract_special_float.ml:80-88` | soundness |
| `ulevel_invariant_residual_only` | #250 | `unfold_loops.ml:603-609` | soundness |
| `ulevel_copy_name_capture` | #251 | `unfold_loops.ml:87-100` | printed code |
| `ulevel_goto_loop_label` | #252 | `unfold_loops.ml:376,529-552,653-657` | printed code |
| `inline_requires_dropped` | #253 | `inline.ml:113-116` | soundness |

Live reproducers are `diff/live/bug_<stem>.c` with controls `diff/live/ctl_<stem>.c`; the differential report id is `bug_<stem>`.

## 4. Differential Campaign (`diff/run_diff.sh` -> `diff/diff_report.json`)

All runs are offline (`docker create --network=none`, `docker cp`, no bind mounts).

- Part A (C99 oracle): `diff/c99_cil_transform_oracle.c` enumerates conversion chains of `?:` assignments, `_Bool` stores of call results, compound assignments and postfix increments over all integer kinds, and `switch` dispatch tables; compiled with gcc and clang (and UBSan), compared with the Python truth and the extracted model.
- Part B (live): every `bug_<stem>.c` reproduces with its option set and every `ctl_<stem>.c` agrees; evidence runs (`-print`, `-eva`, `-wp`) recorded.
- Part C (seeded programs): generated deterministic programs (no unspecified order, no UB) exercising lowering, `-ulevel 1..3`, `-simplify-cfg`, `-inline-calls`; native gcc and clang versus `frama-c -print -ocode` recompiled with gcc and clang (4-way); live mismatches must be attributed to a confirmed defect. A probe corpus (`diff/probes/`, 129 programs covering compound literals, VLAs, statement expressions, inlining, float/const-folding, and multi-file linking) runs through the same 4-way comparison plus native `-O2` and UBSan checks. Every run must agree or match a named exclusion.
- Part D (structural upstream probe): `-print` output of enumerated shapes (branch casts of `?:` assignments, collapsed calls, `-simplify-cfg` dispatch order, unrolled `LoopEntry` labels, special-float clauses) compared with the `_upstream` models, plus two-unit linking programs (live Frama-C and `gcc -fcommon` against `api_resolve_sep`).
- Part E (extracted harness): every `api_*` operation checked against an independent reference, plus mutants of the extracted code that must be caught.

## 5. Gates

- `rocq/verify.sh`: `source_hygiene`, `clean_build` (`dune build -j 4`), `assumption_audit`, `extraction_hygiene`, `ocaml_compile_and_smoke`, `negative_witnesses_and_report` -> `rocq/rocq_report.json`.
- `tests/test_cil_transform_verified.py`: `pytest cil-transform-verified/tests -n 0`, `ruff`, `mypy`.
