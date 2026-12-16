# `CilTransform_core`: Formally Verified Model of Frama-C CIL Lowering, Linking, Loop Unfolding and Kernel AST Transformations

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An imperative language with side-effect-free integer expressions over typed integer variables and arrays, statements for assignment, external call, conditional, loop, labelled block, break, continue, goto and return, and a fuel-bounded interpreter for it. Assignment right-hand sides with conditionals, calls and short-circuit operators are lowered to these statements, and separate models cover loop unrolling, switch dispatch, single-return rewriting, linking of global declaration lists, reachability pruning, annotation inlining and contract rewriting.
>
> **Central types:** `stmt` (inductive type, `10` constructors, [`CtLang.v`](./rocq/CtLang.v)); `pexpr` (inductive type, `5` constructors, [`CtLang.v`](./rocq/CtLang.v)); `rhs` (inductive type, `5` constructors, [`CtLower.v`](./rocq/CtLower.v)); `ikind` (inductive type, `10` constructors, [`CtTypes.v`](./rocq/CtTypes.v)).
>
> **Limits of the model:**
>
> - The kind type lists integer kinds and bit-field kinds; it has no pointer, structure or floating-point case. (`ikind` in [`CtTypes.v`](./rocq/CtTypes.v))
> - Memory is a function from an identifier and an integer offset to an integer. (`state` in [`CtLang.v`](./rocq/CtLang.v))
> - A call statement denotes an external function whose result is supplied by an oracle indexed by the trace length. (`outcome` in [`CtLang.v`](./rocq/CtLang.v))
> - The linking model works on translation units given as lists of global declarations with a name, a static flag and a definition kind. (`gdecl` in [`CtMerge.v`](./rocq/CtMerge.v))
>
> **Operations:** `32` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `10` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `3` class B, `28` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). Analyses also call `7` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Stage 41 of the verification campaign. `CilTransform_core` formalizes, in Rocq 9.2 against upstream CompCert 3.18, the kernel passes that rewrite a C program before any analyzer sees it:

- the `cabs2cil.ml` lowering of assignments (conditionals, calls, short-circuit operators, compound assignments, postfix increments);
- loop unfolding (`-ulevel`), `-simplify-cfg` switch lowering, the single-return transformation, multi-file linking with `static` isolation, and `rmtmps` pruning;
- the `-inline-calls` and special-float contract transformations.

For each pass it proves the verified version sound. It then extracts both the verified models and the faithful upstream models to OCaml 5.5.2, and checks them differentially against live Frama-C and against gcc and clang.

Upstream under test: Frama-C `35.0~~dev (Bromine)`, git `438c6df4c2`, from the local image `framac-dropin-src:local` (sources in `/home/opam/frama-c`). [`../docs/PLAN_CIL_TRANSFORM_VERIFIED.md`](../docs/PLAN_CIL_TRANSFORM_VERIFIED.md) has the plan. [`./TCB_AUDIT.md`](./TCB_AUDIT.md) has the trusted base and the modeling caveats.

Modeled upstream code:

1. Lowering: `src/kernel/internals/typing/cabs2cil.ml`. This covers `?:` assignments and their `tresult` conversion, the `allow_return_collapse` call-result collapse, compound assignment, postfix increment, and `&&` / `||` / `?:` short-circuit order. It does not repeat Stage 34 (`Cil_core`, #199 to #211).
2. Kernel passes:
   - `unfold_loops.ml`: unrolled copies, `break` / `continue` redirection, `LoopEntry`, invariants, copy naming, `goto` retargeting;
   - `cfg.ml`: `-simplify-cfg` switch dispatch;
   - `oneret.ml`, `mergecil.ml`, `alpha.ml` and `rmtmps.ml`.
3. AST transformations:
   - `inline.ml`: `Pre` rebinding, callee `requires`, shared statics, fresh locals;
   - `contract_special_float.ml`: `-warn-special-float` behavior removal and merge.

   `clone.ml` (function copies) and `filter.ml` (statement selection) are modeled in [`./rocq/CtClone.v`](./rocq/CtClone.v). `demote_string_literal.ml` and `inline_stmt_contracts.ml` were audited, and no defect was found in them.

## Verification Summary

| Item | Result |
| --- | --- |
| Rocq gates ([`./rocq/verify.sh`](./rocq/verify.sh)) | 6/6 passed, offline, [`./rocq/rocq_report.json`](./rocq/rocq_report.json); 11/11 bug witnesses `confirmed_live` against [`./diff/diff_report.json`](./diff/diff_report.json) |
| Proved statements | 217 (72 Theorems + 145 Lemmas), 0 `Admitted` |
| Assumption audit (every Theorem) | 62 closed; in the CompCert bridge only, 6 depend on Stdlib.Reals and 4 on Stdlib.Reals plus the CompCert `Events` parameters; 0 unexpected axioms |
| Rocq sources | 16 files, 5,253 lines (largest: [`./rocq/CtLower.v`](./rocq/CtLower.v), 857) |
| Extracted OCaml | [`./rocq/extracted/cil_transform_core_rocq.ml`](./rocq/extracted/cil_transform_core_rocq.ml) (2,131 lines) and `.mli` (630 lines); 42 `api_*` operations (32 verified + 10 `_upstream`) |
| Differential campaign ([`./diff/run_diff.sh`](./diff/run_diff.sh)) | 5/5 parts passed, offline, [`./diff/diff_report.json`](./diff/diff_report.json); 0 unexplained mismatches |
| Live defects | 11 confirmed, issues #243 to #253 |

Main theorems:

- Lowering ([`./rocq/CtLower.v`](./rocq/CtLower.v)):
  - `low_sound`, `asg_sound`: the verified lowering of an assignment whose right-hand side mixes conditionals, calls and `&&` / `||` executes in the CIL model to the C99 value. Every branch applies the pending conversion chain, including the conversion to the conditional's type. The trace of external calls is part of the result, so the calls run in the same left-to-right order as in the source, and only the evaluated operand of a short-circuit or a conditional is called.
  - `asgop_sound`, `asgop_idx_sound`, `postinc_sound`: scalar and indexed compound assignment (`a[idx] op= e`, evaluating `idx` once into a temporary per C99 6.5.16.2p3), and postfix increment or decrement (any step `d`, including `-1`), with the old value stored before the update. Bit-field `+=` is additionally covered by the Part A oracle and Part C probes.
  - `lower_for_sound`, `lower_dowhile_sound`: `for` and `do`-`while` lowering with `continue`-label redirection.
  - `collapse_ok_sound`: a call result is stored without its temporary only when the conversion is the identity, which excludes `_Bool` against `unsigned char`.
- Loop unfolding:
  - `unroll_sound` ([`./rocq/CtUnroll.v`](./rocq/CtUnroll.v)): `k` unrolled copies with `break` / `continue` redirected to fresh labels behave as the original loop. This covers `goto` escaping the body.
  - In [`./rocq/CtUnrollAnnot.v`](./rocq/CtUnrollAnnot.v):
    - `unroll_annot_loopentry_sound`, `loopentry_sound`: `LoopEntry` is rebound in the residual loop over an explicit unrolled-loop annotation AST;
    - `invariant_sound`: invariants are established at every unrolled head and checked on the residual loop;
    - `copy_name_fresh`: copied names do not capture existing ones;
    - `retarget_labelled`, `retarget_preserves`: every `goto` keeps a labelled target with exact position-by-position target label preservation.
- Scoped objects of the lowering ([`./rocq/CtScoped.v`](./rocq/CtScoped.v)):
  - `vla_size_captured`: the size temporary of a VLA keeps the value of the size expression at the declaration, even when the body assigns the size variable;
  - `compound_literal_reinit`: a compound literal in a loop holds its initializer on every exit, through `continue`, `break`, `return` and `goto` (C99 6.5.2.5p16);
  - `stmt_expr_sound`: `x = ({ items; e })` is lowered to the items followed by `x = e`, including `goto` between the items.
- In [`./rocq/CtClone.v`](./rocq/CtClone.v):
  - `clone_sound`: a function body copied with an injective renaming of its variables runs in lockstep with the original (same outcome and trace, related memories);
  - `filter_sound`: dropping the stores to unobserved variables, when the kept code reads only observed ones, keeps the outcome, the trace and every observed variable.
- `dispatch_sound` ([`./rocq/CtSwitch.v`](./rocq/CtSwitch.v)): `-simplify-cfg` dispatch follows C99 6.8.4.2, so `default` is taken only when no `case` matches.
- `oneret_sound`, `oneret_void_sound` ([`./rocq/CtOneret.v`](./rocq/CtOneret.v)): rewriting every `return e` (or `return;` / fallthrough in `void` functions) into a store and a `goto` to a single return yields the original result, converted to the return type.
- In [`./rocq/CtMerge.v`](./rocq/CtMerge.v):
  - `merge_sound`: an incremental deduplicating fold over translation units resolves every reference to the same value as in separate compilation, including intra-TU tentative+init `static` definitions (C99 6.9.2p2), cross-TU tentative definitions and `extern`;
  - `merge_statics_isolated`: renamed statics of different units never alias;
  - `rmtmps_sound`, `rmtmps_converges`: the kept set equals exact graph reachability from the roots and converges in at most `length U` steps.
- In [`./rocq/CtInline.v`](./rocq/CtInline.v):
  - `inline_pre_sound`: `\at(e, Pre)` in inlined code still denotes the callee entry;
  - `inline_requires_sound`: callee `requires` become checked `IA_Assert` annotations at the call site rather than skipped `IA_StmtContract` clauses;
  - `inline_copyin_sound`: formal parameter copy-in followed by the renamed callee body matches direct callee execution;
  - `inline_static_shared`, `inline_locals_fresh`: statics are shared and locals are fresh.
- `sf_fixed_sound` ([`./rocq/CtSpecialFloat.v`](./rocq/CtSpecialFloat.v)): proves two-sided precondition equivalence (`pre t x <-> pre c x /\ no_special c x`), eliminates vacuous `requires \false` solutions, and intersects `assigns` (`intersect_assigns`) when merging a complete/disjoint remaining behavior.
- Extractable API ([`./rocq/CtApi.v`](./rocq/CtApi.v)): bijective temporary encoding across all `ikind` (`api_tmp_inj`, `tenv_of_api_tmp`) with end-to-end wrapper soundness theorems (`api_lower_sound`, `api_lower_postinc_sound`, `api_labelled_spec`).
- Bridge ([`./rocq/CilTransformCompCertBridge.v`](./rocq/CilTransformCompCertBridge.v)): stated over CompCert's `ClightBigstep.exec_stmt` and `Cop.sem_cast`:
  - `bridge_conv_sem_cast_32`, `bridge_conv_sem_cast_32_64`: universal integer cast agreement across C99 kinds;
  - `bridge_cond_tresult_cast_general`, `bridge_cond_tresult_cast`: universal and concrete conditional `tresult` cast agreement directly linking `CtLower.low` to Clight `Ecast`;
  - `bridge_bool_cast_conv`, `bridge_bool_store_2`: `_Bool` casts and stores;
  - `bridge_and_short_circuit`, `bridge_and_right`, `bridge_and_lowered_ctlower`: short-circuit `&&` lowering linked directly to `CtLower.low`;
  - `bridge_unroll_while`: terminating C `while (c) body` unrolling including `Sbreak` exit.

Differential parts:

Oracle rule: live Frama-C must equal the `_upstream` models, the verified models must equal the C99 ground truth (gcc and clang on the original program), and every live mismatch must be attributed to a confirmed defect.

- Part A: the C99 oracle [`./diff/c99_cil_transform_oracle.c`](./diff/c99_cil_transform_oracle.c) is generated by [`./diff/gen_c99_oracle.py`](./diff/gen_c99_oracle.py). It produces 59,674 records:
  - `?:` conversion chains: 16,000;
  - compound assignments over all integer kinds and bit-fields: 41,550;
  - pre- and post-increments/decrements: 1,838;
  - `switch` tables: 130;
  - `_Bool` stores of call and variable values: 156.

  The output is byte-identical under gcc and clang at `-O0` and `-O2`, clean under ASan+UBSan, and agrees 59,674/59,674 with both the independent Python reference and the extracted OCaml model.
- Part B: in [`./diff/live/`](./diff/live/), 11/11 defects reproduce live. That is 15/15 reproducer runs and 17/17 control runs. All 19/19 upstream source signatures are present.
- Part C: 60 seeded programs ([`./diff/seeded_programs.py`](./diff/seeded_programs.py), seed 42, corpus hash in the report) run under lowering, `-ulevel 1..3`, `-simplify-cfg` and `-inline-calls`. Results:
  - 4-way comparison (native gcc and clang against `frama-c -print -ocode` recompiled with gcc and clang): 390 runs agree (including 30 `combined` runs with `-inline-calls` and 30 without), 30 are not applicable (inlining without callees), 0 are unexplained;
  - native builds are `-O2`-consistent and UBSan-clean.

  Part C also runs a probe corpus of 129 programs ([`./diff/probes/`](./diff/probes/), families `f1`..`f12` and `mf_*`) through the same 4-way comparison, plus native `gcc -O2` agreement and UBSan checks (with `-fcommon` for multi-file probes). The corpus covers:
  - short-circuit operators and `?:`;
  - compound assignment and bit-fields;
  - compound-literal lifetime across loops, `goto` and `switch`;
  - VLAs;
  - statement expressions and the comma operator;
  - `switch`;
  - loops and `goto` under `-ulevel`;
  - `-inline-calls`: recursion, side-effecting arguments, `static` counters, `return` in loops, `\old`, and variadic refusal under `-no-variadic-translation`;
  - single return and `rmtmps`;
  - floating-point constants/conversions (`f11`) and constant folding (`f12`);
  - multi-file linking: tentative definitions, `static` isolation, prototype, struct and enum merging.

  Results: 175 runs, 165 agree 4-way, 175/175 native `-O2` and UBSan clean, and 10 are covered by named exclusions. The exclusions are inputs that Frama-C rejects (multi-dimensional, side-effecting and `typedef` VLAs, and a C99 6.9p5 multiple external definition) and printed variadic code that cannot be recompiled. None is unexplained, and none is a new defect.
- Part D: a structural probe compares live printed forms with the `_upstream` models. There are 0 unexplained cases:
  - `?:` assignments: 4,096 values and 512/512 shapes;
  - call collapse: 204/204 pairs, and all identical under `-no-collapse-call-cast`;
  - `-simplify-cfg`: 1,440/1,440 dispatches equal `api_dispatch_upstream`, and native equals `api_dispatch`;
  - `-ulevel` `LoopEntry`: 9/9 (including `rebound_before_invariant`);
  - special-float contracts: 216/216;
  - two-unit linking: 258/258 references, with live and `gcc -fcommon` both equal to `api_resolve_sep`.
- Part E: [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml) runs 19,085 checks over all 42 operations against an independent Python reference (including `low_up`, loop unrolling, `oneret` simulation, two-sided `sf_fixed`, intra-TU static linking, and `E tmp` injectivity), with 0 failures; 19/19 mutants of the extracted code are caught.

## File Index

| File | Content |
| --- | --- |
| [`./rocq/CtTypes.v`](./rocq/CtTypes.v) | Integer kinds (x86_64, bit-fields), C99 conversions, promotions, usual arithmetic conversions, checked arithmetic |
| [`./rocq/CtLang.v`](./rocq/CtLang.v) | CIL target language with labelled blocks and `goto`, fuel interpreter, monotonicity |
| [`./rocq/CtLower.v`](./rocq/CtLower.v) | Verified `low` and faithful `low_up` assignment lowering, compound assignment, postfix increment |
| [`./rocq/CtUnroll.v`](./rocq/CtUnroll.v) | Loop unrolling with `break` / `continue` redirection |
| [`./rocq/CtUnrollAnnot.v`](./rocq/CtUnrollAnnot.v) | `LoopEntry`, invariants, copy naming, `goto` retargeting |
| [`./rocq/CtSwitch.v`](./rocq/CtSwitch.v) | `-simplify-cfg` dispatch |
| [`./rocq/CtInline.v`](./rocq/CtInline.v) | Inlining of contracts and locals |
| [`./rocq/CtSpecialFloat.v`](./rocq/CtSpecialFloat.v) | Special-float contract rewriting |
| [`./rocq/CtOneret.v`](./rocq/CtOneret.v) | Single-return transformation |
| [`./rocq/CtMerge.v`](./rocq/CtMerge.v) | Multi-file linking, alpha-renamed statics, `rmtmps` closure |
| [`./rocq/CtScoped.v`](./rocq/CtScoped.v) | VLA size capture, compound-literal re-initialization, statement expressions |
| [`./rocq/CtClone.v`](./rocq/CtClone.v) | Function cloning (`clone.ml`), statement filtering (`filter.ml`) |
| [`./rocq/CtApi.v`](./rocq/CtApi.v) | 42 flat extractable operations |
| [`./rocq/CilTransformCompCertBridge.v`](./rocq/CilTransformCompCertBridge.v) | Bridge to CompCert `Integers`, `Values`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | `WITNESS` catalogue, `refute_buggy_*` / `fixed_*_satisfies_spec` pairs |
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all 72 Theorems, extraction |
| [`./diff/`](./diff/) | Offline differential campaign (Parts A to E), live reproducers in [`./diff/live/`](./diff/live/) |
| [`./tests/test_cil_transform_verified.py`](./tests/test_cil_transform_verified.py) | Host QA suite |
| [`./TCB_AUDIT.md`](./TCB_AUDIT.md) | Trusted computing base and modeling caveats |

## Confirmed Live Defects (Frama-C `35.0~~dev (Bromine)`)

Every defect has:

- a live reproducer `diff/live/bug_<stem>.c` and a control `diff/live/ctl_<stem>.c`;
- a `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` pair in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v).

Labels: `bug` and `upstream-pending`, plus `soundness` where marked. Nothing was filed upstream.

| Issue | Stem | Class | Upstream location | Live symptom |
| --- | --- | --- | --- | --- |
| [#243](https://github.com/Harvester57/Frama-C-verification/issues/243) | `cond_assign_tresult` | Soundness | `cabs2cil.ml:6214,7342-7365,5472-5490` | each branch of `x = c ? e2 : e3` is converted directly to the lvalue type, skipping the conditional's type: `x = c ? -1 : 0u` gives -1 where C99 gives 4294967295, and Eva reports a true assertion invalid |
| [#244](https://github.com/Harvester57/Frama-C-verification/issues/244) | `bool_call_collapse` | Soundness | `cabs2cil.ml:3366-3378,7105-7113` | `allow_return_collapse` treats `_Bool` as `unsigned char`: `b = g()` with `g` returning 2 stores 2 in a `_Bool`, and Eva reports a true assertion invalid; `-no-collapse-call-cast` is correct |
| [#245](https://github.com/Harvester57/Frama-C-verification/issues/245) | `simplify_cfg_default` | Soundness | `cfg.ml:547-551,559-590` | `-simplify-cfg` dispatches `default` before later cases when it is not the first label of its statement (`case 1: default:`), so `f(2)` takes `default` and Eva misses a division by zero |
| [#246](https://github.com/Harvester57/Frama-C-verification/issues/246) | `ulevel_residual_loopentry` | Soundness | `unfold_loops.ml:259-272,645-648` | `\at(e, LoopEntry)` is unchanged in the residual loop, where it now denotes the state after N iterations; WP proves a false assertion |
| [#247](https://github.com/Harvester57/Frama-C-verification/issues/247) | `inline_pre_label` | Soundness | `inline.ml:56-158` | `\at(e, Pre)` in inlined annotations denotes the caller's pre-state; Eva validates an assertion that fails in the callee |
| [#248](https://github.com/Harvester57/Frama-C-verification/issues/248) | `special_float_negated_requires` | Soundness | `contract_special_float.ml:42-49,93-102` | a removed NaN behavior becomes `requires !req \|\| !assumes` instead of `!assumes`, so a call violating its `requires` gets no alarm |
| [#249](https://github.com/Harvester57/Frama-C-verification/issues/249) | `special_float_merge_assigns` | Soundness | `contract_special_float.ml:80-88` | merging the remaining behavior replaces the default `assigns` / `allocates`, dropping `assigns \nothing`; WP proves a function that writes a global |
| [#250](https://github.com/Harvester57/Frama-C-verification/issues/250) | `ulevel_invariant_residual_only` | Soundness | `unfold_loops.ml:603-609` | loop invariants are kept only on the residual loop, so establishment is checked after N iterations; Eva validates an invariant false at loop entry |
| [#251](https://github.com/Harvester57/Frama-C-verification/issues/251) | `ulevel_copy_name_capture` | Printed code | `unfold_loops.ml:87-100` | copied locals are named `vname_unfold_k` without a freshness check, so `-print -ocode` output captures a user variable of that name (6303 against 5905) |
| [#252](https://github.com/Harvester57/Frama-C-verification/issues/252) | `ulevel_goto_loop_label` | Printed code | `unfold_loops.ml:376,529-552,653-657` | a copied `goto` to the labelled loop itself has a dangling target, printed as `goto __invalid_label`; Frama-C stops with an internal error (exit 4) and the output does not compile |
| [#253](https://github.com/Harvester57/Frama-C-verification/issues/253) | `inline_requires_dropped` | Soundness | `inline.ml:113-116` | the callee `requires` becomes an unchecked statement contract, so `dv(7, 0)` with `requires d != 0` is reported fully proven by Eva and WP |

#245 has a second live trigger, a `default:` carrying a user label written first in the source. It is recorded on the issue and counted in Part D (`source_default_first_misdispatch`).

Out of scope and not filed: an Eva/WP disagreement on `n == n` for a NaN `n` under `-warn-special-float none` ([`./TCB_AUDIT.md`](./TCB_AUDIT.md), section 5).

## Reproducing Offline

```powershell
.\tools\rocq_dev.ps1 init cil-transform -Image cil-transform-rocq:local
```

The 6-gate verification runs `cd cil-transform-verified/rocq && ./verify.sh` inside `cil-transform-rocq:local`, which is built from [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), with `fval-verified/rocq` staged next to it for shim parity. Set `CT_DIFF_REPORT` to a copy of [`./diff/diff_report.json`](./diff/diff_report.json) to confirm the witnesses live.

The differential campaign runs `cd cil-transform-verified/diff && bash run_diff.sh` on the host. It drives two ephemeral offline containers, `framac-dropin-src:local` and `cil-transform-rocq:local`, with `docker create --network=none`, `docker cp`, `docker start -a` and `docker rm -f` (no bind mounts). The host QA suite is:

```powershell
pytest cil-transform-verified/tests -n 0
```
