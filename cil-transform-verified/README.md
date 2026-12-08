# `CilTransform_core`: Formally Verified Model of Frama-C CIL Lowering, Linking, Loop Unfolding and Kernel AST Transformations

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
| Proved statements | 161 (56 Theorems + 105 Lemmas), 0 `Admitted` |
| Assumption audit (every Theorem) | 50 closed; in the CompCert bridge only, 3 depend on Stdlib.Reals and 3 on Stdlib.Reals plus the CompCert `Events` parameters; 0 unexpected axioms |
| Rocq sources | 16 files, 3,779 lines (largest: [`./rocq/CtLower.v`](./rocq/CtLower.v), 427) |
| Extracted OCaml | [`./rocq/extracted/cil_transform_core_rocq.ml`](./rocq/extracted/cil_transform_core_rocq.ml) (1,781 lines) and `.mli` (558 lines); 42 `api_*` operations (32 verified + 10 `_upstream`) |
| Differential campaign ([`./diff/run_diff.sh`](./diff/run_diff.sh)) | 5/5 parts passed, offline, [`./diff/diff_report.json`](./diff/diff_report.json); 0 unexplained mismatches |
| Live defects | 11 confirmed, issues #243 to #253 |

Main theorems:

- Lowering ([`./rocq/CtLower.v`](./rocq/CtLower.v)):
  - `low_sound`, `asg_sound`: the verified lowering of an assignment whose right-hand side mixes conditionals, calls and `&&` / `||` executes in the CIL model to the C99 value. Every branch applies the pending conversion chain, including the conversion to the conditional's type. The trace of external calls is part of the result, so the calls run in the same left-to-right order as in the source, and only the evaluated operand of a short-circuit or a conditional is called.
  - `asgop_sound`, `postinc_sound`: compound assignment, and postfix increment or decrement (any step `d`, including `-1`), with the old value stored before the update. Compound assignment through a side-effecting lvalue (`a[f()] += g()`) and bit-field `+=` are covered by the Part A oracle and the Part C probes.
  - `collapse_ok_sound`: a call result is stored without its temporary only when the conversion is the identity, which excludes `_Bool` against `unsigned char`.
- Loop unfolding:
  - `unroll_sound` ([`./rocq/CtUnroll.v`](./rocq/CtUnroll.v)): `k` unrolled copies with `break` / `continue` redirected to fresh labels behave as the original loop. This covers `goto` escaping the body.
  - In [`./rocq/CtUnrollAnnot.v`](./rocq/CtUnrollAnnot.v):
    - `loopentry_sound`: `LoopEntry` is rebound in the residual loop;
    - `invariant_sound`: invariants are established at every unrolled head;
    - `copy_name_fresh`: copied names do not capture existing ones;
    - `retarget_labelled`: every `goto` keeps a target.
- Scoped objects of the lowering ([`./rocq/CtScoped.v`](./rocq/CtScoped.v)):
  - `vla_size_captured`: the size temporary of a VLA keeps the value of the size expression at the declaration, even when the body assigns the size variable;
  - `compound_literal_reinit`: a compound literal in a loop holds its initializer on every exit, through `continue`, `break`, `return` and `goto` (C99 6.5.2.5p16);
  - `stmt_expr_sound`: `x = ({ items; e })` is lowered to the items followed by `x = e`, including `goto` between the items.
- In [`./rocq/CtClone.v`](./rocq/CtClone.v):
  - `clone_sound`: a function body copied with an injective renaming of its variables runs in lockstep with the original (same outcome and trace, related memories);
  - `filter_sound`: dropping the stores to unobserved variables, when the kept code reads only observed ones, keeps the outcome, the trace and every observed variable.
- `dispatch_sound` ([`./rocq/CtSwitch.v`](./rocq/CtSwitch.v)): `-simplify-cfg` dispatch follows C99 6.8.4.2, so `default` is taken only when no `case` matches.
- `oneret_sound` ([`./rocq/CtOneret.v`](./rocq/CtOneret.v)): rewriting every `return e` into a store and a `goto` to a single return yields the original result, converted to the return type.
- In [`./rocq/CtMerge.v`](./rocq/CtMerge.v):
  - `merge_sound`: every reference of every translation unit resolves to the same value as in separate compilation, with tentative definitions and `extern`;
  - `merge_statics_isolated`: renamed statics of different units never alias;
  - `rmtmps_sound`: the kept set is closed under references from the roots.
- In [`./rocq/CtInline.v`](./rocq/CtInline.v):
  - `inline_pre_sound`: `\at(e, Pre)` in inlined code still denotes the callee entry;
  - `inline_requires_sound`: callee `requires` become assertions at the call site;
  - `inline_static_shared`, `inline_locals_fresh`: statics are shared and locals are fresh.
- `sf_fixed_sound` ([`./rocq/CtSpecialFloat.v`](./rocq/CtSpecialFloat.v)): the contract left after special-float behaviors are removed implies the original preconditions, excludes the removed cases, and keeps a frame that is no larger.
- Bridge ([`./rocq/CilTransformCompCertBridge.v`](./rocq/CilTransformCompCertBridge.v)): the theorems are stated over CompCert's `ClightBigstep.exec_stmt` and `Cop.sem_cast`:
  - `bridge_and_short_circuit` and `bridge_and_right`: lowering of `&&`;
  - `bridge_cond_tresult_cast`: the cast of a conditional;
  - `bridge_bool_cast_conv` and `bridge_bool_store_2`: `_Bool` stores;
  - `bridge_unroll_once`: one unrolled copy of a body without `break` or `continue`.

Differential parts:

Oracle rule: live Frama-C must equal the `_upstream` models, the verified models must equal the C99 ground truth (gcc and clang on the original program), and every live mismatch must be attributed to a confirmed defect.

- Part A: the C99 oracle [`./diff/c99_cil_transform_oracle.c`](./diff/c99_cil_transform_oracle.c) is generated by [`./diff/gen_c99_oracle.py`](./diff/gen_c99_oracle.py). It produces 59,674 records:
  - `?:` conversion chains: 16,000;
  - compound assignments over all integer kinds and bit-fields: 41,550;
  - postfix increments: 1,838;
  - `switch` tables: 130;
  - `_Bool` stores of call results: 156.

  The output is byte-identical under gcc and clang at `-O0` and `-O2`, clean under ASan+UBSan, and agrees with the independent Python reference.
- Part B: in [`./diff/live/`](./diff/live/), 11/11 defects reproduce live. That is 15/15 reproducer runs and 17/17 control runs. All 19/19 upstream source signatures are present.
- Part C: 60 seeded programs ([`./diff/seeded_programs.py`](./diff/seeded_programs.py), seed 42, corpus hash in the report) run under lowering, `-ulevel 1..3`, `-simplify-cfg` and `-inline-calls`. Results:
  - 4-way comparison (native gcc and clang against `frama-c -print -ocode` recompiled with gcc and clang): 390 runs agree, 30 are not applicable (inlining without callees), 0 are unexplained;
  - native builds are UBSan-clean.

  Part C also runs a probe corpus of 128 programs ([`./diff/probes/`](./diff/probes/)) through the same 4-way comparison, with `-fcommon` for the multi-file probes. The corpus covers:
  - short-circuit operators and `?:`;
  - compound assignment and bit-fields;
  - compound-literal lifetime across loops, `goto` and `switch`;
  - VLAs;
  - statement expressions and the comma operator;
  - `switch`;
  - loops and `goto` under `-ulevel`;
  - `-inline-calls`: recursion, side-effecting arguments, `static` counters, `return` in loops, `\old`;
  - single return and `rmtmps`;
  - multi-file linking: tentative definitions, `static` isolation, prototype, struct and enum merging.

  Results: 174 runs, 164 agree 4-way, and 10 are covered by named exclusions. The exclusions are inputs that Frama-C rejects (multi-dimensional, side-effecting and `typedef` VLAs, and a C99 6.9p5 multiple external definition) and printed variadic code that cannot be recompiled. None is unexplained, and none is a new defect.
- Part D: a structural probe compares live printed forms with the `_upstream` models. There are 0 unexplained cases:
  - `?:` assignments: 4,096 values and 512/512 shapes;
  - call collapse: 204/204 pairs, and all identical under `-no-collapse-call-cast`;
  - `-simplify-cfg`: 1,440/1,440 dispatches equal `api_dispatch_upstream`, and native equals `api_dispatch`;
  - `-ulevel` `LoopEntry`: 9/9;
  - special-float contracts: 216/216;
  - two-unit linking: 258/258 references, with live and `gcc -fcommon` both equal to `api_resolve_sep`.
- Part E: [`./diff/diff_probe_extracted.ml`](./diff/diff_probe_extracted.ml) runs 19,083 checks over all 42 operations against an independent Python reference, with 0 failures; 11/11 mutants of the extracted code are caught.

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
| [`./rocq/Extract.v`](./rocq/Extract.v) | `Print Assumptions` for all 56 Theorems, extraction |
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
| [#250](https://github.com/Harvester57/Frama-C-verification/issues/250) | `ulevel_invariant_residual_only` | Soundness | `unfold_loops.ml:603-609` | loop invariants are kept only on the residual loop, so establishment is checked after N iterations; Eva and WP validate an invariant false at loop entry |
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
