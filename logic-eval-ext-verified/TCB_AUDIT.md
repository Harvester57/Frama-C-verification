# Trusted Computing Base Audit: LogicEvalExt_core

This file lists what the guarantees of [`./README.md`](./README.md) rest on, what the stage covers, and where its model departs from Frama-C `34.0~beta` Eva.

---

## Scope

| Upstream part | Covered by | Not covered |
| :--- | :--- | :--- |
| eval_terms.ml: `\is_finite`, `\is_infinite`, `\is_NaN`, `\is_plus_infinity`, `\is_minus_infinity` (2743-2751) and their reductions (2165-2201) | [`./rocq/FloatReal.v`](./rocq/FloatReal.v), Part 1, on `FvalVerified` | `\round_float`, `\round_double` (evaluated to Unknown upstream), long double |
| eval_terms.ml: real constants, real arithmetic, `\abs`, `\min`, `\max`, relations | [`./rocq/FloatReal.v`](./rocq/FloatReal.v), Part 2 | multiplication of two non-constant reals, transcendental functions, `\pi`, `\e` |
| eval_terms.ml: `eval_quantifier_extremum` (1640-1680) | [`./rocq/FloatReal.v`](./rocq/FloatReal.v), Part 3 | `\sum`, `\product`, `\numof` |
| eval_terms.ml: `\freeable` (2716-2718), `\allocable`, `\fresh`, `\initialized`, `\dangling` and their reductions (2350-2370) | [`./rocq/Lifetime.v`](./rocq/Lifetime.v) | negative reductions on aggregates (covered by `logic-eval-verified`), weak and garbled-mix bases |
| eval_op.ml: `find_offsm_under` (206-232), `wrap_size_t` | [`./rocq/EvalOpUnder.v`](./rocq/EvalOpUnder.v) | `reinterpret`, `do_promotion`, `backward_comp_left_from_type` |
| eval_terms.ml: labels; eval_annots.ml and transfer_logic.ml: loop invariants, loop assigns | [`./rocq/Labels.v`](./rocq/Labels.v) | loop variants, `terminates`, `exits` |
| active_behaviors.ml, transfer_logic.ml, transfer_specification.ml, logic_inout.ml (`check_from`), library_functions.ml (`returned_value`) | [`./rocq/SpecExt.v`](./rocq/SpecExt.v) | the cvalue `logic_assign` of `\from` contents beyond the value of `\result`, `allocates` |
| eval_terms.ml: backward reduction by relations between float or real terms (`Fval.backward_comp_left_true/false` on reals) | not modeled here; the float case is verified in `fval-verified` | the real-typed reduction path of `reduce_by_relation` |
| eval_terms.ml: user logic functions and predicates, tsets and ranges | not modeled here; the hunt ran user predicates with label parameters (no defect) | both |
| library_functions.ml and transfer_specification.ml: volatile, recursive and variadic fallback | not modeled here; the hunt ran recursive calls without `assigns` (user error) and missing `assigns` (generated `\nothing` with a warning) | volatile results, variadic calls |
| CompCert `Floats`, `Memory`, `ClightBigstep` | [`./rocq/LogicExtCompCertBridge.v`](./rocq/LogicExtCompCertBridge.v) | a link between an Eva state and a CompCert memory |

---

## Trusted Base

- **Rocq `9.2.0` kernel and extraction.** Every theorem is checked by the kernel; the 84 theorems are each printed by `Print Assumptions` and audited by gate 3 of [`./rocq/verify.sh`](./rocq/verify.sh). 81 are closed under the global context. The 3 Clight theorems use the `Stdlib.Reals` axioms (`ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`, as reached through CompCert) and the CompCert parameters `Events.external_functions_sem` and `Events.inline_assembly_sem`.
- **Upstream libraries.** `coq-flocq.4.2.2` and `coq-compcert.3.18` from opam, read-only; no CompCert or Flocq definition is mirrored.
- **Sibling theories.** `IvalVerified` (intervals with congruence, `add`, `join`, `mem`) and `FvalVerified` (float intervals, classification, backward reductions), used read-only; their own trusted base is in [`../ival-verified/README.md`](../ival-verified/README.md) and [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md).
- **Shims.** `zarith_shim.ml`, `float_shim.ml` and `float_shim_stubs.c` are byte-identical to those of `fval-verified` (gate 1) and carry their audit. Gate 4 rejects `Obj.magic`, `assert false`, `==` and mutable state in the extracted OCaml, and requires the fresh extraction to equal the committed one.
- **Transcriptions of upstream.** `freeable_upstream`, `extremum_upstream`, `under_upstream`, `check_from_upstream`, `use_spec_post_upstream`, `per_behavior_status_upstream` and `for_behavior_annot_upstream` are hand transcriptions of the cited upstream lines. Their faithfulness is not proved: it rests on the reading of the code and on the live reproducers of Part B of [`./diff/run_diff.sh`](./diff/run_diff.sh), each with a control.
- **Differential harness.** [`./diff/diff_runner.py`](./diff/diff_runner.py) and [`./diff/diff_probe.ml`](./diff/diff_probe.ml) are test code; a bug in them can hide a defect but cannot make a theorem false.

---

## Modeling Caveats

- **Statuses.** A status is sound for a set of concrete states when `True` is only given if the predicate holds in all of them and `False` only if it fails in all of them. The kernel consolidation of statuses is modeled only to the extent of [`./rocq/ExtCommon.v`](./rocq/ExtCommon.v): a status with hypotheses is `Valid` only if every hypothesis is.
- **Reals are rationals.** ACSL reals are modeled by `Q`, which is exact for the real value of every finite float and for every constant of the reproducers. Irrational reals are outside the model. The real value of a float is defined for finite floats only; infinities and NaN have none.
- **Float intervals.** The classification predicates use the `FvalVerified` representation of double and single intervals and its IEEE order; the real abstraction of Eva (a double interval rounded outward, `Fval.Real`) is not modeled, the real model uses rational bounds instead.
- **Extremum.** The model of the body is an arithmetic expression on the bound integer. The topified integer value that `Cvalue_forward.forward_binop_float` returns on bottom is one constructor (`NTop`); the crash of `Ival.project_float` is the result `None`.
- **Lifetime.** A base has a kind and a lifetime; an abstract state knows for each base whether it may be alive and whether it may be dead, and the set of allocated bases. `Base.null`, `free(NULL)` and automatically deallocated bases (`is_automatically_deallocated`) are not modeled.
- **Bytes.** `\initialized` and `\dangling` work at byte granularity on the three flags of `V_Or_Uninitialized`; a bit-field or union member is read through its bytes.
- **Under-approximation.** The offsetmap is a list of bindings with a singleton value, a value size and an offset; values that are not singletons are not added upstream and are not modeled.
- **Labels.** Terms are integer cells read at a label; pointer terms under labels are covered by `logic-eval-verified`. Loops are modeled by an abstract iteration relation; termination and loop variants are not.
- **Specifications.** Behavior clauses are modeled by the statuses of the `assumes` and of the clause; the imprecision of the reduction by an `assumes` is represented by evaluating the clause in a superset of the states where the `assumes` holds. `\from` dependencies are lists of locations; the value of `\result` is a flag "may be an integer" and a list of bases.
- **CompCert bridge.** The bridge relates the model to CompCert floats, blocks and Clight executions one notion at a time; it does not relate an Eva state to a CompCert memory, and its loop and call theorems hold for any invariant or callee property supplied by the user.
