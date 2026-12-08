# Verification Plan: `AcslTyping_core` (`acsl-typing-verified/`)

## 1. Objective

The goal is to formally model, and prove sound, the Frama-C kernel ACSL
typechecker and its logic elaboration core on unified Track B:

- Rocq 9.2.0
- Flocq 4.2.2
- CompCert 3.18
- OCaml 5.5.2
- Zarith 1.14

The model is then extracted to pure OCaml and used in a live differential and
bug-hunting campaign against Frama-C 35.0~~dev (Bromine), git 438c6df4c2, image
`framac-dropin-src:local`.

The targets (8,950 lines) are:

- `src/kernel/services/ast_queries/logic_typing.ml`
- `src/kernel/services/ast_queries/logic_utils.ml`
- `src/kernel/services/ast_queries/logic_const.ml`
- `src/kernel/services/ast_queries/logic_env.ml`
- `src/kernel/internals/typing/logic_builtin.ml`

Every confirmed defect gets:

- a GitHub issue;
- a live reproducer and a control in
  [diff/live/](../acsl-typing-verified/diff/live/);
- a `refute_buggy_*` / `fixed_*_satisfies_spec` pair in
  [NegativeWitnesses.v](../acsl-typing-verified/rocq/NegativeWitnesses.v).

Nothing is filed upstream on GitLab without the owner's go-ahead.

## 2. Module Decomposition

| Module | Upstream counterpart | Main results |
| --- | --- | --- |
| `AcslTypes.v` | integer kinds, ranges, `logic_type` | `wrap_in_range`, `wrap_id`, `wrap_congr` |
| `AcslUnify.v` | reference unifier for `partial_unif` / `instantiate_app` | `unify_sound`, `occurs_no_unifier` |
| `AcslLogicConst.v` | `Logic_const.p*` smart constructors | `*_sound`, `peval_sound`, `pxor_sound` |
| `AcslFold.v` | `Logic_utils.constFold*ToInt` | `fold_sound` |
| `AcslCoerce.v` | `numeric_coerce`, `constant_to_lconstant`, `parse_float` | `numeric_coerce_preserves` |
| `AcslSpec.v` | `is_same_behavior`, `merge_behaviors`, `merge_allocation` | `merge_complete` |
| `AcslInductive.v` | `check_horn_clause_*` | `check_def_monotone`, `check_def_has_lfp` |
| `AcslTyping.v` | `implicit_conversion`, promotions, `mk_cast_conf`, `Bsub` typing | `implicit_ok_preserves`, `type_ptr_sub_compatible` |
| `AcslSame.v` | `is_same_term`, `is_same_predicate`, `expr_to_term` | `is_same_pred_sound`, `is_same_cterm_sound`, `expr_to_term_correct` |
| `AcslScope.v` | `PLvar` lookup, `Lenv`, `old_val` | `lookup_innermost`, `let_elim`, `formal_post_reads_pre` |
| `NegativeWitnesses.v` | the 7 defective functions | 7 bug pairs, 1 design pair |
| `AcslTypingApi.v` | extracted API (47 operations) | 10 `api_*_spec` theorems |
| `AcslCompCertBridge.v` | CompCert `Integers`, `Floats`, `Cop`; Flocq `Binary` | `bridge_wrap_*`, `bridge_cast_bool`, `bridge_mods_rem`, `bridge_q_of_binary_exact` |

## 3. Live Defects Refuted and Reproduced

| Defect | GitHub issue | Failure class |
| --- | --- | --- |
| `bug_numeric_coerce_inexact_literal` | #236 | Soundness: `(double)0.1` is stripped to the exact real 1/10, so WP proves a reachable division by zero |
| `bug_pxor_true` | #237 | Soundness: `pxor(\true, q)` is `\true` instead of `!q` |
| `bug_constfold_div_mod_euclid` | #238 | Precision and crash: Euclidean `/` and `%` folding; `Division_by_zero` |
| `bug_same_behavior_allocation` | #239 | A `frees` / `allocates` clause is silently dropped on contract merge |
| `bug_numeric_coerce_bool_cast` | #240 | Soundness: `(_Bool)2` is erased to `2` |
| `bug_inductive_positivity_ite_xor` | #241 | Non-positive inductive definitions are accepted |
| `bug_ptr_minus_incompatible` | #242 | `p - q` is typed for incompatible pointee types |

Candidates examined and not filed:

- **Implicit `int -> unsigned long` conversions accepted by the size rule**
  (`implicit_int_sign`, class `design`). The elaborated term carries the cast.
- **Non-terminating recursive logic functions.** ACSL leaves the
  well-foundedness of recursive definitions to the user, and WP does not
  derive `\false` from them.
- **Name-based `is_same_var`.** Rejected after probing: CIL renames clashing
  variables first.
- **`merge_assigns` / `merge_allocation` unions.** Documented by a kernel
  warning.
- **Label checks.** 15 combinations were probed live with `frama-c -print`,
  and all are correct. `\old` and `Post` are rejected in requires and in
  asserts, and `\old` in loop invariants. `Here` is rejected in global
  lemmas, `LoopEntry` in function contracts, and `\result` in void
  functions. `Pre`, `Here` and `Init` are accepted in requires, `\old` and
  `Post` in ensures and assigns, `LoopEntry` in loop invariants and asserts
  inside a loop, and `Init` in lemmas. `AcslScope.label_ok` agrees with
  these 15 cells; its other cells follow `Lenv` by reading, and loop
  context is not modeled.
- **Integer semantics, char literals and `\let` / quantifier shadowing.** All
  correct live.
- **`Cil.truncateInteger64 IBool`.** `(_Bool)2` is folded to 2 by
  `constFoldCastToInt`. Out of scope, since the root cause is in `cil.ml`.
- **Roots of #236 and #240.** The filed root causes are in `logic_utils.ml`:
  `constant_to_lconstant` keeps the unsuffixed literal text, and
  `numeric_coerce` relies on `Cil.isExactFloat` / `Cil.fitsInInt` guards
  that do not imply value preservation.
- **No occurs check in `partial_unif`** (logic_typing.ml 1663-1752).
  Unprobed; `AcslUnify.v` specifies a reference unifier instead.
- **`is_same_term` / `expr_to_term`.** S2 found no issue (casts are kept,
  and real constants compare their literal). Both are proved sound on the
  model in `AcslSame.v`.

## 4. Verification Gates

[verify.sh](../acsl-typing-verified/rocq/verify.sh) runs in an offline
`acsl-typing-rocq:local` container and writes
[rocq_report.json](../acsl-typing-verified/rocq/rocq_report.json):

1. Source hygiene: no proof holes, ASCII and LF only, files of at most 1,500
   lines, no solver caches, and a Zarith shim byte-identical to
   `fval-verified`.
2. A clean `dune build -j 4`.
3. A `Print Assumptions` audit of every Theorem, with a class ceiling per
   file.
4. Extraction hygiene: byte-identical to the committed extraction, with no
   `Obj.magic`, `assert false`, `==`, mutable state, `Rdefinitions` or
   `Classical`.
5. OCaml compilation, a 47-operation signature check and smoke tests.
6. The negative-witness catalogue, matched against
   [diff_report.json](../acsl-typing-verified/diff/diff_report.json).

[run_diff.sh](../acsl-typing-verified/diff/run_diff.sh) runs Parts A-E in an
offline `framac-dropin-src:local` container.

## 5. Shipped Results and Plan Deviations

- **Proofs.** 107 Theorems and 48 Lemmas (3,656 lines of Rocq). 101 theorems
  are closed and 6 are Stdlib.Reals-only. There are 0 `Admitted` and 0 custom
  axioms.
- **Extraction.** 47 operations: 39 verified and 8 `_upstream`.
- **Differential suite.** 5 / 5 parts passed: 7 / 7 defects reproduced live with controls; 40 seeded programs with the model equal to C on 40 / 40 and 0 unexplained live disagreements; 1,116 live kernel calls in Part D matching the `_upstream` models; 108,834 extracted sweep checks with 0 refutations of verified operations; 47 / 47 exported operations covered and 10 / 10 mutants caught.
- **Deviations.**
  - No float shim is used. CompCert's `Float.from_parsed` is extracted over
    Zarith.
  - `AcslCoerce.v`, `AcslSame.v` and `NegativeWitnesses.v` therefore carry
    the `reals` class, through the proof terms of `Float.from_parsed`.
  - Inductive definitions are modeled for one unary predicate.
  - The `logic_builtin.ml` signature table is not modeled beyond the types of
    arithmetic operators.
- **Integration.** Root `README.md`, `pyproject.toml`,
  `docs/DEFECT_CATALOG.md` and `docs/TCB_AND_BRIDGES.md` are left for the
  integration on `main`.
