# acsl-typing-verified: `AcslTyping_core` (Stage 40)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Logic types and C types with unification, arithmetic promotion, cast elaboration and conversion rules given as functions on types; integer terms and predicates with an evaluator and constructor functions for predicates. Further functions cover constant folding, literal coercion, behaviour merging, checks on inductive definitions, name lookup and label checks.
>
> **Central types:** `ctype` (inductive type, `8` constructors, [`AcslTypes.v`](./rocq/AcslTypes.v)); `ltype` (inductive type, `8` constructors, [`AcslTypes.v`](./rocq/AcslTypes.v)); `term` (inductive type, `4` constructors, [`AcslLogicConst.v`](./rocq/AcslLogicConst.v)); `pred` (inductive type, `13` constructors, [`AcslLogicConst.v`](./rocq/AcslLogicConst.v)).
>
> **Limits of the model:**
>
> - No function takes an annotation syntax tree and returns a typed term; typing rules are separate functions from types to types. (`api_arith_binop_type` in [`AcslTypingApi.v`](./rocq/AcslTypingApi.v))
> - Terms are integer constants, variables, negation and binary arithmetic; memory access, pointers, labels, function application and real-valued terms are not constructors. (`term` in [`AcslLogicConst.v`](./rocq/AcslLogicConst.v))
> - C types have no struct, union or named-type constructor. (`ctype` in [`AcslTypes.v`](./rocq/AcslTypes.v))
> - Integer kind sizes are fixed constants for one machine description. (`ik_bits` in [`AcslTypes.v`](./rocq/AcslTypes.v))
>
> **Operations:** `44` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `13` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `4` class A1, `5` class B, `35` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `1` of the operations that analyses call received the same arguments in every counted call. Analyses also call `6` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-19`. The differential script passed on `2026-12-19` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

This stage formally models, and proves in Rocq 9.2 against CompCert 3.18 and
Flocq 4.2.2, the Frama-C kernel ACSL typechecker and its logic elaboration
core. That is the code that turns ACSL annotations into the `term` and
`predicate` trees read by WP, Eva, RTE and E-ACSL:

- `src/kernel/services/ast_queries/logic_typing.ml` (4,941 lines)
- `src/kernel/services/ast_queries/logic_utils.ml` (2,825 lines)
- `src/kernel/services/ast_queries/logic_const.ml` (431 lines)
- `src/kernel/services/ast_queries/logic_env.ml` (410 lines)
- `src/kernel/internals/typing/logic_builtin.ml` (343 lines)

The upstream reference is Frama-C 35.0~~dev (Bromine), git 438c6df4c2, in the
Docker image `framac-dropin-src:local`.

The model covers:

- implicit coercions of C integers to `integer` and of C floats to `real`;
- real literals (`0.1` vs `0.1f`);
- the modular logic casts (`_Bool` included);
- arithmetic promotion and pointer subtraction;
- polymorphic type unification with occurs check;
- the strict-positivity check of `inductive` definitions;
- name lookup, `\let` elimination and labels;
- the predicate smart constructors of `Logic_const`;
- integer constant folding;
- the merge of function contracts;
- structural equality (`is_same_term` / `is_same_predicate`) and the
  translation `expr_to_term`.

The extracted OCaml model runs side by side with the live kernel in a
five-part differential suite.

## Results

- **Proofs:** 109 Theorems and 53 Lemmas, with 0 `Admitted` and 0 custom
  axioms. 103 theorems are closed; 6 use only the Stdlib.Reals axioms that
  CompCert's float parsing and Flocq's `B2R` bring in (see
  [TCB_AUDIT.md](./TCB_AUDIT.md)).
- **Extraction:** 47 operations, 39 verified and 8 `_upstream` faithful models
  of the defective upstream functions.
- **Defects:** 7 confirmed live defects, all filed on GitHub
  (#236-#242), including 3 soundness defects in which WP proves a false
  property.
- **Differential suite:** 5 / 5 parts passed: 7 / 7 defects reproduced live with controls; 40 seeded programs with the model equal to C on 40 / 40 and 0 unexplained live disagreements; 1,116 live kernel calls in Part D matching the `_upstream` models; 104,862 extracted sweep checks with 0 refutations of verified operations; 47 / 47 exported operations covered and 10 / 10 mutants caught.

## Rocq development

| File | Upstream counterpart | Main results |
| --- | --- | --- |
| [AcslTypes.v](./rocq/AcslTypes.v) | `Cil_types` integer kinds, `logic_type` | `wrap_in_range`, `wrap_id`, `wrap_congr` |
| [AcslUnify.v](./rocq/AcslUnify.v) | reference unifier for `partial_unif` / `instantiate_app` | `unify_sound`, `occurs_no_unifier`, `set_of_self_not_instance` |
| [AcslLogicConst.v](./rocq/AcslLogicConst.v) | `logic_const.ml` smart constructors | `pand_sound` ... `pexists_sound`, `peval_sound`, `pxor_sound` |
| [AcslFold.v](./rocq/AcslFold.v) | `Logic_utils.constFoldTermToInt` | `fold_sound`, `upstream_agrees_nonneg` |
| [AcslCoerce.v](./rocq/AcslCoerce.v) | `Logic_utils.numeric_coerce`, `constant_to_lconstant`, `parse_float` | `numeric_coerce_preserves`, `numeric_coerce_refines_upstream` |
| [AcslSpec.v](./rocq/AcslSpec.v) | `is_same_behavior`, `merge_behaviors`, `merge_allocation` | `merge_complete` |
| [AcslInductive.v](./rocq/AcslInductive.v) | `check_horn_clause_*` (positivity) | `check_def_monotone`, `lfp_fixpoint`, `check_def_has_lfp` |
| [AcslTyping.v](./rocq/AcslTyping.v) | `implicit_conversion`, promotions, `mk_cast_conf`, `Bsub` | `implicit_ok_preserves`, `promoted_add_exact`, `cast_bool_is_ne_zero`, `type_ptr_sub_compatible` |
| [AcslScope.v](./rocq/AcslScope.v) | `PLvar` lookup, `Lenv` labels, `old_val` | `lookup_innermost`, `let_elim`, `formal_post_reads_pre` |
| [AcslSame.v](./rocq/AcslSame.v) | `is_same_term`, `is_same_predicate`, `expr_to_term` | `is_same_pred_sound`, `is_same_cterm_sound`, `expr_to_term_correct` |
| [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | the 7 defective functions | 7 refute / fixed pairs and 1 design pair |
| [AcslTypingApi.v](./rocq/AcslTypingApi.v) | extracted interface | 10 `api_*_spec` theorems |
| [AcslCompCertBridge.v](./rocq/AcslCompCertBridge.v) | CompCert `Integers`, `Floats`, `Cop`; Flocq `Binary` | `bridge_wrap_*`, `bridge_cast_bool`, `bridge_mods_rem`, `bridge_add_wraps`, `bridge_q_of_binary_exact`, `bridge_literal_01_inexact` |

## Confirmed defects

| Defect | Issue | Failure class |
| --- | --- | --- |
| `bug_numeric_coerce_inexact_literal` | #236 | Soundness: `numeric_coerce` strips `(double)0.1` to the exact real `0.1`, so WP proves a reachable division by zero |
| `bug_pxor_true` | #237 | Soundness: `Logic_const.pxor` simplifies `\true ^^ q` to `\true`; WP proves false assertions and Eva cuts reachable code |
| `bug_constfold_div_mod_euclid` | #238 | Precision and crash: Euclidean `/` and `%` folding (`-7/2` gives -4) and an uncaught `Division_by_zero` (Eva `loop unroll`) |
| `bug_same_behavior_allocation` | #239 | A `frees` / `allocates` clause is silently dropped when contracts are merged |
| `bug_numeric_coerce_bool_cast` | #240 | Soundness: the logic cast `(_Bool)2` is erased, and WP proves `(_Bool)2 == 2` |
| `bug_inductive_positivity_ite_xor` | #241 | The positivity check accepts non-positive inductive definitions (if conditions, xor operands, conclusion-level if) |
| `bug_ptr_minus_incompatible` | #242 | `p - q` is typed for incompatible pointee types, with a silent cast |

Each defect has a live reproducer and a control in [diff/live/](./diff/live/),
and a `refute_buggy_*` / `fixed_*_satisfies_spec` pair in
[NegativeWitnesses.v](./rocq/NegativeWitnesses.v).

The question of whether an unsound inductive can let WP prove `\false` was
probed live; the answer is no. The kernel accepts the non-positive
definitions of #241, but Why3 rejects the conclusion-level form ("Ill-formed
inductive declaration"), and native Alt-Ergo cannot derive `\false`: Qed
simplifies the case and WP's inversion axiom drops the recursive premise.

## Running

The Rocq gates run in an offline container built from
[docker/Dockerfile.rocq](./docker/Dockerfile.rocq). Do not use bind mounts.

```sh
docker build -t acsl-typing-rocq:local -f acsl-typing-verified/docker/Dockerfile.rocq acsl-typing-verified/docker
docker create --network=none --name acsl-verify acsl-typing-rocq:local sleep 3600
docker start acsl-verify
docker exec acsl-verify mkdir -p /tmp/in/acsl-typing-verified /tmp/in/fval-verified/rocq
docker cp acsl-typing-verified/rocq acsl-verify:/tmp/in/acsl-typing-verified/
docker cp acsl-typing-verified/diff acsl-verify:/tmp/in/acsl-typing-verified/
docker cp fval-verified/rocq/zarith_shim.ml acsl-verify:/tmp/in/fval-verified/rocq/
docker exec acsl-verify bash -c 'cp -r /tmp/in /tmp/w && cd /tmp/w/acsl-typing-verified/rocq && bash verify.sh'
docker rm -f acsl-verify
```

The differential suite runs in `framac-dropin-src:local` in the same way, with
`bash acsl-typing-verified/diff/run_diff.sh`.

The host QA checks are:

```sh
python -m pytest acsl-typing-verified/tests -n 0
python -m ruff check acsl-typing-verified
python -m ruff format --check acsl-typing-verified
python -m mypy acsl-typing-verified/tests
```

## Differential suite

[run_diff.sh](./diff/run_diff.sh) runs offline in `framac-dropin-src:local`
and writes [diff_report.json](./diff/diff_report.json).

- **Part A (C99 oracle).** [c99_acsl_oracle.c](./diff/c99_acsl_oracle.c)
  prints 4,157 lines: truncated `/` and `%`, `_Bool` conversions, modular
  casts, xor tables, and double literal comparisons and bit patterns. The
  output is byte-identical under gcc and clang at -O0 and -O2, and the gcc
  ASan / UBSan run is clean.
- **Part B (live defects).** All 7 reproducers and their controls in
  [live/manifest.json](./diff/live/manifest.json) behave as expected. The C
  execution witnesses pass under gcc ASan / UBSan and clang -O2.
- **Part C (seeded programs).** 40 programs from
  [seeded_programs.py](./diff/seeded_programs.py), seed 42. The model agrees
  with C execution on 40 / 40. Live WP proves 10 false assertions, all
  explained by #237 (6) and #240 (4): the `-print` output shows the rewrite,
  and swapping in the `_upstream` model op reproduces the live verdict.
  There are 0 unexplained disagreements.
- **Part D (live kernel probe).**
  [diff_probe_upstream.ml](./diff/diff_probe_upstream.ml) calls the live
  functions. On every case the live result equals the `_upstream` model, and
  the verified model differs exactly on the defect inputs.

  | Live functions | Cases | Defect inputs |
  | --- | --- | --- |
  | `Logic_const` connectives | 155 | 6 |
  | `constFoldTermToInt` | 850 | 182 (143 Euclidean results, 39 `Division_by_zero` crashes) |
  | `numeric_coerce` | 100 | 13 |
  | `is_same_behavior` | 11 | 6 |
- **Part E (extracted harness).**
  [diff_probe_extracted.ml](./diff/diff_probe_extracted.ml) replays the
  oracle with 0 disagreements. It also runs:
  - the 8 model witnesses;
  - 33 seeded sweeps (104,862 checks), with 0 refutations of verified
    operations;
  - coverage of all 47 exported operations;
  - 10 / 10 mutants caught.

## Limits

The modeling caveats are listed in [TCB_AUDIT.md](./TCB_AUDIT.md), and the
plan and its deviations in
[../docs/PLAN_ACSL_TYPING_VERIFIED.md](../docs/PLAN_ACSL_TYPING_VERIFIED.md).
