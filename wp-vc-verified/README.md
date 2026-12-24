# wp-vc-verified: `WpVc_core` (Stage 38)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A weakest-precondition function over a structured statement language (assignment, store, conditional, annotated loop, break, continue, return, assertion, label, switch, contract call) producing predicates with labels and memory-state transformers, over a memory that maps a base variable and an offset to an integer. Sequents over integer formulas with simplifier functions and tactic functions that return lists of sequents.
>
> **Central types:** `stmt` (inductive type, `13` constructors, [`WpVcTypes.v`](./rocq/WpVcTypes.v)); `pred` (inductive type, `16` constructors, [`WpVcTypes.v`](./rocq/WpVcTypes.v)); `mem` (definition, [`WpVcTypes.v`](./rocq/WpVcTypes.v)); `sequent` (record, `2` fields, [`WpConditions.v`](./rocq/WpConditions.v)).
>
> **Limits of the model:**
>
> - Memory maps a base variable and an integer offset to an unbounded integer; machine integer ranges, pointer values and floating-point values are not modelled. (`mem` in [`WpVcTypes.v`](./rocq/WpVcTypes.v))
> - Expressions are constants, variables, indexed reads of a named base, binary operators, negation and logical not; address-of, dereference, casts and field access are not constructors. (`expr` in [`WpVcTypes.v`](./rocq/WpVcTypes.v))
> - The calculus recurses on structured statements; there is no control-flow graph type and no goto statement. (`wp` in [`WpCfgCalculus.v`](./rocq/WpCfgCalculus.v))
> - Assigns locations have constant offsets: one cell, a closed range of cells, or every cell of a base. (`aloc` in [`WpVcTypes.v`](./rocq/WpVcTypes.v))
>
> **Operations:** `52` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `13` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `11` class A1, `2` class B, `39` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `5` of the operations that analyses call received the same arguments in every counted call. Analyses also call `3` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Formal model, soundness proofs and differential validation of four layers of
the Frama-C WP plug-in, against Frama-C 35.0~~dev (Bromine), git 438c6df4c2,
in the offline image `framac-dropin-src:local` (`framac-analysis:latest` is not
available on this host).

The covered upstream layers are:

1. **CFG WP calculus** (`cfgCalculus.ml`, `cfgWP.ml`, `cfgInfos.ml`,
   `StmtSemantics.ml`): weakest preconditions over assignments, stores,
   conditionals, loops with invariants, `loop assigns` and variants, `break` /
   `continue` / `return`, assertions, C labels, `switch`, and contract-based
   calls with `requires` / `assigns` / `ensures`.
2. **Label normalization and logic compilation** (`normAtLabels.ml`,
   `LogicCompiler.ml`, `LogicAssigns.ml`): `\at` normalization (`Old`,
   `LoopEntry`, `LoopCurrent`, `Post`), formals in postconditions, and
   compilation of `assigns` clauses into frames.
3. **Sequent simplifiers** (`Conditions.ml`, `Letify.ml`, `Cleaning.ml`,
   `Filtering.ml`, `Splitter.ml`).
4. **Tacticals** (`TacSplit`, `TacNormalForm` / `WpTac`, `TacRange`,
   `TacInduction`, `TacRewrite`, `TacShift`, `TacModMask`, `TacOverflow`,
   `TacCongruence`, `TacCompute`, `TacHavoc`, `TacFilter`, `TacLemma`, cut and
   clear).

Stack: Track B (Rocq 9.2.0, Flocq 4.2.2, CompCert 3.18, OCaml 5.5.2,
zarith 1.14). The image is built from [docker/Dockerfile.rocq](./docker/Dockerfile.rocq),
whose `RUN` layers are identical to the other Track B domains. The Zarith shim
[rocq/zarith_shim.ml](./rocq/zarith_shim.ml) is byte-identical to the one in
`fval-verified/rocq/`. No float shim is needed, because no float is extracted.

## Results

| Item | Value |
| --- | --- |
| Rocq files | 10 (4,640 LoC; none over 1,500 lines; 0 build warnings) |
| Theorems / Lemmas | 81 / 110 (191 proved statements) |
| `Print Assumptions` | 81 / 81 theorems audited: 76 closed, 4 Stdlib.Reals-only and 1 with CompCert `Events` parameters (all 5 in the CompCert bridge) |
| `Admitted` / custom axioms | 0 / 0 |
| Extracted API | 65 `api_*` values (52 verified + 13 `_upstream`) in `wp_vc_core_rocq.ml` (2,524 lines) |
| Live defects | 12, all reproduced live, each with a GitHub issue and a refute/fixed theorem pair |
| Differential suite | 5 / 5 parts passed; 36,360 seeded runs; 82,592 non-vacuous extracted sweep checks + 6 / 6 API checks; 7 / 7 mutants caught |

These numbers come from [rocq/rocq_report.json](./rocq/rocq_report.json)
(`verify.sh`, 6 gates) and [diff/diff_report.json](./diff/diff_report.json)
(`run_diff.sh`, 5 parts).

## Rocq development

| File | Content |
| --- | --- |
| [WpVcTypes.v](./rocq/WpVcTypes.v) | Memory, expressions with C99 truncated `/` and `%`, labels, terms and predicates with WP memory-state transformers (`PLet`, `PBind`, `PHavoc`, `PSnap`, `PSetRes`, `PForallRes`), `psat`, statements and contracts |
| [WpSem.v](./rocq/WpSem.v) | Big-step semantics `exec` / `exec_loop` / `exec_cases` (ClightBigstep style), with outcomes `Normal`, `Break`, `Continue`, `Return` and `Fail`, and dynamic checks of assertions, invariants and variants |
| [WpLabelsLogic.v](./rocq/WpLabelsLogic.v) | `\at` relabeling and normalization (`prelabel_sound`, `norm_at_sound`, `norm_post_snap_sound`), flattening (`tflat_sound`), formals in posts (`tformals_sound`), assigns compilation (`compile_asg_sound`, `assigns_complete_sound`) |
| [WpCfgCalculus.v](./rocq/WpCfgCalculus.v) | `wp` / `wp_cases` and the function VC `fvc`; `wp_sound_mut`, `wp_sound`, `wp_sound_function` |
| [WpConditions.v](./rocq/WpConditions.v) | Sequents (`Have`, `When`, `Core`, `Init`, `Type`, `Branch`, `Either`), decidability on the quantifier-free fragment, `letify_sound`, `simp_sound`, `clean_sound`, `filter_sound`, `split_goal_sound`, `split_branch_sound` |
| [WpTacticals.v](./rocq/WpTacticals.v) | 16 tacticals with `tactical_sound` theorems, plus the `_upstream` versions of the defective ones |
| [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | `WITNESS` catalog with `refute_buggy_*` / `fixed_*_satisfies_spec` pairs for the 12 defects, and one rejected candidate |
| [WpVcApi.v](./rocq/WpVcApi.v) | The extracted API, the sequent checker `seq_holds` (`seq_holds_spec`), the VC decision procedure `pdec` / `vc_at` (`pdec_spec`, `vc_at_spec`) |
| [WpVcCompCertBridge.v](./rocq/WpVcCompCertBridge.v) | Bridge to upstream CompCert 3.18: `Int.divs` / `Int.mods` / `Cop.sem_div` / `Cop.sem_mod`, universal 32-bit `Int.repr` and 8-bit `Int.sign_ext 8` / `Int.zero_ext 8` wrap, `ClightBigstep.exec_stmt` worked examples for #219 and #221 |
| [Extract.v](./rocq/Extract.v) | One `Print Assumptions` per Theorem, Zarith extraction directives, extraction of the 65 operations |

The main soundness result is `wp_sound_function`. Take an environment whose
function contracts are verified (`fenv_ok`, a Section hypothesis). If a body
runs from an entry state that satisfies `requires`, then:

- it does not fail;
- it writes only its `assigns` locations and formals;
- every returned value satisfies `ensures`, with `\old` read at entry.

## Confirmed defects

All 12 defects were reproduced on live Frama-C. Each one has a GitHub issue
(labels `bug`, `upstream-pending`, plus `soundness` where it applies) and a
`refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` pair in
`NegativeWitnesses.v`. Nothing has been filed upstream.

| Defect | Issue | Class | Upstream location |
| --- | --- | --- | --- |
| `bug_guarded_assigns_havoc` | [#219](https://github.com/Harvester57/Frama-C-verification/issues/219) | soundness | `cfgCalculus.ml:153-160`, `:292`, `:359` |
| `bug_indirect_call_dead_exit` | [#220](https://github.com/Harvester57/Frama-C-verification/issues/220) | soundness | `cfgInfos.ml:494-502`, `:142-165` |
| `bug_switch_case_int64_crash` | [#221](https://github.com/Harvester57/Frama-C-verification/issues/221) | crash | `cfgWP.ml:925-931` |
| `bug_filter_branch_condition` | [#227](https://github.com/Harvester57/Frama-C-verification/issues/227) | soundness | `Filtering.ml:315-325`, `Conditions.ml:702` |
| `bug_rec_logic_label_permutation` | [#228](https://github.com/Harvester57/Frama-C-verification/issues/228) | crash | `LogicCompiler.ml:610-626` |
| `bug_tac_overflow_lower` | [#229](https://github.com/Harvester57/Frama-C-verification/issues/229) | soundness | `TacOverflow.ml:30-41` |
| `bug_tac_congruence_div` | [#230](https://github.com/Harvester57/Frama-C-verification/issues/230) | soundness | `TacCongruence.ml:72-124` |
| `bug_tac_compute_if_split` | [#231](https://github.com/Harvester57/Frama-C-verification/issues/231) | soundness | `TacCompute.ml:22`, `:42-47` |
| `bug_tac_split_xor` | [#232](https://github.com/Harvester57/Frama-C-verification/issues/232) | soundness | `TacSplit.ml:277-278` |
| `bug_tac_cnf_xor` | [#233](https://github.com/Harvester57/Frama-C-verification/issues/233) | soundness | `WpTac.ml:109` |
| `bug_tac_separated_empty` | [#234](https://github.com/Harvester57/Frama-C-verification/issues/234) | soundness | `TacHavoc.ml:60-76` |
| `bug_tac_lemma_circular` | [#235](https://github.com/Harvester57/Frama-C-verification/issues/235) | soundness | `TacLemma.ml:71` |

The rejected candidate `norm_here_nested` (`class=cand`) is a normalization of
`Post` to `Here` under a nested `\at`. It is unsound on the model, but the live
probe shows that WP keeps `Post` absolute.

Reproducers, controls and C99 execution witnesses are in [diff/live/](./diff/live/).
Their commands and expected outcomes are in [diff/live/manifest.json](./diff/live/manifest.json).

## Running

Verification, offline:

```
docker build -t wp-vc-rocq:local -f wp-vc-verified/docker/Dockerfile.rocq wp-vc-verified/docker
docker create --network=none --name wpvc wp-vc-rocq:local bash -c "cp -r /tmp/src /tmp/work && cd /tmp/work/wp-vc-verified/rocq && bash verify.sh"
docker cp <stage> wpvc:/tmp/src
docker start -a wpvc
docker rm -f wpvc
```

The stage directory holds `wp-vc-verified/` and `fval-verified/rocq/zarith_shim.ml`.

Differential suite: the same pattern in `framac-dropin-src:local`, running
`cd /tmp/work/wp-vc-verified/diff && bash run_diff.sh`. Never use `-v` bind
mounts.

Host QA:

```
$env:PYTHONIOENCODING = "utf-8"
python -m pytest wp-vc-verified/tests -n 0
python -m ruff check wp-vc-verified/tests
python -m ruff format --check wp-vc-verified/tests
python -m mypy wp-vc-verified/tests
```

## Differential suite

| Part | What it checks |
| --- | --- |
| A | [c99_wp_oracle.c](./diff/c99_wp_oracle.c) (2,666 lines): truncated division and remainder, `(signed char)` and `(unsigned char)` conversions, and an `unsigned long long` switch. Compiled 4 ways (gcc and clang, each at `-O0` and `-O2`) with byte-identical output, and clean under gcc ASan+UBSan. |
| B | The 12 live reproducers and their controls, run with `-wp-cache none` on a scratch copy, plus C99 execution witnesses under gcc ASan+UBSan and clang `-O2`. |
| C | 40 seeded C functions with ACSL contracts. For each of the 909 inputs, gcc ASan+UBSan execution is compared with the extracted model's `vc_at`, and with live WP on the `ensures` clause: 40 / 40 programs agree between model and C, with 0 soundness disagreements. |
| D | An OCaml probe loaded into live Frama-C WP. It checks Qed constant folding of `/` and `%` against the model (250 / 250 cases agree), and runs `WpTac.e_cnf` truth tables, which reproduce #233 in-process. |
| E | A native harness over the extracted model: oracle replay; model witnesses for the 12 defects; 82,592 non-vacuous seeded soundness checks (recording `applied`/`skipped` counts) over 23 verified tacticals and simplifiers including `tac_induction` (0 refutations) and 9 upstream variants (refuted); 6 / 6 exported API checks (`api_tflat`, `api_tformals`, `api_swrites`, `api_call_alocs`, `api_prelabel_norm`, `api_wf_fd`); 7 / 7 mutants caught. |

## Limits

See [TCB_AUDIT.md](./TCB_AUDIT.md) and the plan [docs/PLAN_WP_VC_VERIFIED.md](../docs/PLAN_WP_VC_VERIFIED.md).
In particular:

- The defects #219, #220, #221 and #228 are refuted on dedicated
  abstractions of the upstream functions, not inside the `wp` fixpoint itself.
- `goto` and the CFG reachability analysis are not modeled.
