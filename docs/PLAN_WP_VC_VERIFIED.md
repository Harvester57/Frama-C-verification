# Verification Plan: `WpVc_core` (`wp-vc-verified/`)

## 1. Objective

The goal is to formally model, and prove sound, four layers of the Frama-C
WP plug-in on unified Track B (`Rocq 9.2.0`, `Flocq 4.2.2`, `CompCert 3.18`,
`OCaml 5.5.2`, `Zarith 1.14`). The model is then extracted to pure OCaml and
run in a live differential and bug-hunting campaign against Frama-C
`35.0~~dev (Bromine)` (git 438c6df4c2, image `framac-dropin-src:local`).

The four layers are:

- the CFG WP calculus;
- `\at` label normalization with logic and assigns compilation;
- the sequent simplifiers;
- the `Tac*` tacticals.

Every confirmed defect gets three things:

- a GitHub issue;
- a live reproducer and a control in [diff/live/](../wp-vc-verified/diff/live/);
- a `refute_buggy_*` / `fixed_*_satisfies_spec` pair in
  [NegativeWitnesses.v](../wp-vc-verified/rocq/NegativeWitnesses.v).

Nothing is filed upstream on GitLab without the owner's go-ahead.

## 2. Module Decomposition

| Module | Upstream counterpart | Main results |
| --- | --- | --- |
| `WpVcTypes.v` | `Lang`, `Sigma`, `MemTyped` (abstracted), `Cil` statements | `psat`, `psat_lab_ext` |
| `WpSem.v` | C execution (structured subset) | `exec` (ClightBigstep style), `exec_le_other` |
| `WpLabelsLogic.v` | `normAtLabels.ml`, `LogicCompiler.ml`, `LogicAssigns.ml` | `prelabel_sound`, `norm_at_sound`, `norm_post_snap_sound`, `tformals_sound`, `compile_asg_sound`, `assigns_complete_sound` |
| `WpCfgCalculus.v` | `cfgCalculus.ml`, `cfgWP.ml`, `StmtSemantics.ml` | `wp_sound_mut`, `wp_sound`, `wp_sound_function` |
| `WpConditions.v` | `Conditions.ml`, `Letify.ml`, `Cleaning.ml`, `Filtering.ml`, `Splitter.ml` | `letify_sound`, `simp_sound`, `clean_sound`, `filter_sound`, `split_goal_sound`, `split_branch_sound` |
| `WpTacticals.v` | `Tac*.ml`, `WpTac.ml` | 16 `tac_*_sound` theorems |
| `NegativeWitnesses.v` | the 12 defective upstream functions | 24 refute/fixed theorems, 1 companion theorem, and a refute/fixed pair for 1 rejected candidate |
| `WpVcApi.v` | extracted API | `seq_holds_spec`, `tactic_refuted_at_sound`, `pdec_spec`, `vc_at_spec` |
| `WpVcCompCertBridge.v` | CompCert 3.18 `Integers`, `Cop`, `Clight`, `ClightBigstep` | `bridge_sem_div`, `bridge_wrap_int32`, `bridge_body_writes_unframed`, `bridge_switch_case_int64` |

## 3. Live Defects Refuted and Reproduced

| Defect | GitHub issue | Failure class |
| --- | --- | --- |
| `bug_guarded_assigns_havoc` | #219 | soundness: a behavior-guarded `loop assigns` / `asm` clause is used as an unconditional frame |
| `bug_indirect_call_dead_exit` | #220 | soundness: an unannotated indirect call is ignored, so `exits` goals are discharged as unreachable |
| `bug_switch_case_int64_crash` | #221 | crash: uncaught `Z.Overflow` on a case value >= 2^63 |
| `bug_filter_branch_condition` | #227 | soundness: `Wp.filter` drops a `Branch` condition |
| `bug_rec_logic_label_permutation` | #228 | crash: a recursive logic function that permutes its labels yields an ill-typed Why3 arity |
| `bug_tac_overflow_lower` | #229 | soundness: the `TacOverflow` Lower case uses the truncated remainder |
| `bug_tac_congruence_div` | #230 | soundness: `TacCongruence` misbounds integer division |
| `bug_tac_compute_if_split` | #231 | soundness: `TacCompute` swaps the if-then-else branches |
| `bug_tac_split_xor` | #232 | soundness: `TacSplit` on xor misses the `p or q` sub-goal |
| `bug_tac_cnf_xor` | #233 | soundness: the CNF of xor misses the `not p or not q` clause |
| `bug_tac_separated_empty` | #234 | soundness: the `TacHavoc` separated case split ignores empty ranges |
| `bug_tac_lemma_circular` | #235 | soundness: `Wp.lemma` accepts the lemma being proved |

Three candidates were rejected after live probing:

- nested absolute labels (WP keeps `Post` absolute; recorded as
  `norm_here_nested`, `class=cand`);
- the outer `LoopEntry` normalization;
- formals in postconditions (WP reads them at `Pre`).

A third candidate, a C label on a loop re-bound through `goto`, depends on
`goto` semantics, which the model does not cover, and was not filed.

## 4. Verification Gates

[verify.sh](../wp-vc-verified/rocq/verify.sh) runs in an offline `wp-vc-rocq:local`
container and writes [rocq_report.json](../wp-vc-verified/rocq/rocq_report.json):

1. Source hygiene: no proof holes, ASCII and LF only, files of at most
   1,500 lines, no solver caches, and a byte-identical Zarith shim.
2. A clean `dune build`.
3. A `Print Assumptions` audit of every Theorem, with a class ceiling per
   file.
4. Extraction hygiene: byte-identical to the committed extraction, with no
   `Obj.magic`, `assert false`, `==` or mutable state.
5. OCaml compilation, a 65-operation signature check and smoke tests.
6. The negative-witness catalog, matched against
   [diff_report.json](../wp-vc-verified/diff/diff_report.json).

[run_diff.sh](../wp-vc-verified/diff/run_diff.sh) runs Parts A-E in an offline
`framac-dropin-src:local` container.

## 5. Shipped Results and Plan Deviations

- **Proofs.** 79 Theorems and 110 Lemmas:
  - 75 theorems are closed;
  - 4 CompCert-bridge theorems depend on Stdlib.Reals and CompCert `Events`
    parameters only;
  - there are 0 `Admitted` and 0 custom axioms.
- **Extraction.** 65 operations (52 verified, 13 `_upstream`).
- **Differential suite.** 5 / 5 parts passed:
  - all 12 defects reproduced live, with controls and C99 witnesses;
  - 40 seeded programs (36,360 runs), with the model VC equal to C99
    execution on every input and 0 live soundness disagreements;
  - Qed folding agrees with the model on 250 / 250 cases;
  - 92,816 extracted sweep checks, with 0 refutations of verified
    operations;
  - 7 / 7 mutants caught.
- **Deviations.**
  - `goto` and CFG reachability are not modeled.
  - The defects #219, #220, #221 and #228 are refuted on standalone
    abstractions rather than inside the `wp` fixpoint (see
    [TCB_AUDIT.md](../wp-vc-verified/TCB_AUDIT.md)).
  - No float shim: no float is extracted.
  - The VC decision procedure `vc_at` was added to the API, so that Part C
    exercises the WP calculus itself and not only expression arithmetic.
- **Integration.** Root `README.md`, `pyproject.toml` and docs catalogs are
  left for the integration on `main`.

## 6. Post-Freeze Follow-Up

> **Deferred under the Alignment Freeze** ([`../AGENTS.md`](../AGENTS.md)
> Section 7, [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md)).

- **`WpTacticals.tac_overflow` Lower branch:** Currently
  [`WpTacticals.v`](../wp-vc-verified/rocq/WpTacticals.v) leaves the `Lower`
  (`v < min`) subgoal unrewritten rather than replacing `to_T(v)` with a
  wrapped expression. Following Loic Correnson's review comment on upstream
  [`pub/frama-c#2835`](https://git.frama-c.com/pub/frama-c/-/work_items/2835)
  (related to `#229`), extend `tac_overflow` and `tac_overflow_sound` to model
  and prove the symmetric single-modulo rewrite `max - ((max - v) mod length)`
  (where `max - v > 0` makes truncated and Euclidean modulo coincide), then
  replay `wp-vc-verified` via `tools/ledger/replay_stage.py`.
