# Trusted Computing Base Audit: `WpVc_core`

This audit covers `wp-vc-verified/` (Stage 38), validated against Frama-C
35.0~~dev (Bromine), git 438c6df4c2, in `framac-dropin-src:local`.

## 1. Proof Checker and Libraries

- **Rocq.** Every theorem is checked by the Rocq 9.2.0 kernel in a clean
  offline `dune build` (gate 2 of [rocq/verify.sh](./rocq/verify.sh)). The
  image is [docker/Dockerfile.rocq](./docker/Dockerfile.rocq), whose Track B
  `RUN` layers are shared with the other domains.
- **Rocq libraries.** `rocq-stdlib` 9.2.0 provides `ZArith`, `List`, `Bool`
  and `Lia`.
- **CompCert.** Only [rocq/WpVcCompCertBridge.v](./rocq/WpVcCompCertBridge.v)
  imports upstream `coq-compcert` 3.18 (`compcert.lib.{Integers,Coqlib,Maps,Zbits}`,
  `compcert.common.{Values,Memory,AST,Events,Globalenvs}`,
  `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`), with no local
  mirror.
- **Flocq.** `coq-flocq` 4.2.2 is part of the theory dependencies of
  [rocq/dune](./rocq/dune), for stack uniformity. No float operation is
  modeled, because the covered WP layers do not reason about floats.
- **Section hypotheses.** The soundness theorems of `WpCfgCalculus.v` sit in
  `Section Sound`, under the hypothesis `fenv_ok fe`: every callee contract is
  itself verified. At `End Sound` it becomes an explicit premise of
  `wp_sound_function`. It is not an axiom.

## 2. Axiom Audit

- `Extract.v` runs `Print Assumptions` on every one of the 81 Theorems, and
  gate 3 parses every output block:
  - 76 theorems are closed under the global context;
  - 4 depend only on the Stdlib.Reals axioms that CompCert's `Cop` /
    `Floats` libraries pull in (`bridge_sem_div`, `bridge_sem_mod`,
    `bridge_sem_div_zero`, `bridge_congruence_witness`);
  - 1 also depends on CompCert's `Events.external_functions_sem` /
    `inline_assembly_sem` parameters (`bridge_body_writes_unframed`, through
    `ClightBigstep.exec_stmt`).
- Gate 3 enforces a per-file class ceiling. Every file except the CompCert
  bridge must be closed, so the model, the calculus, the simplifiers, the
  tacticals, the negative witnesses and the API use no axiom at all.
- There is no `Admitted`, `admit`, `Axiom`, `Parameter` or `Conjecture`, and no
  top-level `Variable` / `Hypothesis` (gate 1). Gate 6 fails if any `class=bug`
  entry in `NegativeWitnesses.v` is not confirmed live in `diff_report.json`.
- Sequent decisions with `Branch` use an explicit quantifier-free guard
  (`qf`) and the decision procedure `fdec`, not classical logic.

## 3. Scope and Modeling Caveats

- **Memory.** The model has integer cells indexed by variable and offset
  (`var -> Z -> Z`). There are no pointers, aliasing, allocation or C
  integer ranges in the WP model. `TacHavoc` separation is modeled
  arithmetically by `sep_sem`.
- **Layer 1-2 (`pred`) vs. Layer 3-4 (`sequent`) AST disconnect.**
  Layers 1-2 (`WpVcTypes.v`, `WpSem.v`, `WpLabelsLogic.v`, `WpCfgCalculus.v`)
  represent VCs in the `pred` / `term` AST with explicit memory-state
  transformers (`PLet`, `PBind`, `PHavoc`, `PSnap`, `PSetRes`, `PForallRes`)
  over `mem = var -> Z -> Z`. Layers 3-4 (`WpConditions.v`, `WpTacticals.v`)
  represent sequents in the separate first-order integer AST (`sequent`,
  `step`, `lform`, `lterm`) over `genv = nat -> Z`. There is no verified
  lowering theorem translating `wp` output (`pred`) into `sequent`; in
  upstream Frama-C WP, `Sigma` chunk lowering and `Conditions.ml` bridge these
  layers outside the proved boundary.
- **Control flow and `nolabels` inside loops.** Structured control flow only:
  `goto` is not modeled, and neither is the reachability analysis of
  `cfgInfos.ml` beyond the `dead_exit` abstraction. In `WpCfgCalculus.v`, `wf`
  requires `nolabels b = true` for every `SWhile` loop body `b`, so C statement
  labels (`SLabel`) inside loop bodies are excluded from `wp_sound` and
  `wp_sound_function`.
- **Call-formal clobbering.** In `WpSem.v` (`X_Call`, `X_CallFail`) and
  `WpCfgCalculus.v` (`SCall`), calls execute on the single shared global memory
  after `bind m (f_formals fd) (map (eval m) args)` without saving and
  restoring caller locals in a separate stack frame. Callee formal variable
  indices are therefore included in `call_alocs fd` and havoced/clobbered in
  the caller state across a call.
- **Clight bridge scope.** Sections 1-2 of `WpVcCompCertBridge.v` prove
  universal arithmetic and modular wrap-around theorems against upstream
  CompCert 3.18 (`bridge_divs`, `bridge_mods`, `bridge_sem_div`,
  `bridge_sem_mod`, `bridge_sem_div_zero`, `bridge_wrap_int32`,
  `bridge_wrap_int8`). Section 3 (`ClightBigstep`), however, consists of two
  concrete worked examples (`bridge_body_writes_unframed` on a fixed
  two-assignment body `s_body` for #219, and `bridge_switch_case_int64` on a
  concrete two-case `select_switch` for #221) rather than a general simulation
  theorem linking `WpSem.exec` to `ClightBigstep.exec_stmt` for arbitrary
  programs.
- **Defect refutations.** They come in two kinds:
  - The 8 sequent and tactical defects (#227, #229-#235) are refuted on the
    same `tactic` / `sequent` model on which the verified tacticals are
    proved sound.
  - The 4 others (#219, #220, #221, #228) are refuted on dedicated
    abstractions of the upstream functions (`frame_upstream`,
    `dead_exit_upstream`, `case_values_upstream`, `sig_upstream_final`)
    against an explicit specification.

  For #219, the model's `wp` rule for `SWhile` takes a single, unguarded
  `loop assigns` list (`A : list aloc`) and is proved sound for it. Behavior
  guards (`for B:`) exist only in the standalone `bclause` abstraction of
  `NegativeWitnesses.v`. No theorem links `frame_fixed` or `frame_upstream`
  to the `wp` fixpoint.
- **Upstream fidelity.** The `_upstream` operations are hand-written models
  of the cited upstream lines. Their fidelity is checked by testing, not by
  proof: live reproducers (Part B), the in-process probe (Part D) and the
  model witnesses (Part E).
- **Logic.** The labels, `\at` normalization and assigns compilation cover
  the WP label set (`Here`, `Pre`, `Old`, `Post`, `LoopEntry`,
  `LoopCurrent`, C labels, call sites). Real numbers, `\separated` on
  pointers, and inductive logic definitions are outside the scope.

## 4. Extraction and OCaml Runtime

- `Extract.v` extracts the 65 `api_*` operations to
  [rocq/extracted/wp_vc_core_rocq.ml](./rocq/extracted/wp_vc_core_rocq.ml).
- Gate 4 checks that the fresh extraction is byte-identical to the committed
  file and contains no `Obj.magic`, no `assert false`, no `==`, no mutable
  state, no `Rdefinitions` and no `Classical`.
- Integers are extracted to [rocq/zarith_shim.ml](./rocq/zarith_shim.ml),
  which is byte-identical to `fval-verified/rocq/zarith_shim.ml`:
  - it is trusted to implement `Z` exactly;
  - its `quot` / `rem` / `div` are total, returning 0 or the dividend on a
    zero divisor, as Rocq's are.
- `nat` is extracted to OCaml `int`. All naturals in the API are small
  indices (variables, labels, lemma positions).
- Gate 5 compiles the shim, the extraction and a 65-operation signature check
  with smoke tests (one per defect) using OCaml 5.5.2.

## 5. Differential Campaign Trust Assumptions

The trusted tools are gcc and clang with ASan+UBSan, Frama-C 35.0~~dev
(Bromine) with Alt-Ergo 2.6.4, Z3 4.13.3 and CVC5 1.1.2, and Python 3. Every
run is offline (`--network=none`), and Frama-C runs use `-wp-cache none`.

- **Part A.** Out-of-range `(signed char)` conversion is
  implementation-defined in C99. The oracle relies on the two's-complement
  behavior that all four compiler configurations agree on.
- **Part B.** "Not proved" verdicts on controls are bounded by the prover
  timeouts. The C99 execution witnesses are the ground truth for the falsity
  of the proved properties.
- **Part C.** Ground truth is exhaustive execution over the finite input
  domain under ASan+UBSan. Live WP verdicts are only checked in the sound
  direction: a proof of a contract that is false on the domain would be a
  failure. A missing proof of a true contract counts as incompleteness.
- **Part D.** It relies on the `frama-c-wp.core` library API (`Lang.F`,
  `WpTac`) of the probed build. On the 3,000 random depth-4 propositional
  formulas (48,000 truth-table evaluations each), `WpTac.e_cnf` records 1,817
  mismatches (`cnf_mismatches`) and `WpTac.e_dnf` records 759 mismatches
  (`dnf_mismatches`), while on standalone `p0 xor p1` (`F.e_neq`),
  `xor_cnf_mismatches = 4` (the 4/16 assignments where `p0 = p1 = true`) and
  `xor_dnf_mismatches = 0`. Both mismatch totals stem from issue #233
  (`WpTac.ml:109`, where `s_cnf_xor p q` emits `[~p -> q; ~q -> p]`, dropping
  `~p \/ ~q`): because `WpTac.cnf_dnf` (`WpTac.ml:325`) recurses across
  unnormalized sub-formulas by flipping polarity (`pol := not pol`), `e_dnf`
  also invokes `s_cnf_xor` whenever an `Neq` (xor) sub-formula is converted in
  CNF polarity.
- **Part E.** It samples finite points with a fixed seed. Sweeps record
  transparent `applied` and `skipped` counts and increment `checks` only when
  a tactic actually returns `Some _` (or, for simplifiers, produces a
  nontrivial change or proves the goal via `None`) and every produced sub-goal
  is quantifier-free (`seq_holds_spec`). `tac_induction` is checked along the
  exact finite induction chain from `n0` to `g(x)`. Dedicated checks also
  exercise `api_tflat`, `api_tformals`, `api_swrites`, `api_call_alocs`,
  `api_prelabel_norm`, and `api_wf_fd`.
