# Trusted Computing Base Audit: `WpVc_core`

This audit covers `wp-vc-verified/` (Stage 36), validated against Frama-C
35.0~~dev (Bromine), git 438c6df4c2, in `framac-dropin-src:local`.

## 1. Proof Checker and Libraries

- **Rocq.** Every theorem is checked by the Rocq 9.2.0 kernel in a clean
  offline `dune build` (gate 2 of [rocq/verify.sh](./rocq/verify.sh)). The
  image is [docker/Dockerfile.rocq](./docker/Dockerfile.rocq), whose Track B
  `RUN` layers are shared with the other domains.
- **Rocq libraries.** `rocq-stdlib` 9.2.0 provides `ZArith`, `List`, `Bool`
  and `Lia`.
- **CompCert.** Only [rocq/WpVcCompCertBridge.v](./rocq/WpVcCompCertBridge.v)
  imports upstream `coq-compcert` 3.18 (`compcert.lib.{Integers,Coqlib,Maps}`,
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

- `Extract.v` runs `Print Assumptions` on every one of the 79 Theorems, and
  gate 3 parses every output block:
  - 75 theorems are closed under the global context;
  - 3 depend only on the Stdlib.Reals axioms that CompCert's `Cop` /
    `Floats` libraries pull in (`bridge_sem_div`, `bridge_sem_div_zero`,
    `bridge_congruence_witness`);
  - 1 also depends on CompCert's `Events.external_functions_sem` /
    `inline_assembly_sem` parameters (`bridge_body_writes_unframed`, through
    `ClightBigstep.exec_stmt`).
- Gate 3 enforces a per-file class ceiling. Every file except the CompCert
  bridge must be closed, so the model, the calculus, the simplifiers, the
  tacticals, the negative witnesses and the API use no axiom at all.
- There is no `Admitted`, `Axiom`, `Parameter` or `Conjecture`, and no
  top-level `Variable` / `Hypothesis` (gate 1).
- Sequent decisions with `Branch` use an explicit quantifier-free guard
  (`qf`) and the decision procedure `fdec`, not classical logic.

## 3. Scope and Modeling Caveats

- **Memory.** The model has integer cells indexed by variable and offset
  (`var -> Z -> Z`). There are no pointers, aliasing, allocation or C
  integer ranges in the WP model. `TacHavoc` separation is modeled
  arithmetically by `sep_sem`.
- **Control flow.** Structured control flow only: `goto` is not modeled, and
  neither is the reachability analysis of `cfgInfos.ml` beyond the
  `dead_exit` abstraction.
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
  `WpTac`) of the probed build.
- **Part E.** It samples finite points with a fixed seed. Sweeps only count a
  case when the input and every produced sub-goal are quantifier-free, so
  that `seq_holds` decides them (`seq_holds_spec`).
