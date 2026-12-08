# Trusted Computing Base Audit: `WpBackend_core`

Stage 42 verifies the WP back end of Frama-C 35.0~~dev (Bromine, commit
`438c6df4c2`): the tacticals and proof-script step selection, the Why3
export, the proof pipeline and the CFG facts WP relies on. This file
lists what the results rely on and what they do not cover.

## 1. Proof Checker and Libraries

- Rocq 9.2.0 (`rocq-core`, `coq-core`), `rocq-stdlib` 9.2.0, `coq-flocq`
  4.2.2, `coq-compcert` 3.18, OCaml 5.5.2, Zarith 1.14 (Track B), built
  from [docker/Dockerfile.rocq](./docker/Dockerfile.rocq) with the same
  `RUN` layers as every other Track B domain.
- The CompCert bridge
  ([rocq/WpBackendCompCertBridge.v](./rocq/WpBackendCompCertBridge.v))
  imports `compcert.lib.{Coqlib,Maps,Integers}`,
  `compcert.common.{AST,Values,Memdata,Memory,Globalenvs,Events,Smallstep}` and
  `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly; there
  is no CompCert mirror.
- `zarith_shim.ml` is byte-identical to
  [../fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml)
  (checked by gate 4 of [rocq/verify.sh](./rocq/verify.sh)).

## 2. Axiom Audit

Gate 3 runs `Print Assumptions` on every `Theorem` and `Corollary` of
every file (121 theorems) and sorts them into three classes:

- `closed`: no axiom (117 theorems, every file but the bridge);
- `reals`: Stdlib.Reals axioms only (`Classical_Prop.classic`,
  `FunctionalExtensionality.functional_extensionality_dep`,
  `ClassicalDedekindReals.sig_not_dec`,
  `ClassicalDedekindReals.sig_forall_dec`), pulled in by CompCert's
  `Memory` (1 theorem, `bridge_array_store`);
- `reals_compcert`: the same plus the CompCert parameters
  `Events.external_functions_sem` / `Events.inline_assembly_sem`
  (`Clight` and `ClightBigstep` semantics; 3 theorems:
  `bridge_goto_step`, `bridge_goto_spin_forever`, `bridge_loop_execinf`).

Only `WpBackendCompCertBridge.v` may leave the closed class
(`FILE_MAX_CLASS` in `verify.sh`). No custom axiom, no `Admitted`, no
`admit`, no top-level `Variable` / `Hypothesis`. The negative witnesses
and every API specification are closed.

## 3. Scope and Modeling Caveats

Sequents and tacticals:

- The sequent model ([rocq/WbSequent.v](./rocq/WbSequent.v)) keeps the
  structure that matters for step selection (`Have`, `Branch`, `Either`,
  global pre-order step ids) over a fragment of the logic: integer
  terms with `+ - * / %`, `land`, shifts, one-dimensional arrays, bit
  tests, indexed predicate symbols, quantifiers. Quantifiers range over
  a finite carrier `dom`; every soundness theorem holds for every
  `dom`, but the model says nothing about infinite carriers beyond that.
- `local_sound` is the WP notion (a counter-model of the goal is a
  counter-model of a sub-goal); it is proved for every modeled
  tactical. The `Type`, `Init`, `State` and `Probe` steps of
  `Conditions` are modeled as `Have` steps; Part D checks only that live
  ids and the nesting shape agree with the model, not the formulas.
- The `forall`/`if` split (#300) is a precision defect: the upstream
  split is proved sound (`tac_split_forall_if_upstream_local_sound_ne`),
  the fixed one sound and complete.
- Overlap with Stage 38: `TacRewrite`, `TacShift`, `TacModMask`,
  `TacSplit`, cut and clear are in Stage 38's scope on flat sequents.
  They are re-modeled here on nested sequents (local soundness only); no
  Stage 38 defect is re-refuted or re-filed.

Why3 back end and provers:

- Why3, Alt-Ergo, Z3 and CVC5 are trusted: a goal is valid when a prover
  says so. The model stops at the Why3 task: names, imports, triggers
  and literal values.
- The literal parser covers the C99 grammar of decimal and hexadecimal
  floating constants with `f F l L` suffixes; the value is the exact
  rational of the constant, which is what `-wp-model real` uses (no
  rounding). Only hexadecimal constants with a non-empty integer part,
  in the form rendered by `api_parse_literal_spec`, are covered by a
  theorem; decimal constants, an empty integer part (`0x.8p1`) and other
  spellings are tested (Parts A, D and E), not proved.
- Part D replays 650 constants on the live `Cfloat.code_lit`: the
  `_upstream` model agrees on all of them. 93 raise an error and the
  suffixed hexadecimal ones are read as their decimal prefix, both from
  the decimal-only mantissa regular expression of #305; none of the 200
  seeded decimal constants is mis-valued.
- Overload naming is modeled by `LogicUsage.compute_logicname` with the
  symbols of a file in declaration order (`lv_id`), checked live on 31
  symbols. Qualified theory imports are proved clash-free for distinct
  theory names (`api_import_spec` assumes `NoDup`).

Pipeline and status:

- Multi-behavior status: a goal counts as valid if its prover proved it.
  Part C feeds the model the semantic truth of each behavior's goal,
  which assumes the provers are complete on these linear goals; the
  observed live verdicts match the model on every seeded program.
- Session scripts: the JSON parser is a small total parser
  ([rocq/WbProofStatus.v](./rocq/WbProofStatus.v)); only the crash vs
  fallback outcome is modeled, not the replay of a script.
- Cache, `assigns` and status trust
  ([rocq/WbPipeline.v](./rocq/WbPipeline.v)) are soundness models with
  no live defect: a cached Valid answer is reused only within the
  current time and step limits (any limits in offline mode); writes
  outside `assigns` keep the pre-state; a Valid final status needs every
  dependency Valid. The real cache keys are hashes of the Why3 task, the
  model uses integer keys.
- WP-Eva: WP uses Eva results only through `-wp-model eva` (`MemVal.ml`,
  Stage 39, #289) and through statuses consolidated by the kernel. Only
  the second channel is modeled here.

CFG:

- The CFG model is per function, with `asm goto` targets as a node kind.
  The root cause of #308 is the kernel's `interpreted_automata.ml`, which
  WP uses for reachability.
- `api_terminates` accepts a function only if no cycle is reachable.
  It is sound (`terminates_fixed_sound`) but conservative: a `goto`
  cycle with an exit is rejected even though it terminates (the
  terminating seeded `spin` programs of Part C show this). A variant
  proof for `goto` cycles is not modeled.
- Constructors are modeled as straight-line write lists run before
  `main` in order; their own control flow is not modeled.

CompCert bridge:

- The bridge relates the model's integer operations and arrays to
  `Int`, `Cop.sem_and` and `Mem`, and shows that the #309 `goto` cycle
  diverges in Clight small-step semantics and an infinite loop in
  ClightBigstep. It does not relate the whole sequent semantics to
  Clight: the C side of each defect is checked by execution (Parts B
  and C), not by the bridge.

## 4. Extraction and OCaml Runtime

- `Extract.v` extracts 47 `api_*` operations (32 verified, 15
  `_upstream` models of the live defects) to
  `rocq/extracted/wp_backend_core_rocq.{ml,mli}`; gate 4 checks that a
  fresh extraction is byte-identical and free of `Obj.magic`,
  `assert false`, `==`, mutable state, `Rdefinitions` and `Classical`.
- `Z` and `positive` are extracted to Zarith through the shim; `nat` to
  OCaml `int` (step ids, node ids, fuel are small); `string` to OCaml
  `string` (`ExtrOcamlNativeString`).
- Gate 5 compiles the extraction and runs
  [rocq/smoke.ml](./rocq/smoke.ml): every defect #299-#310 on both the
  verified and `_upstream` sides, plus the pipeline operations.

## 5. Differential Campaign Trust Assumptions

- [diff/run_diff.sh](./diff/run_diff.sh) runs offline in
  `framac-dropin-src:local` (Frama-C 35.0~~dev with Alt-Ergo, Z3, CVC5,
  gcc, clang). Live runs use `-wp-cache none -wp-timeout 10`.
- A live defect counts as reproduced only when the reproducer shows the
  wrong outcome and its control the correct one; a negative verdict
  counts only if Frama-C printed it (a crash is never "not proved").
- Execution ground truth: gcc ASan+UBSan and clang `-O2` for the live
  witnesses, gcc ASan+UBSan for the seeded programs. For `asm goto` the
  truth is per run (only the label taken is reached); the falsity of
  the seeded overload `ensures` is by construction (`f(3) = 3`,
  `g() = 4`).
- Part E checks the extracted model against independent OCaml
  recomputations of each specification on seeded inputs and requires
  every mutant (the upstream behaviours and synthetic faults) to be
  caught; it is evidence about the extraction, not a proof.
