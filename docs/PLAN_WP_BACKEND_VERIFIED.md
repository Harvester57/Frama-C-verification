# Verification Plan: `WpBackend_core` (`wp-backend-verified/`)

## 1. Objective

Stage 42 verifies the back end of the WP plugin of Frama-C 35.0~~dev
(Bromine, commit `438c6df4c2`, sources `plugins/wp/src/`) in Rocq 9.2
against CompCert 3.18 (Track B):

- the way a proof script selects the step a tactical works on
  (`ProofScript.ml`, `Conditions.step_at`) and the tacticals Stage 38
  did not cover (`TacChoice`: absurd, contrapose, choice; `TacBitwised`,
  `TacBittest`, `TacArray`), plus the `forall`/`if` case of `TacSplit`;
- the Why3 back end: names of overloaded logic symbols (`LogicUsage.ml`),
  import of built-in theories (`src/lib/qed/symbol.ml:133-139`), triggers
  (`ExportWhy3.ml`), and floating constants under `-wp-model real`
  (`Cfloat.ml`);
- the proof pipeline: consolidated status of multi-behavior properties
  (`cfgWP.ml`, `wpo.ml`), session scripts (`ProofSession.ml`,
  `ProverScript.ml`), the prover cache (`ProverWhy3.ml`), the `assigns`
  frame and the trust WP puts in other statuses;
- the CFG facts WP relies on: reachability with `asm goto`
  (`interpreted_automata.ml`, `cfgInfos.ml`), termination of `goto`
  cycles (`cfgInfos.ml`), and global initializers at the entry point
  (`cfgInit.ml`);
- the WP-Eva integration. WP reads Eva results only through the
  experimental memory model `-wp-model eva` (`MemVal.ml`, verified and
  refuted in Stage 39, #289) and through property statuses consolidated
  by the kernel. Stage 42 models the second channel (status trust in
  `WbPipeline.final_valid_sound`); it adds no new `-wp-model eva`
  result.

Relation to Stages 32, 38 and 39. The Qed simplifiers and `cfloat.mlw`
(Stage 32), the VC calculus and sequent simplifiers (Stage 38), and the
Why3 standard theories, Region, Alias and `MemVal` (Stage 39,
#282-#297) are not re-verified, and no defect of these stages is
re-refuted or re-filed. The one overlap is with the Stage 38 tacticals
(#219-#235): `TacRewrite`, `TacShift`, `TacModMask`, `TacSplit`, cut
and clear are in its scope on flat sequents, and are re-modeled here on
the nested sequents that the step-selection defect (#299) needs, with
only local soundness re-proved. #300 is a different code path of
`TacSplit.ml` (`:311-332`, the `forall`/`if` case) from Stage 38's xor
defect (#232, `:277-278`).

## 2. Module Decomposition

| File | Content |
|---|---|
| [`WbSequent.v`](../wp-backend-verified/rocq/WbSequent.v) | nested sequents (`SHave`, `SBranch`, `SEither`) over integer terms, arrays and bits; boolean semantics on a finite domain; `refutes`, `local_sound`, `tactical_complete`; global pre-order step ids (`q_at`) and top-level lookup (`q_top`) |
| [`WbTactics.v`](../wp-backend-verified/rocq/WbTactics.v) | rewrite, absurd, contrapose (upstream any-depth vs fixed top-level), choice, cut, clear, split branch, split of `forall x. (c ? p : q)` (sound and complete) |
| [`WbTacticsInt.v`](../wp-backend-verified/rocq/WbTacticsInt.v) | `TacBitwised` (upstream 63-bit mask vs exact), `TacShift`, `TacModMask`, `TacBittest`, `TacArray` |
| [`WbWhy3Export.v`](../wp-backend-verified/rocq/WbWhy3Export.v) | overload names, theory import (`use_export` vs qualified), triggers (`mapMap.set`, unbound variables), `Cfloat` literal parser (upstream decimal regex vs C99 hexadecimal) |
| [`WbProofStatus.v`](../wp-backend-verified/rocq/WbProofStatus.v) | multi-behavior status (any goal vs one goal per behavior), a JSON parser and session-script loading (crash vs fallback) |
| [`WbCfg.v`](../wp-backend-verified/rocq/WbCfg.v) | CFG with `asm goto` targets, reachability, dead code, termination of cycles, constructors and global initializers |
| [`WbPipeline.v`](../wp-backend-verified/rocq/WbPipeline.v) | prover cache modes and result promotion, `assigns` frame and havoc, status trust, dead code proved by `assert \false` |
| [`NegativeWitnesses.v`](../wp-backend-verified/rocq/NegativeWitnesses.v) | `refute_buggy_*` / `fixed_*_satisfies_spec` for the 12 live defects, and the `bitwised_mask_wrap` candidate |
| [`WpBackendApi.v`](../wp-backend-verified/rocq/WpBackendApi.v) | 47 extracted operations (32 verified, 15 `_upstream`) and their specifications |
| [`WpBackendCompCertBridge.v`](../wp-backend-verified/rocq/WpBackendCompCertBridge.v) | `Int.and` / `shru` / `shl` / `modu` / `testbit`, `Cop.sem_and`, bounded `Mem.store` / `Mem.load` (`Mem.alloc` inhabited), Clight small-step `goto` cycle (`forever_silent`), ClightBigstep `execinf_stmt` of a loop |
| [`Extract.v`](../wp-backend-verified/rocq/Extract.v) | `Print Assumptions` audit of every proved statement (281) and OCaml extraction |

## 3. Live Defects Refuted and Reproduced

| Issue | Defect id | Class | Component |
|---|---|---|---|
| #299 | `tac_nested_step_global` | soundness | `ProofScript.ml` `clause-step` + `Conditions.step_at`: `Wp.rewrite` / `Wp.absurd` / `Wp.contrapose` use a hypothesis nested in a branch as a global fact |
| #300 | `tac_split_forall_if` | precision | `TacSplit.ml:311-332`: `forall x. (c ? p : q)` re-bound with `exists` |
| #301 | `logic_overload_collision` | soundness | `LogicUsage.ml:137-155`: overloads renamed `f_1_`, `f_2_` without a clash check |
| #302 | `why3_builtin_theory_clash` | crash | `src/lib/qed/symbol.ml:133-139`: `Qed.Symbol.use` opens `"use'" ^ thy.th_name.id_string`, so `int.MinMax` and `real.MinMax` share scope `"use'MinMax"` |
| #303 | `why3_trigger_set_typo` | crash | `ExportWhy3.ml:198`: `mapMap.set` |
| #304 | `why3_trigger_unbound_var` | crash | `LogicCompiler.ml:432-437`, `ExportWhy3.ml:186-193`: trigger on a removed variable |
| #305 | `cfloat_hex_literal` | soundness | `Cfloat.ml:133-176`: `0x1.8p1f` read as 0 under `-wp-model real` |
| #306 | `multi_behavior_shared_proof` | soundness | `cfgWP.ml:1589-1625`, `wpo.ml:636-697`: `for A, B:` property Valid when one behavior's goal is proved |
| #307 | `session_script_json_crash` | crash | `ProofSession.ml:62-66`, `ProverScript.ml:541`: uncaught `Fclib.Json.Error` |
| #308 | `cfg_asm_goto_edges` | soundness | `interpreted_automata.ml:796-805` (kernel), `cfgInfos.ml:47-51`: `asm goto` targets missing, `assert \false` Valid |
| #309 | `cfg_goto_cycle_terminates` | soundness | `cfgInfos.ml:297`, `:540-544`: a `goto` cycle is not a loop, `terminates \true` prematurely emitted Valid before `NonNaturalLoop` User Error (saved in `.sav.error`) |
| #310 | `cfg_init_constructor` | soundness | `cfgInit.ml:30-42`: initializers assumed at `main` although a constructor overwrites them |

The root cause of #308 is in the kernel (`interpreted_automata.ml`), not
in WP. Candidate kept on the model only (`class=cand`):
`bitwised_mask_wrap`, the 63-bit wrap of the `TacBitwised` mask
(`bitwised_mask_wraps`); the tactical stays sound
(`tac_bitwised_upstream_local_sound`), only precision is lost. Latent,
not filed: the `Range` composition `eq_compose` (`Tactical.ml:105`) is
reachable only from the GUI. Rejected live candidate: `\abs` on integers
and reals in one goal (`why3/abs_lemma.c`), which Qed folds before
export.

## 4. Verification Gates

[`rocq/verify.sh`](../wp-backend-verified/rocq/verify.sh), offline in
`wp-backend-rocq:local`, writes `rocq_report.json`:

1. Clean dune build (`-j 4`), 0 build warnings.
2. Source hygiene: no `Admitted` / `admit` / `Axiom` / `Parameter` /
   top-level `Variable`, ASCII, LF, at most 1,500 lines per file, no
   solver cache.
3. `Print Assumptions` for every proved statement (`Theorem`, `Corollary`,
   `Lemma`, etc.), three-class audit (closed / Stdlib.Reals /
   Stdlib.Reals plus CompCert parameters); only the CompCert bridge may
   leave the closed class.
4. Fresh extraction byte-identical to `rocq/extracted/`, no `Obj.magic`,
   `assert false`, `==`, mutable state; shim byte-identical to
   `fval-verified`.
5. OCaml compile, interface check (47 operations), smoke tests of every
   defect pair ([`rocq/smoke.ml`](../wp-backend-verified/rocq/smoke.ml)).
6. Negative-witness catalogue checked against `diff/diff_report.json`
   (fails if any `class=bug` witness is not reproduced live).

[`diff/run_diff.sh`](../wp-backend-verified/diff/run_diff.sh), offline
in `framac-dropin-src:local`, writes `diff_report.json`:

- A: C99 oracle (exact values of hexadecimal and decimal constants,
  `uint32` shift / quotient / remainder / mask / bit identities), 4-way
  and ASan+UBSan;
- B: the live reproducers and controls of
  [`diff/live/manifest.json`](../wp-backend-verified/diff/live/manifest.json)
  with gcc ASan+UBSan and clang `-O2` witnesses;
- C: seeded variations of the reproducers in six families (hex
  literals, behaviors, `asm goto`, `goto` cycles, constructors,
  overloads): the `_upstream` model must predict every live verdict and
  the fixed model must never contradict execution;
- D: an OCaml module loaded into live WP reads the step ids of
  `Conditions.index`, `Cfloat.code_lit` under `-wp-model real` and
  `LogicUsage.get_name`, replayed against the `_upstream` model;
- E: native harness over the extracted module: oracle replay, defect
  witnesses, seeded sweeps against independent recomputations, mutants,
  API coverage.

## 5. Shipped Results and Plan Deviations

- 12 live defects filed (#299-#310), each with a reproducer, a control,
  a run-time witness where one exists, a Rocq refutation / fixed
  specification pair and extracted verified vs `_upstream` operations.
- Deviation: the pipeline (cache, `assigns`, status trust) has no live
  defect; it is verified for soundness only (`WbPipeline.v`).
- Deviation: WP-Eva is covered through status trust only; the
  `-wp-model eva` memory model was handled by Stage 39 (#289).
- Deviation: the sequent model is a fragment (integer terms, arrays,
  bits, one predicate symbol family, quantifiers over a finite domain);
  Why3, Alt-Ergo, Z3 and CVC5 remain trusted (see
  [`TCB_AUDIT.md`](../wp-backend-verified/TCB_AUDIT.md)).
- Deviation: termination is checked conservatively (`api_terminates`
  rejects every reachable cycle); it is a sound check, not a
  termination proof for terminating `goto` cycles.
