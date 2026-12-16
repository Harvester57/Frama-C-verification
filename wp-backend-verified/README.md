# wp-backend-verified: `WpBackend_core` (Stage 42)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** Sequents made of nested hypothesis steps and a goal formula over integer terms with uninterpreted unary functions, bitwise operators and functional arrays, with tactics as functions from a sequent to an optional list of sequents. Separate models cover symbol naming, theory imports, triggers and literal parsing for the external-prover export, a prover result cache, proof status per behaviour, and a control-flow graph given as a list of nodes with a kind and successor indices.
>
> **Central types:** `term` (inductive type, `12` constructors, [`WbSequent.v`](./rocq/WbSequent.v)); `form` (inductive type, `14` constructors, [`WbSequent.v`](./rocq/WbSequent.v)); `step` (inductive type, `3` constructors, [`WbSequent.v`](./rocq/WbSequent.v)); `seq` (inductive type, `2` constructors, [`WbSequent.v`](./rocq/WbSequent.v)).
>
> **Limits of the model:**
>
> - Terms are integer-valued; there is no real, floating-point or pointer term form. (`term` in [`WbSequent.v`](./rocq/WbSequent.v))
> - Quantifiers range over a finite carrier list passed as a parameter. ([`WbSequent.v`](./rocq/WbSequent.v))
> - Hypothesis steps keep their logical content only; the state and probe step kinds are omitted. (`form` in [`WbSequent.v`](./rocq/WbSequent.v))
> - For the external-prover export, a theory is a name with a list of property names and a logic symbol is a name with an identifier. (`theory` in [`WbWhy3Export.v`](./rocq/WbWhy3Export.v))
>
> **Operations:** `32` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `15` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `2` class A1, `10` class B, `20` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `3` of the operations that analyses call received the same arguments in every counted call. Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Rocq 9.2 + CompCert 3.18 (Track B) verification of the back end of the WP
plugin of Frama-C 35.0~~dev (Bromine, commit `438c6df4c2`,
`plugins/wp/src/`):

- the remaining tacticals and how proof scripts select the step they
  work on;
- the Why3 back end (overload names, built-in theories, triggers,
  floating constants under `-wp-model real`);
- the proof pipeline (multi-behavior status, session scripts, prover
  cache, `assigns` frame, status trust, which is how WP consumes Eva
  outside `-wp-model eva`);
- the CFG facts WP relies on (`asm goto` reachability, termination of
  `goto` cycles, global initializers and constructors).

The plan is [../docs/PLAN_WP_BACKEND_VERIFIED.md](../docs/PLAN_WP_BACKEND_VERIFIED.md);
the trusted base is [TCB_AUDIT.md](./TCB_AUDIT.md).

## Results

- Tacticals: local soundness (`local_sound`: a counter-model of the goal
  is a counter-model of a sub-goal) of every modeled tactical on nested
  sequents, completeness of the fixed `forall`/`if` split, and agreement
  of the fixed top-level step lookup with upstream on top-level steps.
  The upstream any-depth lookup is refuted for rewrite, absurd and
  contrapose (#299).
- Why3: fixed overload names are injective, every registered call resolves to
  its own definition, and unregistered calls return `None` (#301); qualified
  imports of distinct theories never clash, while upstream `Qed.Symbol.use`
  (`src/lib/qed/symbol.ml:133-139`) collides when two theories share a
  basename such as `int.MinMax` / `real.MinMax` (#302); fixed triggers are
  total on scoped triggers, preserve them element-wise, and use only bound
  variables and `map.Map.{get,set}` (#303, #304); the strict C99 parser
  returns the exact rational value of both hexadecimal (including empty
  integer part `0x.8p1`) and decimal floating constants, guards huge
  exponents against overflow, and rejects trailing garbage (#305).
- Pipeline: a property is Valid only when its behavior list is non-empty and
  every selected behavior has a valid goal (#306); a malformed script falls
  back instead of crashing and the RFC 8259 JSON parser (supporting floats,
  negative numbers, and escapes) satisfies a structural round-trip theorem
  (#307); a cached Valid result is reused only within the current limits;
  writes outside `assigns` keep the pre-state and `AAny` models `WritesAny`;
  consolidated Valid status requires every dependency Valid.
- CFG: dead code under the fixed CFG is sound and complete for in-bounds CFGs,
  `asm goto` targets included (#308); the fixed termination check characterizes
  graphs with all executions bounded by `|g|` steps and rejects every reachable
  cycle (#309; note that on `spin.c`, `cfgInfos.ml:542` prematurely records
  `Termination-condition` Valid before WP raises `NonNaturalLoop` and writes
  `spin.sav.error`); the fixed initializer hypothesis retains exactly the
  globals not written by any constructor (#310).
- CompCert 3.18 bridge: model integer operations and `TacShift` (`TLsr` and
  `TLsl`) / `TacModMask` (`0 <= k < 32`) / `TacBittest` agree with `Int.and` /
  `shru` / `shl` / `modu` / `testbit` and `Cop.sem_and`; bounded array updates
  agree with `Mem.store` / `Mem.load` (with `array_at` inhabited via
  `Mem.alloc` + `Mem.store`); the `goto` cycle of #309 diverges silently in
  Clight small-step (`forever_silent`) and a loop in ClightBigstep
  (`execinf_stmt`).
- 138 theorems, 143 lemmas (281 proved statements, all 281 audited by
  `Print Assumptions`), 0 `Admitted`, 0 custom axioms, 0 build warnings; 47
  extracted operations (32 verified, each with an `api_*_spec` theorem, plus
  15 `_upstream`).
- Differential suite: 5/5 parts, 12/12 live defects reproduced, 0
  soundness disagreements and 0 upstream-model / live mismatches on the
  seeded programs, 0 disagreements of the in-process probe, 21/21 mutants
  caught (14 upstream-defect + 7 standalone synthetic), 47/47 operations
  exercised.

## Rocq development

| File | Content |
|---|---|
| [rocq/WbSequent.v](./rocq/WbSequent.v) | nested sequents, semantics, `refutes`, `local_sound`, step ids |
| [rocq/WbTactics.v](./rocq/WbTactics.v) | rewrite / absurd / contrapose (any depth vs top level), choice, cut, clear, split branch, `forall`/`if` split |
| [rocq/WbTacticsInt.v](./rocq/WbTacticsInt.v) | `TacBitwised`, `TacShift`, `TacModMask`, `TacBittest`, `TacArray` |
| [rocq/WbWhy3Export.v](./rocq/WbWhy3Export.v) | overload names, theory import, triggers, `Cfloat` literal parser |
| [rocq/WbProofStatus.v](./rocq/WbProofStatus.v) | multi-behavior status, JSON parser, session scripts |
| [rocq/WbCfg.v](./rocq/WbCfg.v) | CFG with `asm goto`, reachability, termination, constructors |
| [rocq/WbPipeline.v](./rocq/WbPipeline.v) | prover cache, `assigns` frame and havoc, status trust |
| [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | refutation / fixed pairs for the 12 live defects and one candidate |
| [rocq/WpBackendApi.v](./rocq/WpBackendApi.v) | 47 extracted operations and their specifications |
| [rocq/WpBackendCompCertBridge.v](./rocq/WpBackendCompCertBridge.v) | CompCert 3.18 bridge (`Integers`, `Cop`, `Memory`, `Clight`, `ClightBigstep`) |
| [rocq/Extract.v](./rocq/Extract.v) | 281-statement assumption audit and OCaml extraction |

## Confirmed defects

| Issue | Defect id | Class | Summary |
|---|---|---|---|
| #299 | `tac_nested_step_global` | soundness | a script applies `Wp.rewrite` / `Wp.absurd` / `Wp.contrapose` to a hypothesis nested in a branch as if it were global; a false `ensures` is proved |
| #300 | `tac_split_forall_if` | precision | `Wp.split` on `forall x. (c ? p : q)` re-binds `x` with `exists`; provable goals become unprovable |
| #301 | `logic_overload_collision` | soundness | overloads `f(integer)`, `f(real)` exported as `f_1_`, `f_2_` collide with a user `f_1_` |
| #302 | `why3_builtin_theory_clash` | crash | `\max` on integers and reals in one goal: `Qed.Symbol.use` (`src/lib/qed/symbol.ml:133-139`) shares scope `"use'MinMax"`, `Symbol Antisymm is already defined` |
| #303 | `why3_trigger_set_typo` | crash | a trigger on an array update exports `mapMap.set` |
| #304 | `why3_trigger_unbound_var` | crash | a trigger on a variable removed by simplification: `Unbound variable` |
| #305 | `cfloat_hex_literal` | soundness | `-wp-model real` reads `0x1.8p1f` as 0; `ensures \result == 0.0` proved for `return 0x1.8p1f` |
| #306 | `multi_behavior_shared_proof` | soundness | `for A, B:` assertion or invariant Valid while the goal of `B` is not proved |
| #307 | `session_script_json_crash` | crash | a malformed session script aborts Frama-C (`Fclib.Json.Error`) |
| #308 | `cfg_asm_goto_edges` | soundness | code reached only through `asm goto` is dead for WP; `assert \false` Valid (kernel root cause) |
| #309 | `cfg_goto_cycle_terminates` | soundness | a backward `goto` cycle: `cfgInfos.ml:542` records `terminates \true` Valid before WP raises `NonNaturalLoop` (preserved in `.sav.error`) while the function never returns |
| #310 | `cfg_init_constructor` | soundness | `main` assumes the initializer of a global a constructor overwrites |

Reproducers, controls and execution witnesses are in [diff/live/](./diff/live/);
their commands and expected outcomes are in
[diff/live/manifest.json](./diff/live/manifest.json). The candidate
`bitwised_mask_wrap` (63-bit mask wrap in `TacBitwised`) loses precision
only and is not filed.

## Running

Rocq gates (offline, no bind mounts):

```powershell
docker build -t wp-backend-rocq:local -f wp-backend-verified/docker/Dockerfile.rocq wp-backend-verified/docker
```

then copy the repository into a `--network=none` container
(`docker create` + `docker cp` + `docker start -a`) and run
`bash wp-backend-verified/rocq/verify.sh`; it writes
[rocq/rocq_report.json](./rocq/rocq_report.json). For proof iteration use
`.\tools\rocq_dev.ps1 check wp-backend <File.v>`.

Differential suite: run `bash wp-backend-verified/diff/run_diff.sh` the
same way inside `framac-dropin-src:local`.

Host QA:

```powershell
python -m pytest wp-backend-verified/tests -n 0 -q
```

Set `FRAMAC_DOCKER_TESTS=1` to also replay both runs offline in Docker.

## Differential suite

[diff/run_diff.sh](./diff/run_diff.sh) runs offline in
`framac-dropin-src:local` and writes [diff/diff_report.json](./diff/diff_report.json)
(seed 42, 5/5 parts passed):

| Part | Content | Result |
|---|---|---|
| A | C99 oracle: exact values of 40 hexadecimal and decimal constants, `uint32` shift / quotient / remainder / mask / bit identities; gcc/clang x -O0/-O2 plus ASan+UBSan | 460 lines, byte-identical, sanitizers clean |
| B | live reproducers and controls with gcc ASan+UBSan and clang `-O2` witnesses | 12/12 defects reproduced, every control correct |
| C | 36 seeded variations of the reproducers (hex literals, behaviors, `asm goto`, `goto` cycles, constructors, overloads; two fixed corner cases): live `frama-c -wp` vs execution (31 executed; 5 `over` falsified by construction) vs model | 40 verdicts, 0 soundness disagreements, 0 upstream-model / live mismatches, 19 programs where live WP is unsound |
| D | OCaml probe loaded into live WP: step ids of `Conditions.index`, `Cfloat.code_lit`, `LogicUsage.get_name` | 23 programs, 105 steps, 650 literals, 31 names, 0 disagreements with the `_upstream` model |
| E | native harness over the extracted module: oracle replay (non-vacuous completeness + soundness tacticals), defect witnesses, seeded sweeps, mutants | 12/12 witnesses, 21/21 mutants caught (14 upstream-defect + 7 standalone synthetic), 47/47 operations exercised |

## Limits

See [TCB_AUDIT.md](./TCB_AUDIT.md), section 3: the sequent model is a
finite-domain fragment; Why3 and the SMT provers are trusted; the
pipeline models are soundness-only; the termination check is
conservative; the CFG model is per function.
