# Stage 46: `SpecializedPlugins_core` (`specialized-plugins-verified`)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A bundle of per-plug-in models over integer locations and finite zones: automaton guards and transitions with counter ranges, zone-level statements recording what is read and written, directed graphs with reachability, loop instructions with an abstract counter, a control-flow graph whose nodes carry a statement kind and boolean flags, a type-shape enumeration for library-call specialisation, and expression types for constant folding and volatile rewriting. Operations are simplifications, transfer functions and reachability queries over these types.
>
> **Central types:** `aorai_cond` (inductive type, `8` constructors, [`SpAorai.v`](./rocq/SpAorai.v)); `aorai_automaton` (record, `6` fields, [`SpAorai.v`](./rocq/SpAorai.v)); `inout_stmt` (inductive type, `7` constructors, [`SpInoutCallgraph.v`](./rocq/SpInoutCallgraph.v)); `dgraph` (record, `2` fields, [`SpBase.v`](./rocq/SpBase.v)).
>
> **Limits of the model:**
>
> - Locations are integers and a zone is a finite list of locations. (`loc` in [`SpBase.v`](./rocq/SpBase.v))
> - Automaton guard terms have constant, variable, addition and subtraction forms. (`aorai_term` in [`SpAorai.v`](./rocq/SpAorai.v))
> - The input-output statement type records the zones read and written by each statement rather than expressions. (`inout_stmt` in [`SpInoutCallgraph.v`](./rocq/SpInoutCallgraph.v))
> - In the non-termination model a graph node carries a statement kind and boolean flags, including value-analysis reachability results supplied as inputs. (`nt_node` in [`SpNontermMisc.v`](./rocq/SpNontermMisc.v))
>
> **Operations:** `64` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `52` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `1` class A1, `10` class B, `53` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `2` of the operations that analyses call received the same arguments in every counted call. Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Formal Rocq `9.2` + CompCert `3.18` (Track B) verification, OCaml `5.5.2`
extraction, and offline 5-part differential validation of Frama-C `35.0~~dev`
(`framac-dropin-src:local`, commit `438c6df4c2`) across ten specialized
analysis and transformation plug-ins: **`Aorai`**, **`Instantiate`**,
**`ACSL-Importer`**, **`Inout`**, **`Callgraph`**, **`Loop Analysis`**,
**`Nonterm`**, **`Volatile`**, **`Security Slicing`**, and
**`Constant Propagation`**.

Design rationale and upstream audit notes are in
[../docs/PLAN_SPECIALIZED_PLUGINS_VERIFIED.md](../docs/PLAN_SPECIALIZED_PLUGINS_VERIFIED.md);
trusted computing base boundaries are documented candidly in
[./TCB_AUDIT.md](./TCB_AUDIT.md).

## Verification Summary

| Metric | Value | Source |
| --- | --- | --- |
| Track / Stack | Track B (`rocq-core 9.2.0`, `coq-flocq 4.2.2`, `coq-compcert 3.18`, `OCaml 5.5.2`, `zarith 1.14`) | [./docker/Dockerfile.rocq](./docker/Dockerfile.rocq) |
| Rocq Modules / LoC | 12 `.v` files, 12,058 LoC (max 1,444 LoC/file) | [./rocq/rocq_report.json](./rocq/rocq_report.json) |
| Proved Statements | 416 total (212 `Theorem`s + 204 `Lemma`s) | [./rocq/rocq_report.json](./rocq/rocq_report.json) |
| Axiom Audit (`Print Assumptions`) | 212/212 audited: 203 Closed, 4 Stdlib.Reals-only, 5 CompCert bridge, 0 unexpected | [./rocq/axiom_coverage.json](./rocq/axiom_coverage.json) |
| Proof & Extraction Hygiene | 0 `Admitted`, 0 warnings, 0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs | [./rocq/verify.sh](./rocq/verify.sh) |
| Exported OCaml API | 116 `api_*` operations (64 verified + 52 `_upstream`), 100% covered in Part E | [./rocq/SpecializedPluginsApi.v](./rocq/SpecializedPluginsApi.v) |
| Confirmed Live Frama-C Defects | 36 (`SP-01` .. `SP-36`, GitHub `#342` .. `#377`), 36/36 reproduced live + 36/36 controls | [./diff/diff_report.json](./diff/diff_report.json) |
| C99 Ground-Truth Oracle (Part A) | 34 `KEY=VALUE` checks, 4-way `gcc`/`clang` `-O0`/`-O2` + ASan/UBSan byte-identical | [./diff/c99_sp_oracle.c](./diff/c99_sp_oracle.c) |
| Seeded Differential Corpus (Parts C/D) | 36 programs (`seed=42`) across 6 families, 4-way + ASan/UBSan + in-process OCaml probe, 0 disagreements | [./diff/seeded_programs.py](./diff/seeded_programs.py) |
| Property Sweeps & Mutation Testing (Part E) | 480/480 seeded sweeps, 16/16 injected mutants caught (100%) | [./diff/diff_probe_extracted.ml](./diff/diff_probe_extracted.ml) |

## Rocq Module Layout

- [./rocq/SpBase.v](./rocq/SpBase.v) (700 LoC): Finite zones, byte-level memory copy/set/cmp, relational operators, 3-valued logic (`bool3`), expression non-interference, and generic finite directed graph reachability (`dg_reach`).
- [./rocq/SpAorai.v](./rocq/SpAorai.v) (1,359 LoC): Aorai guard simplification (`aorai_swap_rel`, `aorai_contradict_rel`), init-time 3-valued guard evaluation (`aorai_eval_rel_init`), range lattice (`aorai_included_range`, `aorai_join_range`), nested-loop exit composition (`aorai_exit_loops`), post-state `\old` guards, loop-invariant labels, `other` transition actions, left-associative subtraction, and synchronized instrumentation (`aorai_sync_step`).
- [./rocq/SpAoraiProof.v](./rocq/SpAoraiProof.v) (781 LoC): Soundness proofs for Aorai call/return subsumption (`aorai_positive_call_ret_sound`), DNF clause simplification (`aorai_simplify_clauses_sound`, `aorai_simplify_cond_equiv`), and full instrumentation/off-trace preservation (`aorai_instrumentation_sound`, `aorai_spec_off_trace_sound`).
- [./rocq/SpInstantiate.v](./rocq/SpInstantiate.v) (903 LoC): Instantiate specialization soundness for `memmove` (`\old` source reference), `memcpy`, `memset` alignment & `_Bool`/bitfield domains, `memcmp` unique-representation admissibility (excluding padding structs and floats), `calloc` element count & `never_allocable`, and user-function/edge-type specialization guards.
- [./rocq/SpAcslImporter.v](./rocq/SpAcslImporter.v) (1,133 LoC): ACSL-Importer `for`-loop `continue`-preserving unrolling (`acsl_importer_unroll_for_sound`), `\at(x, Pre/Init)` label & translation-unit scoping (`acsl_importer_scope_sound`), total funspec merging, terminating cyclic-include detection, and non-silent markup resolution.
- [./rocq/SpInoutCallgraph.v](./rocq/SpInoutCallgraph.v) (1,444 LoC): Inout operational inputs/outputs over non-terminating subcalls, compound initializers, volatile locations, memory dereferences, and inline `Asm`; Callgraph subgraph root retention, total service roots, fixpoint uncalled pruning, uncalled-leaf exactness, and exact call-edge counting (`cg_nb_calls_exact`).
- [./rocq/SpLoopAnalysis.v](./rocq/SpLoopAnalysis.v) (843 LoC): Loop Analysis relational negation (`loop_not_cond_exact`), affine counter store transfer under `Call`/`Asm`/`volatile`, bounded-width C integer wraparound checking (`wrap_int`), verified loop-bound computation (descending offset, `Ne` divisibility, `do-while` `+1`), and terminating region compilation (`verified_region_terminates`).
- [./rocq/SpNontermMisc.v](./rocq/SpNontermMisc.v) (1,410 LoC): Nonterm closed-cycle detection (`Loop`/`Goto`), `-nonterm-dead-code` monotonicity, `terminates \false`/recursion/UB/`_Exit` classification; Volatile typed `L_PATH` matching & `Local_init`/`const volatile`/bitfield/stub rewriting; Security Slicing 4-edge non-interference & `Pdg.Api.Top` soundness; Constant Propagation volatile/UB/heap/ZST guards and lossless IEEE-754 float formatting.
- [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (1,141 LoC): 36 `refute_buggy_*` / universally quantified `fixed_*_satisfies_spec` theorem pairs (72 theorems) for `SP-01` .. `SP-36`.
- [./rocq/SpecializedPluginsApi.v](./rocq/SpecializedPluginsApi.v) (473 LoC): Extractable 116-operation API (`64` verified + `52` `_upstream`) with 14 top-level `api_*_spec` soundness theorems.
- [./rocq/SpecializedPluginsCompCertBridge.v](./rocq/SpecializedPluginsCompCertBridge.v) (1,383 LoC): Direct bridge to upstream `coq-compcert 3.18` (`Integers`, `Floats`, `Values`, `Memory`, `Events`, `Clight`, `ClightBigstep`) proving 12 bridge theorems across Aorai, Instantiate, Inout, Constant Propagation, Nonterm, and Loop Analysis.
- [./rocq/Extract.v](./rocq/Extract.v) (488 LoC): Complete 212-theorem `Print Assumptions` audit and OCaml `5.5.2` extraction to [./rocq/extracted/specialized_plugins_core_rocq.ml](./rocq/extracted/specialized_plugins_core_rocq.ml) and [./rocq/extracted/specialized_plugins_core_rocq.mli](./rocq/extracted/specialized_plugins_core_rocq.mli).

## Confirmed Live Frama-C `35.0~~dev` Defects (`SP-01` .. `SP-36`)

Every defect below is confirmed live on `framac-dropin-src:local` (commit
`438c6df4c2`), tracked on GitHub (`Harvester57/Frama-C-verification`),
reproduced with paired controls in [./diff/live/manifest.json](./diff/live/manifest.json),
and refuted/fixed in [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v):

| ID | GitHub Issue | Plug-in | Failure Class | Summary |
| --- | --- | --- | --- | --- |
| `SP-01` | `#342` | `aorai` | Soundness | `swap_rel` flips relation without swapping operands, turning `x < y && x <= y` into `TFalse` |
| `SP-02` | `#343` | `aorai` | Soundness | `simplifyClauses` mistakes `negativeClause` for clause negation, collapsing XNOR to `TTrue` |
| `SP-03` | `#344` | `aorai` | Soundness | `positiveCallOrRet` inverts subsumption between `TCall(kf, None)` and `TCall(kf, Some b)` |
| `SP-04` | `#345` | `aorai` | Soundness | `isCrossableAtInit` inverts inequalities/`LNot`; `eval_term_at_init` folds volatile/extern globals |
| `SP-05` | `#346` | `aorai` | Soundness | `included_range` inverts `<=` on `Unbounded` ranges during dataflow join |
| `SP-06` | `#347` | `aorai` | Soundness | `doEdge`/`set_call_state` exit only innermost loop, corrupting nested loops with early exit into `requires \false` |
| `SP-07` | `#348` | `aorai` | Soundness | Emits post-state guard without `\old` on mutated metavars and hardcodes `Pre` label in loop invariants |
| `SP-08` | `#349` | `aorai` | Soundness | `add_default_trans` drops actions on `other` transitions; `yaparser.mly` parses subtraction right-associatively |
| `SP-09` | `#350` | `aorai` | Soundness / Crash | `-aorai-spec-off` emits unconditional `aorai_reject`, incomplete `assigns`/`\from`, and `PArrget`/parser/pebble crashes |
| `SP-10` | `#351` | `instantiate` | Soundness | `memmove` postcondition omits `\old(...)` on `src`, letting WP prove false assertions on overlapping copies |
| `SP-11` | `#352` | `instantiate` | Soundness | `memset` omits `aligned_end` on `char[N]` and emits out-of-range `0xFF` values for `_Bool` and unsigned bitfields |
| `SP-12` | `#353` | `instantiate` | Soundness | `memcmp` postcondition `\result == 0 <==> s1[j] == s2[j]` unsound on padding structs and IEEE-754 floats |
| `SP-13` | `#354` | `instantiate` | Soundness | `calloc` quantifies over `0 <= j < num` instead of `(num*size)/sizeof(T)`; `never_allocable` uses `&&` instead of `||` |
| `SP-14` | `#355` | `instantiate` | Soundness / Crash | Hijacks user-defined stdlib functions, divides by zero on empty structs, and crashes on FAM/funptr/`Of_null` |
| `SP-15` | `#356` | `acsl-importer` | Soundness | `-acsl-import-unroll-loop-conditions` breaks `continue` inside `for` loops |
| `SP-16` | `#357` | `acsl-importer` | Soundness | `\at(x, Pre/Init)` ignores label and TU scoping, capturing shadowing locals/formals and foreign static globals |
| `SP-17` | `#358` | `acsl-importer` | Crash / Hang | Crashes on duplicate `terminates`/`decreases` and leaked C labels, hangs on cyclic include, silently drops `call 0` |
| `SP-18` | `#359` | `inout` | Soundness | `store_non_terminating_subcall` subtracts `over_outputs_d` instead of `under_outputs_d`, dropping conditional inputs |
| `SP-19` | `#360` | `inout` | Soundness | Scalar-array `CompoundInit` discards folded reads; large struct-array `CompoundInit` marks padding as sure outputs |
| `SP-20` | `#361` | `inout` | Soundness | Adds volatile writes to `under_outputs_d`, erasing subsequent volatile reads from operational inputs |
| `SP-21` | `#362` | `inout` | Soundness | `derefs` ignores offsets/callees and flags `AddrOf`/`SizeOfE`; inline `Asm` outputs/inputs ignored or misclassified |
| `SP-22` | `#363` | `callgraph` | Soundness / Crash | `Subgraph.Make.compute` omits leaf roots and crashes on excluded `-cg-roots` / absent `-cg-service-roots` |
| `SP-23` | `#364` | `callgraph` | Soundness / Spec | Broken `-cg-no-uncalled-leaf` & non-fixpoint pruning, `Uses.nb_calls` divides by 2, `-eva -cg-no-services` drops `.dot` |
| `SP-24` | `#365` | `loop_analysis` | Soundness | `Binary.not_cond` mis-negates `<` to `>` and `<=` to `>=`, dropping the equality boundary |
| `SP-25` | `#366` | `loop_analysis` | Soundness | Ignores `Call`/`Asm`/volatile counter updates and erases C integer width, signedness, and wraparound |
| `SP-26` | `#367` | `loop_analysis` | Soundness | Wrong offset sign on descending loops, `Ne` divisibility bypass, and `do-while` off-by-1 under-report |
| `SP-27` | `#368` | `loop_analysis` | Hang / Crash | `region_analysis.ml:163` typo `N.Set.mem n tset` instead of `pred` causes infinite recursion on unreachable loop |
| `SP-28` | `#369` | `nonterm` | Soundness | Misses `goto`-based infinite loops and `-nonterm-dead-code` silences unreachable return warnings |
| `SP-29` | `#370` | `nonterm` | Soundness / Spec | Ignores `terminates \false` specs and infinite recursion with `assigns`, misclassifies UB alarms, omits `_Exit` |
| `SP-30` | `#371` | `volatile` | Soundness | `L_PATH` conflates `p` and `*p` without type checking and drops array indices/pointer offsets |
| `SP-31` | `#372` | `volatile` | Soundness / Crash | Omits `Local_init` hooks, misses `const volatile` registers, crashes on bitfields/stubs, emits ill-typed calls |
| `SP-32` | `#373` | `security_slicing` | Soundness | Omits address dependencies and `Todolist.add` drops `InCtrl` entry nodes, severing interprocedural control flow |
| `SP-33` | `#374` | `security_slicing` | Soundness / Crash | Crashes on `Pdg.Api.Top` in `impact_analysis`, drops all taint on `Top` in slices, and CLI flag is dead code |
| `SP-34` | `#375` | `constant_propagation` | Soundness | Eliminates volatile reads in absorbing ops and `volatile T *` dereferences |
| `SP-35` | `#376` | `constant_propagation` | Soundness | Truncates IEEE-754 double to 12 digits (flipping runtime result) and emits undeclared `inf`/`-inf` |
| `SP-36` | `#377` | `constant_propagation` | Soundness / Crash | Folds UB/alarm-filtered values, replaces `malloc` with static globals in `-scf-logic`, and crashes on ZST |

## Reproducing Offline

1. **Rocq verification & extraction (6/6 gates offline)**:
   Run [./rocq/verify.sh](./rocq/verify.sh) inside the offline Track B image
   built from [./docker/Dockerfile.rocq](./docker/Dockerfile.rocq).
2. **5-part differential suite (offline)**:
   Run [./diff/run_diff.sh](./diff/run_diff.sh) inside `framac-dropin-src:local`
   (`--network=none`) to regenerate [./diff/diff_report.json](./diff/diff_report.json).
3. **Host QA test suite**:
   Run `python -m pytest specialized-plugins-verified/tests -n 0` from the
   repository root (see [./tests/test_specialized_plugins_verified.py](./tests/test_specialized_plugins_verified.py)).
