# Trusted Computing Base Audit: `KernelSpec_core`

Scope: [`./rocq/`](./rocq/) (Rocq development, extraction) and [`./diff/`](./diff/) (differential campaign) of Stage 37, checked against Frama-C `35.0~~dev` (git `438c6df4c2`). Numbers below are those of [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

## 1. Proof Checker and Libraries

- Rocq 9.2.0 (`rocq-core`, `coq-core`, `rocq-stdlib` 9.2.0), Flocq 4.2.2, CompCert 3.18 (`coq-compcert`), OCaml 5.5.2, Zarith 1.14, installed by [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), whose `RUN` layers before `LABEL` are identical to the other Track B stages.
- The Reduc model reads doubles with CompCert's `Floats.Float.of_bits` and relates their exact rational value to Flocq's `B2R 53 1024` (`b2q_exact`). The bridge imports `compcert.lib.{Integers,Floats}`, `compcert.common.{Values,Memdata,Memory,AST,Events,Globalenvs}` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly; there is no mirrored CompCert definition and no `Transparent` override.

## 2. Axiom Audit

- Gate 1 rejects `Admitted`, `Axiom`, `Parameter`, `Conjecture` and `Abort` anywhere in comment-stripped sources, and `Variable`, `Hypothesis` and `Context` outside a `Section`; 0 found. Sixteen section-scoped declarations remain:
  - section `SOUNDNESS` of [`./rocq/PropertyConsolidation.v`](./rocq/PropertyConsolidation.v): the database `db`, the interpretation `tv` and the four soundness hypotheses `emit_true_sound`, `emit_false_sound`, `admitted_hold`, `unverifiable_hold`, which define a sound interpretation;
  - section `GHOST` of [`./rocq/GhostNonInterference.v`](./rocq/GhostNonInterference.v): the ghost tagging `gi` and the function environment `fe`;
  - sections `GHOST_CLIGHT`, `GHOST_MEM` and `CONSOLIDATION_CLIGHT` of [`./rocq/KernelSpecCompCertBridge.v`](./rocq/KernelSpecCompCertBridge.v): the global environment, the ghost predicates on identifiers and blocks, the composite environment, and the Clight execution of the consolidation example.

  They are discharged at `End` into explicit premises of every theorem of the section, which `Print Assumptions` confirms.
- Gate 3 prints the assumptions of all 70 Theorems ([`./rocq/Extract.v`](./rocq/Extract.v)) and accepts three classes only: 44 closed under the global context; 24 depending on the four Stdlib.Reals axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`), reached through Flocq's `B2R` in [`./rocq/ReducValue2Acsl.v`](./rocq/ReducValue2Acsl.v) and the Reduc witnesses; 2 depending on these plus CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`, both in the `ClightBigstep` theorems of the bridge (`bridge_ghost_erasure_sound`, `bridge_consolidation_clight`). Unexpected axioms: none.
- Per-file ceilings: `KernelSpecTypes`, `PropertyConsolidation`, `GhostNonInterference`, `SpecPopulate` and `KernelSpecApi` are closed; `ReducValue2Acsl` and `NegativeWitnesses` may use the Reals axioms; only `KernelSpecCompCertBridge` may use the `Events` parameters. The 61 Lemmas are not printed; every Theorem depending on them is.
- The build emits one warning, Rocq's `extraction-default-directory` notice for the `Extraction` command of [`./rocq/Extract.v`](./rocq/Extract.v), as in the other Track B stages.

## 3. Scope and Modeling Caveats

- Property consolidation is modeled on an abstract database: properties are integers, each with a kind (normal, admitted, check, unverifiable) and a list of emissions (emitter, emitted status, hypothesis list). The emitter `distinct` / `usable_emitter` machinery, the per-project state, the `Inconsistent` bookkeeping across projects and the WP-side dependency filter are not modeled. `check` properties are a consolidation kind; their exclusion from hypotheses is not modeled.
- `consolidation_sound` is relative to a *sound* interpretation (section `SOUNDNESS`): an emitter that emits `True` for a false property is outside the theorem; the theorem proves that consolidation adds no unsoundness of its own. `justified_consolidated_valid` rules out the vacuous model.
- The verified consolidation is deliberately more conservative than upstream: a dependency cycle yields `Valid_under_hyp`, even for the loop and recursion induction cycles WP builds on purpose, and dead hypotheses do not justify `Valid`. The differential campaign therefore requires live Frama-C to equal the `_upstream` models, never the verified ones.
- The ghost language of [`./rocq/GhostNonInterference.v`](./rocq/GhostNonInterference.v) is a dedicated imperative language (variables, pointer dereference, address-of, builtin writes, asm, calls, `if`, `while`), not Clight. Its link to CompCert is `bridge_ghost_erasure_sound`, which covers ghost temporaries erased at any sequence head over `ClightBigstep.exec_stmt` with `function_entry2`, and the `Mem.store` / `Mem.storebytes` frame bridges. Upstream's handling of ghost `break`, `return`, `goto` and `switch` is outside the model; the live campaign checked that upstream rejects escapes.
- The verified ghost checker rejects inline ghost loops and accepts a ghost call only to a loop-free, call-free ghost function; this is what the backward direction of `ghost_erasure_sound` needs (ghost termination). It is stricter than upstream, which accepts terminating ghost loops.
- Contract inference: `may_write` (what a function known by its prototype alone may write) is a design choice that follows C99 and the ACSL manual: globals, variadic arguments, every object reachable through pointers to non-const at any depth and through pointer fields. `infer_assigns_ptr_to_ptr` and `asm_memory_clobber` are classified `design` because upstream prints a warning; `allocates_nothing` is a latent model-level defect never reached with default options.
- Reduc: values are modeled as Eva's `Ival` (small sets, intervals with congruence) and float intervals with a NaN flag; `%.12g` is modeled as round-to-nearest-even at 12 significant digits on exact rationals (`q12`), which matches glibc's `printf` on the doubles exercised by the campaign. Pointers, `long double` and garbled mixes are not modeled. The injected status (`hyps:[]`) is treated as by-design; `reduc_inject_sound` states what it needs.

## 4. Extraction and OCaml Runtime

- Extraction uses the Zarith mapping of the other stages ([`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c)), byte-identical to `fval-verified/rocq` (gate 1). The `Extract Inductive` / `Extract Inlined Constant` directives are trusted, as is the replacement of Flocq's `BSN2B'` by the total `BSN2B`. `Q` is extracted as a record of two `Zarith_shim.z` fields (`qnum`, `qden`).
- Gate 4 checks the fresh extraction against the committed files (byte-identical, LF, ASCII) and rejects `Obj.magic`, `assert false`, `==`, `ref`, `:=`, `mutable`, `Rdefinitions` and `Classical`; gate 5 compiles it with OCaml 5.5.2 and Zarith, checks the 34-value interface against [`./rocq/KernelSpecApi.v`](./rocq/KernelSpecApi.v) and runs a smoke test that replays every live defect on the extracted upstream and verified operations.
- Ghost memories (`gmem`) are extracted as OCaml closures; the API compares them only on explicit location lists (`api_ghost_agree_on`).

## 5. Differential Campaign Trust Assumptions

- Both campaigns run offline (`--network=none`) in ephemeral containers created with `docker create`, fed with `docker cp`, and removed with `docker rm -f`; no bind mount.
- Oracle rule: live Frama-C must equal the `_upstream` models; the verified models are checked against them only where they are proved equal (acyclic, False-free graphs; programs inside the shared ghost and contract fragments) and otherwise against the C99 ground truth.
- Ground truth for the soundness defects: gcc and clang executions of the reproducers (the erased ghost programs, the Reduc values, the counterexample inputs of the property-status cases). A live soundness defect is confirmed only when Frama-C reports a status that the concrete execution contradicts.
- Statuses are read from Frama-C's `-report` and `-report-classify` output and from `Property_status` queries in a loaded module; the textual forms are part of the trusted base.
