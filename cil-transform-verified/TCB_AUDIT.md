# Trusted Computing Base Audit: `CilTransform_core`

Scope: [`./rocq/`](./rocq/) (Rocq development, extraction) and [`./diff/`](./diff/) (differential campaign) of Stage 41, checked against Frama-C `35.0~~dev` (git `438c6df4c2`). Numbers below are those of [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

## 1. Proof Checker and Libraries

- Rocq 9.2.0 (`rocq-core`, `coq-core`, `rocq-stdlib` 9.2.0), Flocq 4.2.2, CompCert 3.18 (`coq-compcert`), OCaml 5.5.2, Zarith 1.14, installed by [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), whose `RUN` layers before `LABEL` are identical to the other Track B stages.
- The bridge [`./rocq/CilTransformCompCertBridge.v`](./rocq/CilTransformCompCertBridge.v) imports `compcert.lib.{Integers,Floats}`, `compcert.common.{Values,Memory,AST,Events,Globalenvs}` and `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` directly; there is no mirrored CompCert definition and no `Transparent` override.

## 2. Axiom Audit

- Gate 1 rejects `Admitted`, `Axiom`, `Parameter`, `Conjecture` and `Abort` anywhere in comment-stripped sources, and `Variable`, `Hypothesis` and `Context` outside a `Section`; 0 found. The section-scoped declarations are the type environment `tenv`, the call oracle `oracle`, the temporary allocator `tmp`, the labels of the unrolling and single-return transformations, and, in the bridge, the Clight `function_entry` parameter and global environment. They are discharged at `End` into explicit premises of every theorem of their section, which `Print Assumptions` confirms.
- Gate 3 prints the assumptions of every Theorem ([`./rocq/Extract.v`](./rocq/Extract.v)) and accepts three classes only. Every Theorem outside the bridge is closed under the global context. In the bridge:
  - three depend on the four Stdlib.Reals axioms (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic`), reached through CompCert's `Cop.sem_cast` (which covers float casts): `bridge_cond_tresult_cast`, `bridge_bool_cast_conv` and `bridge_bool_store_2`;
  - three depend on these plus CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`, reached through `ClightBigstep.exec_stmt`: `bridge_and_short_circuit`, `bridge_and_right` and `bridge_unroll_once`.

  Unexpected axioms: none.
- Per-file ceilings: every file is closed except [`./rocq/CilTransformCompCertBridge.v`](./rocq/CilTransformCompCertBridge.v), the only file allowed the Reals axioms and the `Events` parameters. Lemmas are not printed; every Theorem depending on them is.
- The build emits one warning, Rocq's `extraction-default-directory` notice for the `Extraction` command, as in the other Track B stages. The nested-inductive scheme warning of `CtLang.stmt` is disabled locally (`Set Warnings "-register-all"`).

## 3. Scope and Modeling Caveats

- `CtLang` is a model of the CIL statements, not of the Frama-C AST:
  - Scalars and arrays are integer-valued.
  - Memory is `ident -> Z -> Z`.
  - Pointers, floating-point values, structures and `volatile` are not modeled.
  - External calls are events with an oracle result.
  - The interpreter is fuel-bounded, so every preservation theorem is a forward simulation of terminating, defined executions. Since the semantics is deterministic, this also determines the transformed program's result.
  - `goto` targets a label of an enclosing block (forward or backward). Jumps into a nested block are not modeled; CIL's `__Cont` labels and the unrolled copies stay inside this fragment.
- The lowering model `CtLower` covers assignments whose right-hand side combines pure expressions, conditionals, calls and `&&` / `||`, plus compound assignment and postfix increment. Integer constants are assumed to be typed by `cabs2cil` (a literal fits its kind). Integer kinds follow the `x86_64` machdep with signed plain `char`. Signed narrowing is gcc's modular reduction (implementation-defined, C99 6.3.1.3p3). Signed overflow in an operation is undefined and yields `None`.
- Evaluation order: the source semantics evaluates left to right, the order `cabs2cil` emits. Unspecified orders (C99 6.5p3, 6.5.2.2p10) are kept out of the theorems and of the seeded programs.
- `CtUnrollAnnot`, `CtInline`, `CtSpecialFloat` and `CtSwitch` model the parts of the passes that the defects touch, at the level of the data they transform:
  - traces of loop-head states for `LoopEntry` and invariants;
  - label environments for `\at(e, Pre)`;
  - contracts with predicate-valued `assumes` / `requires` and `assigns` sets;
  - label lists of switch statements.

  ACSL terms are integer-valued; the special-float classification of an `ensures` clause is an input flag of the behavior.
- `CtMerge` models linking at the level of global declarations (name, `static` flag, definition) and references:
  - Alpha renaming is the injective name space `MStat i x` / `MExt x`. The printed suffixes of `alpha.ml` and their freshness against user names were checked live by the S1 audit and the Part C programs, not proved.
  - Type, contract and inline-function merging are not modeled. The multi-file probes of Part C exercise type and prototype merging live (struct layouts, enums, typedefs, prototypes); cross-TU contract merging was audited only.
  - Frama-C rejects an initialized definition in one unit combined with a tentative definition in another ("has different initializer"). `resolve_sep` and `gcc -fcommon` accept that combination, so the Part D linking generator excludes it. This is a design difference, not a defect.
  - `rmtmps_sound` is about the closure that the converged keep-set computation reports.
- `CtScoped` models the hidden objects of the lowering as temporaries written where `cabs2cil` emits them: the VLA size (`__lengthof_`), the compound-literal local and the result of a statement expression. Allocation of the VLA (`__fc_vla_alloc`) and the storage of the literal are not modeled, and their lifetime is the scope of the temporary. `CtClone` models `clone.ml` as an injective renaming of variables (global functions keep their names), and `filter.ml` for one selection criterion: dropping the stores to unobserved variables. Other selections are the responsibility of the plug-in that computes them.
- Verified models are deliberately more conservative than upstream where a defect is involved:
  - the conversion to the conditional's type is always emitted;
  - `_Bool` collapses are refused;
  - `default` statements are dispatched last;
  - `LoopEntry` is rebound in the residual loop;
  - invariants are checked at every unrolled head;
  - `Pre` is rebound and callee `requires` are kept on inlining;
  - removed special behaviors are excluded with `!assumes`, and default frames are kept.

  The differential campaign therefore compares live Frama-C with the `_upstream` models, and the verified models with the C99 ground truth.

## 4. Extraction and OCaml Runtime

- Extraction uses the Zarith mapping of the other stages ([`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml), [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c)), byte-identical to `fval-verified/rocq` (gate 1). The `Extract Inductive` / `Extract Inlined Constant` directives are trusted; `nat` is extracted to OCaml `int`.
- Gate 4 checks the fresh extraction against the committed files (byte-identical, LF, ASCII). It rejects `Obj.magic`, `assert false`, `==`, `ref`, `:=`, `mutable`, `Rdefinitions` and `Classical`.
- Gate 5 compiles the extraction with OCaml 5.5.2 and Zarith, checks the interface against [`./rocq/CtApi.v`](./rocq/CtApi.v), and runs a smoke test that replays every live defect on the extracted upstream and verified operations.
- Memories, label environments and contract predicates are extracted as OCaml closures. The API observes memories only on explicit variable lists.

## 5. Differential Campaign Trust Assumptions

- Every run is offline (`--network=none`) in an ephemeral container created with `docker create`, fed with `docker cp` and removed with `docker rm -f`; no bind mount is used.
- Ground truth for the miscompilation defects is gcc and clang executing the original programs, against the same compilers executing `frama-c -print -ocode` output. Analyzer defects (Eva, WP) are confirmed only when a reported status contradicts a concrete execution, and every reproducer has a control that agrees.
- Statuses are read from Frama-C's `-report` output and from the Eva and WP logs. The printed forms of the AST are part of the trusted base of Part D.
- Out-of-scope candidate recorded and not filed: with `-warn-special-float none`, Eva reports `assert n == n` invalid for a NaN `n` while WP proves it. This is an Eva/WP disagreement on the ACSL meaning of float equality, outside the kernel transformations of this stage.
