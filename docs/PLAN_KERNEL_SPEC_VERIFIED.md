# Verification Plan: `KernelSpec_core` (`kernel-spec-verified/`)

## 1. Objective

Stage 37 verifies the Frama-C kernel trust glue that every analyzer depends on. A soundness bug in any of these four subsystems affects every downstream plug-in (Eva, WP, RTE, E-ACSL) at once:

1. **Property-status consolidation**: per-call-site precondition statuses and report classification.
2. **Ghost-code non-interference**.
3. **Automatic contract population**: `assigns`, `allocates` and inline-asm contracts.
4. **Eva-to-ACSL hypothesis injection** by the `reduc` plug-in.

**Upstream under test.** Frama-C `35.0~~dev`, git `438c6df4c2`, image `framac-dropin-src:local` (source at `/home/opam/frama-c`).

**Stack.** Track B: Rocq `9.2.0`, Flocq `4.2.2`, CompCert `3.18`, OCaml `5.5.2`, Zarith `1.14`, built in the image `kernel-spec-rocq:local` from [`../kernel-spec-verified/docker/Dockerfile.rocq`](../kernel-spec-verified/docker/Dockerfile.rocq). Its `RUN` layers are identical to those of the Stage 35 image.

**Audited upstream files** (8,567 LoC):

| Subsystem | Files |
| --- | --- |
| Status consolidation and report | `src/kernel/services/ast_data/{property_status,statuses_by_call,property,annotations}.ml`; `plugins/report/src/*.ml` |
| Ghost non-interference | `src/kernel/internals/typing/{ghost_accesses,ghost_cfg}.ml` |
| Contract population | `src/kernel/internals/typing/{populate_spec,infer_assigns,allocates,asm_contracts}.ml` |
| Reduc | `plugins/reduc/src/*.ml` |

## 2. Upstream Audit Findings

### Property status

**Lattice.**
- Emitted statuses: `True`, `False_if_reachable`, `False_and_reachable`, `Dont_know`.
- Local status: `Never_tried`, `Best (status, emitters)`, or `Inconsistent {valid; invalid}`.
- Consolidated statuses: `Never_tried`, `Considered_valid`, `Valid`, `Valid_under_hyp`, `Unknown`, `Invalid`, `Invalid_under_hyp`, and the three `*_but_dead` variants and `Inconsistent`.

**Rules used in consolidation.**

| Function | Location (ml) | Behavior |
| --- | --- | --- |
| `reduce_hypothesis_status` | 824-842 | `Considered_valid` becomes `Valid`; the `*_but_dead` statuses become `Valid_but_dead` |
| `hypotheses_conjunction` | 851-894 | a dead hypothesis counts as valid |
| `choose_best_emitter` | 897-950 | `Valid` + `Invalid_but_dead` gives `Inconsistent` |
| `merge_hypotheses_and_local_status` | 969-1046 | combines the two |

**Memoization and cycles.** `memo_consolidated` (ml:1125-1235) checks the memo table first, then the visited set.
- A property met again on the current path is consolidated from its local status only (`consolidate_of_local_when_cycle`, ml:1056): `True` becomes `Considered_valid`.
- Every result, including results computed under that cycle assumption, is stored in the persistent memo table that later queries reuse.
- Cycle legality (`Valid_cycles`) is unused; the check is commented out at ml:1134-1166.

**Kinds and call sites.**
- `admit` is `Considered_valid`.
- `check` properties are never used as hypotheses. The kernel does not enforce this; WP's dependency builder does.
- `Statuses_by_call` conjoins the precondition instances of the syntactic direct call sites only (statuses_by_call.ml:106-124).

**Report** (dump.ml:60-77, classify.ml:381-390).
- `*_but_dead` is classified `PROVED`.
- `Invalid_under_hyp` is classified `PENDING`, the same as `Valid_under_hyp`. It is then classified by its pending hypotheses, and an untried hypothesis falls to the default `SKIP`.

### Ghost code

**`Ghost_accesses`** checks:
- ghost well-formedness of types (`is_wellformed_ghost`);
- pointer casts that change pointee ghostness;
- writes to non-ghost lvalues in ghost code;
- non-ghost calls from ghost code.

Two cases are not checked:
- Calls to compiler builtins (`Ast_info.is_frama_c_builtin`) are accepted, and their arguments are not checked for writes (ml:77-81, 155-211).
- Inline asm is not inspected (`get_lvalue`, ml:64-67).

**`Ghost_cfg`** compares the CFG with and without ghost code, but it skips ghost functions entirely (ml:157). Ghost termination is checked nowhere.

### Generated contracts

- **Clause generation.** `Populate_spec` generates clauses lazily, only for the clauses that callers request. WP requests exits, terminates and assigns; the other plug-ins request assigns only. No plug-in requests allocates.
- **`Infer_assigns.from_prototype_vi`** misses several writes:
  - it drops `T **` formals;
  - it assigns only `*p` for `T *` and only `*(p + (0 ..))` for `char *` and `void *`;
  - it ignores varargs, globals and pointer fields.

  These generated clauses come with the `annot:missing-spec` warning.
- **`Asm_contracts`** treats a `"memory"` clobber as a warning only, so `"r"(&x)` contributes no assigned location.

### Reduc

- **Collection.** `Collect` annotates every statement of an alarm's function up to the alarm.
- **Translation** (`Value2acsl`):
  - interval and small-set integers are translated exactly;
  - a congruence becomes `t % m == r`, using truncated `%`;
  - a float interval becomes real literals printed by `Floating_point.pretty` (`"%.12g"`, rounded to nearest), and WP reads that literal (`Cfloat.ml:179`);
  - a possibly-NaN value becomes `\false` (`value2acsl.ml:56`).
- **Status.** Every annotation is an `assert` emitted `True` with `~hyps:[]` by an emitter with no correctness options (`misc.ml:31`).

## 3. Architecture and Proof Plan

| File | Content | Main theorems |
| --- | --- | --- |
| [`../kernel-spec-verified/rocq/KernelSpecTypes.v`](../kernel-spec-verified/rocq/KernelSpecTypes.v) | status lattice, property databases, report categories, ghost-tagged language, prototypes and asm operands, Eva values and ACSL predicates | none (types) |
| [`../kernel-spec-verified/rocq/PropertyConsolidation.v`](../kernel-spec-verified/rocq/PropertyConsolidation.v) | shared rule functions; verified `cons_v` (cycle = `Unknown`, no memo); faithful `cons_up` (memo + cycle assumption + dead filter); dump, classify, call-site proxy | `consolidation_sound`, `justified_consolidated_valid`, `false_reachable_reported`, `classify_sound`, `dump_valid_exact`, `callsite_proxy_sound`, `proxy_direct_agree` |
| [`../kernel-spec-verified/rocq/GhostNonInterference.v`](../kernel-spec-verified/rocq/GhostNonInterference.v) | ghost language with pointer variables, builtin writes, asm, and ghost calls; verified and upstream checkers; fuel-based semantics; erasure | `ghost_check_sound`, `ghost_terminates`, `ghost_erasure_sound` (both directions), `ghost_check_refines_upstream` |
| [`../kernel-spec-verified/rocq/SpecPopulate.v`](../kernel-spec-verified/rocq/SpecPopulate.v) | frame semantics of a prototype; upstream and verified `infer_assigns`; `-generated-spec-mode` table; allocates; asm contracts | `inferred_assigns_sound`, `populate_assigns_sound`, `allocates_sound`, `asm_contract_sound`, `asm_no_clobber_agree` |
| [`../kernel-spec-verified/rocq/ReducValue2Acsl.v`](../kernel-spec-verified/rocq/ReducValue2Acsl.v) | binary64 doubles as exact rationals (Flocq); `q12` ("%.12g"); concretization; predicate semantics; upstream and verified `value2acsl`; injection into the property graph | `b2q_exact`, `value2acsl_sound`, `congruence_pred_sound`, `float_bound_exact`, `reduc_inject_sound`, `reduc_inject_acyclic` |
| [`../kernel-spec-verified/rocq/KernelSpecApi.v`](../kernel-spec-verified/rocq/KernelSpecApi.v) | 34 flat `api_*` operations (24 verified + 10 `_upstream`) | none |
| [`../kernel-spec-verified/rocq/NegativeWitnesses.v`](../kernel-spec-verified/rocq/NegativeWitnesses.v) | `WITNESS` catalog; a `refute_buggy_*` / `fixed_*_satisfies_spec` pair for each entry | 12 pairs + companions |
| [`../kernel-spec-verified/rocq/KernelSpecCompCertBridge.v`](../kernel-spec-verified/rocq/KernelSpecCompCertBridge.v) | CompCert 3.18 bridges (see below) | `bridge_ghost_erasure_sound` and the other `bridge_*` theorems listed below |
| [`../kernel-spec-verified/rocq/Extract.v`](../kernel-spec-verified/rocq/Extract.v) | `Print Assumptions` for every Theorem; OCaml extraction | none |

The bridges in `KernelSpecCompCertBridge.v` cover:
- ghost erasure over `ClightBigstep.exec_stmt` with `function_entry2`;
- ghost and non-ghost memory frames (`Mem.store` / `Mem.storebytes`, `assign_loc`);
- `assigns` frames;
- `Int.mods` truncation;
- the `1.0/3.0` and `1e308` doubles against their "%.12g" literals;
- NaN comparison;
- consolidation over concrete Clight executions.

**Semantics of the soundness statements.**

- **Consolidation.**
  - An interpretation `tv` is *sound* for a database when:
    - every `True` emission entails its property from its hypotheses;
    - every `False*` emission entails the property's negation from its hypotheses;
    - admitted properties, and unverifiable properties without status, hold.
  - `consolidation_sound`: for every sound interpretation, `Valid` / `Considered_valid` entail the property and `Invalid` its negation. A cycle never justifies `Valid`.
  - `justified_consolidated_valid` rules out a vacuous consolidation: every height-bounded justification with fuel at least its height is consolidated valid.
- **Ghost.** `ghost_erasure_sound` is two-way:
  - Every terminating instrumented execution is matched by the erased program from any state that agrees on non-ghost memory, with the same final non-ghost memory.
  - Conversely, every terminating erased execution is matched by the instrumented one. This direction uses ghost termination, which the verified checker guarantees: ghost code is loop-free and calls only loop-free, call-free ghost functions.
- **Contracts.** `may_write` is what a function known only by its prototype may write: globals, varargs memory, every object at any offset reached through pointers to non-const, and memory reached through pointer fields. The verified clause covers all of it.
- **Reduc.** For every concrete value in `gamma(a)`, the verified predicate holds, with floats compared by their exact rational value. That value equals Flocq's `B2R` (`b2q_exact`). A NaN-possible value gives `\is_NaN(t) || range`, and a congruence gives `(t - r) % m == 0`.

**Design choices of the verified models** (all conservative):
- A dependency cycle consolidates to `Valid_under_hyp`, including WP's loop and recursion induction cycles that upstream accepts by design.
- Dead hypotheses do not justify `Valid`.
- Inline ghost loops are rejected.
- A prototype gets no `allocates` clause.
- A `"memory"` clobber gives `assigns \everything`.

**Oracle rule of the differential campaign.** Live Frama-C must equal the `_upstream` models exactly. The verified models are sound refinements: they equal upstream on acyclic, False-free graphs and inside the shared fragments, and are never required to equal live.

## 4. Live Defects Refuted and Reproduced

All live defects are reproduced on Frama-C `35.0~~dev` (git `438c6df4c2`). Each one is refuted by a `refute_buggy_<stem>` / `fixed_<stem>_satisfies_spec` pair in `NegativeWitnesses.v`, and reproduced with a sound control in `kernel-spec-verified/diff/live/`.

| Stem | Class | Issue | Upstream location | Failure |
| --- | --- | --- | --- | --- |
| `cycle_memo_order` | bug (soundness) | [#212](https://github.com/Harvester57/Frama-C-verification/issues/212) | `property_status.ml:1052-1059, 1125-1135` | WP assertion that fails on iteration 2 is `[Valid]`; the status depends on query order |
| `classify_invalid_under_hyp` | bug (soundness) | [#213](https://github.com/Harvester57/Frama-C-verification/issues/213) | `classify.ml:381-390, 446` | assertion Eva proves invalid is absent from `-report-classify` |
| `callsite_fptr_proxy` | bug (soundness) | [#214](https://github.com/Harvester57/Frama-C-verification/issues/214) | `statuses_by_call.ml:106-124` | callee `requires` is `Valid` under WP although `fp(-1)` violates it |
| `false_reachable_dead` | bug (soundness, API level) | [#215](https://github.com/Harvester57/Frama-C-verification/issues/215) | `property_status.ml:1002-1024` | hypothesis-free `False_and_reachable` is consolidated `Invalid_but_dead` |
| `ghost_builtin_write` | bug (soundness) | [#222](https://github.com/Harvester57/Frama-C-verification/issues/222) | `ghost_accesses.ml:64-81, 155-211` | ghost `__builtin_memset(&x, ...)` accepted; WP proves an assertion and a division RTE that crash the erased program |
| `ghost_nonterm_call` | bug (soundness) | [#223](https://github.com/Harvester57/Frama-C-verification/issues/223) | `ghost_cfg.ml:157` | non-terminating ghost call makes real code `Dead` for Eva; the erased program crashes |
| `reduc_nan_false` | bug (soundness) | [#224](https://github.com/Harvester57/Frama-C-verification/issues/224) | `value2acsl.ml:53-62`, `misc.ml:31` | NaN-possible value injected as `assert \false` (Valid); WP proves anything |
| `reduc_float_bound_inward` | bug (soundness) | [#225](https://github.com/Harvester57/Frama-C-verification/issues/225) | `value2acsl.ml:25`, `logic_const.ml:181-184` | `%.12g` bound excludes the value; WP proves false checks and discharges a real division-by-zero alarm |
| `reduc_congruence_negative` | bug (soundness) | [#226](https://github.com/Harvester57/Frama-C-verification/issues/226) | `value2acsl.ml:43-51` | `x % 4 == 1` excludes `-399`; WP proves a check false on the first iteration |
| `infer_assigns_ptr_to_ptr` | design (warned) | none | `infer_assigns.ml:25-28, 97-105` | `assigns \nothing` generated for `int **`; WP proves a false assertion |
| `asm_memory_clobber` | design (warned) | none | `asm_contracts.ml:128-136, 194` | `"memory"` clobber yields `assigns \nothing` (status stays Partial) |
| `allocates_nothing` | design | none | `populate_spec.ml:582-591` | acsl and frama-c modes would generate `allocates \nothing` for prototypes (never requested) |

**Rejected candidates**, observed live but not defects:
- `check` used as a hypothesis;
- a vacuous `Valid` for functions without callers;
- `Valid` + `Invalid` without `Inconsistent` (it is reported `Unsound`);
- ghost writes through casts, unions, non-ghost pointers or ghost-function arguments, and ghost `break` / `return` / `goto` / `switch` (all rejected live);
- Reduc integer extremes, `-0.0`, bit-fields, and dead code.

Reduc's `~hyps:[]` status follows Eva's blocking semantics and is treated as by-design.

## 5. Verification Gates

1. **Source hygiene.** Zero `Admitted` / `Axiom` / `Parameter` / `Abort`. Section variables only. ASCII, LF, no tabs. At most 1,500 lines per file. No solver caches or build outputs. Shims byte-identical to `fval-verified/rocq/`.
2. **Clean build.** Offline `dune build -j 4` against Stdlib, Flocq and compcert.
3. **Assumption audit.** `Print Assumptions` for every Theorem, in three classes: closed; Stdlib.Reals only; Reals + CompCert `Events` parameters. Each file is capped at its allowed class.
4. **Extraction hygiene.** Zero `Obj.magic`, `assert false`, `==`, mutable state, `Rdefinitions` or `Classical`. Fresh extraction byte-identical to the committed `extracted/`.
5. **OCaml compile and smoke.** Zarith and Float shims plus the extracted code; the 34-op interface checked against `KernelSpecApi.v`; a smoke test replaying every live defect on the extracted code.
6. **Negative witnesses and report.** `WITNESS` catalog versus `refute_*` / `fixed_*` theorems, and every `bug` witness confirmed live in `diff_report.json`.

## 6. Shipped Results and Plan Deviations

Recorded at the end of the stage in [`../kernel-spec-verified/README.md`](../kernel-spec-verified/README.md) and [`../kernel-spec-verified/TCB_AUDIT.md`](../kernel-spec-verified/TCB_AUDIT.md).

**Plan deviations.**
- **Ghost semantics.** The ghost model is a dedicated imperative language, not full Clight. Its link to Clight is the bridge theorem `bridge_ghost_erasure_sound`, which covers ghost temporaries erased at any sequence head, and the memory-frame bridges. Calls, `switch` and `goto` in the Clight fragment are left to the model language; upstream rejects ghost control-flow escapes correctly.
- **`check` / `admit`.** These kinds are modeled as consolidation kinds. The model does not cover the WP-side dependency filter.
