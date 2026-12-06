# Architecture & Verification Plan: Formally Verified `RichEngine_core` (`rich-engine-verified/`)

> **Status: COMPLETED (Shipped in [`../rich-engine-verified/`](../rich-engine-verified/README.md))**
>
> Every phase below has been implemented, formally proved, audited, and validated offline against live Frama-C `34.0~beta` Eva (with and without the octagon domain) and a four-way `gcc`/`clang` C99 oracle. See [`../rich-engine-verified/README.md`](../rich-engine-verified/README.md) and [`../rich-engine-verified/TCB_AUDIT.md`](../rich-engine-verified/TCB_AUDIT.md) for the authoritative shipped report, and Section 3 below for the deviations from this plan.

---

## 0. Goal

`RichEngine_core` deepens the verified Eva stack beyond [`../engine-verified/`](../engine-verified/README.md) in three directions:

1. **Rich memory.** A memory model whose cells carry pointers and IEEE-754 floats as well as integers (`RichOffsetmap`, `RichModel`), where `Engine_core` stores integer content only.
2. **Rich statements.** Interprocedural `Scall` (direct calls, bounded call depth, parameter and return passing, sound top fallback for recursion beyond the bound and for unknown callees), precise `Sswitch`, composite `Efield` over `Tstruct` / `Tunion`, pointer subtraction (`MinusPP`) and precise pointer comparisons.
3. **Reduced product.** A verified product of the value state with [`Octagons_core`](../octagons-verified/README.md), used in guards, assignments and loop fixpoints.

It is proved against upstream CompCert `3.18` `compcert.cfrontend.Clight` and `compcert.cfrontend.ClightBigstep` with zero manual Clight mirrors, on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md), and reuses the seven sibling theories read-only.

---

## 1. Architecture (`rich-engine-verified/`)

### 1.1 Design decisions

1. **Stack and staging.** [`../rich-engine-verified/docker/Dockerfile.rocq`](../rich-engine-verified/docker/Dockerfile.rocq) differs from the `Engine_core` image only in its `LABEL` (image `rich-engine-rocq:local`). The theory `RichEngineVerified` declares `(theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified OctagonsVerified ModelVerified EngineVerified)` and is built in an isolated staging workspace with unmodified copies of the seven sibling theories. The three shims are byte-identical copies of [`../fval-verified/rocq/`](../fval-verified/README.md).
2. **Reuse, not duplication.** Values are `CvalueVerified` values, alarm sets and alarm keys are those of `EngineVerified`, the octagon is `OctagonsVerified`. No sibling `.v` file is edited.
3. **Typed cells.** `RichOffsetmap` stores slices of typed cells (offset, count, chunk, value-or-uninitialized). A load is precise when the read chunk matches cells that cover it; any other overlap is answered by top. A store at one known offset is a strong update that kills the overlapped slices (`rom_update_strong`); a store at an offset interval is a weak update (`rom_update_weak`); a store through a top pointer havocs the memory.
4. **Frames.** `RichModel` maps bases to blocks with a size; `rm_alloc` models `function_entry2` (one block per local), `rm_free` removes the frame bases at function exit and marks stored pointers to them as escaping.
5. **Definedness flag.** Every abstract value carries a boolean "surely defined" flag, because Clight copies `Vundef` without getting stuck. The flag is the only alarm-related fact that is proved; the alarm set is computed data.
6. **Calls.** The callee type comes from its declaration (`rich_sigs`), the analysis descends into the callee body with a call-depth fuel (`rq_depth`); at fuel `0`, for an unknown callee, an indirect call or an arity mismatch the result is the top fallback (top memory, top value, all alarms).
7. **Switch.** `rt_ls` threads a fall-through state through the labeled statements, and joins the entry states of the cases selected by the abstract scrutinee.
8. **Product.** `OctProduct` pairs the temporaries of a function with an octagon over them. Guards between two temporaries constrain the octagon and the intervals of the compared temporaries are pushed into it; assignments `x = y + c` / `x = y - c` whose value is known not to wrap update it; the octagon is pulled back into the intervals after guards and at loop heads. The octagon is local to one function activation.
9. **API.** A non-dependent `RICH_ENGINE_CORE` API over an own AST (`rtype`, `rexpr`, `rstmt`, `rich_fun`, `rich_prog`) translated to Clight by verified translators, with the entry points `rich_analyze` / `rich_main` and plain-data observables.

### 1.2 Axiom footprint

Three classes, as in `Engine_core`: `Closed under the global context`; the 4 standard `Stdlib.Reals` axioms (statements over `Clight.eval_expr` or `Mem.mem`); those 4 axioms plus `Events.external_functions_sem` and `Events.inline_assembly_sem`, which CompCert `3.18` itself declares (statements over `ClightBigstep`). No axiom of our own.

### 1.3 Proof stack

1. [`../rich-engine-verified/rocq/RichMemTypes.v`](../rich-engine-verified/rocq/RichMemTypes.v): types and concretizations.
2. [`../rich-engine-verified/rocq/RichOffsetmap.v`](../rich-engine-verified/rocq/RichOffsetmap.v), [`../rich-engine-verified/rocq/RichModel.v`](../rich-engine-verified/rocq/RichModel.v): the memory.
3. [`../rich-engine-verified/rocq/OctProduct.v`](../rich-engine-verified/rocq/OctProduct.v): the reduced product.
4. [`../rich-engine-verified/rocq/RichEval.v`](../rich-engine-verified/rocq/RichEval.v): expressions, lvalues, fields, pointer arithmetic and comparisons.
5. [`../rich-engine-verified/rocq/RichTransfer.v`](../rich-engine-verified/rocq/RichTransfer.v): statements, loops, switch, calls.
6. [`../rich-engine-verified/rocq/RichEngineApi.v`](../rich-engine-verified/rocq/RichEngineApi.v), [`../rich-engine-verified/rocq/RichClightBridge.v`](../rich-engine-verified/rocq/RichClightBridge.v): API and end-to-end theorems, up to `bigstep_program_terminates`.
7. [`../rich-engine-verified/rocq/NegativeWitnesses.v`](../rich-engine-verified/rocq/NegativeWitnesses.v), [`../rich-engine-verified/rocq/Extract.v`](../rich-engine-verified/rocq/Extract.v), [`../rich-engine-verified/rocq/verify.sh`](../rich-engine-verified/rocq/verify.sh).

---

## 2. Differential validation

One corpus of programs is written as `RichEngine_core` ASTs in [`../rich-engine-verified/diff/diff_probe.ml`](../rich-engine-verified/diff/diff_probe.ml). The probe prints them as C99 ([`../rich-engine-verified/diff/c99_rich_engine_oracle.c`](../rich-engine-verified/diff/c99_rich_engine_oracle.c), committed and checked byte-identical at every run), generates seeded snippets, and [`../rich-engine-verified/diff/run_diff.sh`](../rich-engine-verified/diff/run_diff.sh) compiles everything four ways (`gcc` / `clang`, `-O2` / `-O0`), cross-checks with `ubsan+asan` and `msan`, runs Eva twice per program (`-eva`, and `-eva -eva-domains octagon -eva-octagon-through-calls`), and checks that every concrete result lies in the result of `RichEngine_core` and in the result of Frama-C. The `Engine_core` extraction is linked in the same binary to measure the precision gains.

---

## 3. Deviations from the plan and shipped state

### Resolved deviations (closed in follow-up hardening)

1. **No-alarm progress theorems (RESOLVED).** Five expression- and assignment-level progress ("no alarm implies defined") theorems are now proved in [`../rich-engine-verified/rocq/RichClightBridge.v`](../rich-engine-verified/rocq/RichClightBridge.v): `rich_eval_expr_no_alarm_progress_div`, `rich_eval_expr_no_alarm_progress_shift`, `rich_eval_expr_no_alarm_progress_load`, `rich_exec_assign_no_alarm_progress` and `rich_exec_assign_only_true_progress`.
2. **Octagon `x + y` / `x - y` evaluation, `x = x + 0` stabilization, and descending loop narrowing (RESOLVED).** `op_eval_add` and `op_eval_sub` in [`../rich-engine-verified/rocq/OctProduct.v`](../rich-engine-verified/rocq/OctProduct.v) are wired into [`../rich-engine-verified/rocq/RichEval.v`](../rich-engine-verified/rocq/RichEval.v) (validated on `oct_diff` and `oct_sub_const`); `op_lin` handles self-assignment with offset `0` (`x = x + 0`) as an identity so loops stabilize while retaining octagon relations (validated on `oct_loop_add_zero`); and `rstate_narrow` in [`../rich-engine-verified/rocq/RichTransfer.v`](../rich-engine-verified/rocq/RichTransfer.v) adds a descending narrowing phase after widening (validated on `loop_narrow_bound`).
3. **Slice-preserving composite copy (RESOLVED).** `rom_copy_slice` ([`../rich-engine-verified/rocq/RichOffsetmap.v`](../rich-engine-verified/rocq/RichOffsetmap.v)) and `rm_copy_slice` ([`../rich-engine-verified/rocq/RichModel.v`](../rich-engine-verified/rocq/RichModel.v)) preserve typed field slices across struct-to-struct assignments (`By_copy` in `rt_assign`, validated on `struct_copy`).

### Remaining deviations

- **Names and operations that differ from the original draft.** The product state is `rstate` (`RBot | RSt temps mem oct`) in [`../rich-engine-verified/rocq/RichTransfer.v`](../rich-engine-verified/rocq/RichTransfer.v), not `prod_state`; alarms are carried by the statement outcome, not by the state. The memory operations are `rm_load`, `rm_store`, `rm_kill`, `rm_copy_slice`, `rm_alloc`, `rm_free` and the lattice (including `rm_narrow`). The reductions are `op_push` (intervals into the octagon) and `op_pull` (octagon into intervals) rather than `prod_reduce_oct_from_cval` and `prod_reduce_from_oct`.
- **No Frama-C defect was found.** `known_bugs` of the report is empty, so [`../rich-engine-verified/rocq/NegativeWitnesses.v`](../rich-engine-verified/rocq/NegativeWitnesses.v) has no `WITNESS` line; it holds seven `trap_*` theorems about CompCert semantics that justify design choices.
- **Whole-program progress and terminating executions only.** Progress is proved at the expression and assignment level (`div`/`mod`, shifts, loads, stores); statement/program theorems are stated over `ClightBigstep` and say nothing of diverging or stuck executions.
- **The octagon is local to temporaries.** The goal named a reduced product `RichModel x Octagons_core`. What is shipped pairs the octagon with the temporaries of a function ([`../rich-engine-verified/rocq/OctProduct.v`](../rich-engine-verified/rocq/OctProduct.v)); no reduction reads or refines a memory cell of `RichModel`, and it does not cross calls.
- **Memory precision.** A cell that may still be uninitialized reads as top (Clight returns `Vundef` where Eva raises its initialization alarm and continues with the initialized values): an array that is only filled by a loop reads back as top (`array_loop_fill`, `array_ptr_walk`, `uninit_maybe`). When the array is initialized first, the weak updates of the loop give the same interval as Eva (`[0..6]` on the initialized variant of `array_loop_fill`, checked on the extracted code). Pointer guards do not reduce, and `p != NULL` evaluates to `[0..1]`.
- **Program shape.** No global variables in the API AST; `main` returns `int`; arguments are integer intervals; `Slabel`, `Sgoto`, `Sbuiltin` and calls to unknown functions go to top; function entry is `function_entry2`.
- **Wrap-around.** Clight wraps signed arithmetic, so a loop accumulator that may overflow is the whole type range where Eva keeps the non-wrapped interval after its alarm.

The figures (theorem counts, axiom classes, differential results) are in [`../rich-engine-verified/README.md`](../rich-engine-verified/README.md), generated from [`../rich-engine-verified/rocq/rocq_report.json`](../rich-engine-verified/rocq/rocq_report.json) and [`../rich-engine-verified/diff/diff_report.json`](../rich-engine-verified/diff/diff_report.json).
