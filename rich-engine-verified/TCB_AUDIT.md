# Trusted Computing Base (TCB) Audit (`RichEngine_core`)

Axiom, shim, extraction and oracle audit for the formally verified `RichEngine_core` in [`./README.md`](./README.md) (pointer and float memory, interprocedural calls, `switch`, composites, pointer arithmetic, octagon product; proved against upstream CompCert `3.18` `Clight` and `ClightBigstep`).

`Print Assumptions` totals, theorem and lemma counts and LoC are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh). Differential figures are recorded in [`./diff/diff_report.json`](./diff/diff_report.json) by [`./diff/run_diff.sh`](./diff/run_diff.sh). Both are produced offline (`--network=none`).

---

## 1. Rocq 9.2.0 Proof and Axiom Boundary

### Toolchain and Build

- **Container image:** `rich-engine-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14` and OCaml `5.5.2`. The layers before `LABEL` are byte-identical to [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) (asserted by [`./tests/test_rich_engine_verified.py`](./tests/test_rich_engine_verified.py)).
- **Isolated multi-theory dune build:** [`./rocq/verify.sh`](./rocq/verify.sh) builds unmodified copies of `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `OctagonsVerified`, `ModelVerified` and `EngineVerified` next to `RichEngineVerified` in a temporary workspace, so no `.lia.cache` / `.nia.cache` / `.nra.cache` file reaches the repository.
- **Six gates:** `[1/6]` source hygiene (forbidden holes and declarations on comment-stripped sources, encoding, solver caches); `[2/6]` clean offline build of the eight theories; `[3/6]` three-class `Print Assumptions` audit of every `Theorem`, with a maximal class per file; `[4/6]` the fresh extraction must be byte-identical to the committed [`./rocq/extracted/`](./rocq/extracted/rich_engine_core_rocq.mli) files and free of `Obj.magic`, `assert false`, `==` and mutable state; `[5/6]` OCaml compile of the shims and of the extraction, with an interface check and smoke tests on eight programs; `[6/6]` cross-check of [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) against a passed [`./diff/diff_report.json`](./diff/diff_report.json) and report. A failing gate exits non-zero.
- **Proof holes and custom declarations:** zero `Admitted`, `Axiom(s)`, `Parameter(s)`, `Conjecture`, `Variable(s)`, `Hypothesis`/`Hypotheses`, `Context` and `Abort` across all `.v` files (gate 1 and the host tests).

| Rocq Source File | LoC | Theorems | Lemmas | Closed | `Stdlib.Reals` only | plus CompCert parameters |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`./rocq/RichMemTypes.v`](./rocq/RichMemTypes.v) | 506 | 6 | 37 | 4 | 2 | 0 |
| [`./rocq/RichOffsetmap.v`](./rocq/RichOffsetmap.v) | 936 | 19 | 28 | 8 | 11 | 0 |
| [`./rocq/RichModel.v`](./rocq/RichModel.v) | 973 | 24 | 23 | 10 | 14 | 0 |
| [`./rocq/OctProduct.v`](./rocq/OctProduct.v) | 830 | 16 | 32 | 3 | 13 | 0 |
| [`./rocq/RichEval.v`](./rocq/RichEval.v) | 803 | 4 | 21 | 0 | 4 | 0 |
| [`./rocq/RichTransfer.v`](./rocq/RichTransfer.v) | 2,046 | 7 | 87 | 1 | 1 | 5 |
| [`./rocq/RichEngineApi.v`](./rocq/RichEngineApi.v) | 499 | 6 | 3 | 1 | 4 | 1 |
| [`./rocq/RichClightBridge.v`](./rocq/RichClightBridge.v) | 460 | 15 | 3 | 1 | 8 | 6 |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 90 | 7 | 0 | 6 | 1 | 0 |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 398 | 0 | 0 | 0 | 0 | 0 |
| **Total** | **7,541** | **104** | **234** | **34** | **58** | **12** |

Only `Theorem` statements are under `Print Assumptions`; the `234` Lemmas are not audited one by one. A lemma that depended on a foreign axiom would show in the theorems that use it; a lemma that no theorem uses is not covered by the audit, and whether such lemmas exist was not checked. The sources declare no axiom (gate 1), so an uncovered lemma could only inherit the axioms of the libraries.

### Axiom Partition

`RichEngineVerified` declares no axiom and no parameter of its own. The audit has three classes:

1. **`34` theorems print `Closed under the global context`**: well-formedness preservation of the offsetmap, memory, slice copy and narrowing, byte-encoding facts, `op_push`, `op_narrow_wf`, `rstate_narrow_wf`, `rich_ret_obs_int_sound`, `rich_args_ok` and six design traps.
2. **`58` theorems depend only on the 4 standard `Stdlib.Reals` axioms** (`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`, `Classical_Prop.classic`, `FunctionalExtensionality.functional_extensionality_dep`). They are stated over `Mem.mem`, CompCert floats, `Clight.eval_expr` / `Clight.eval_lvalue`, or the five no-alarm progress theorems, whose definitions reach Flocq's real-number model.
3. **`12` theorems depend on those 4 axioms plus two parameters that CompCert `3.18` itself declares** in `compcert.common.Events`, `Events.external_functions_sem` and `Events.inline_assembly_sem`: `RichTransfer.rt_stmt_ok`, `rt_fun_body_wf`, `rt_fun_body_sound`, `rt_fun_wf`, `rt_fun_sound`; `RichEngineApi.rich_analyze_wf`; `RichClightBridge.rich_exec_stmt_sound`, `rich_exec_stmt_wf`, `rich_eval_funcall_sound`, `rich_analyze_sound`, `rich_main_sound`, `rich_main_obs_sound`.

The third class is a property of the upstream semantics: the two parameters are the uninterpreted semantics of external functions and inline assembly, which the rules of `ClightBigstep` for calls and builtins mention. The engine answers external calls and builtins by the top fallback and uses no property of the parameters. The three well-formedness theorems of this class (`rt_fun_body_wf`, `rt_fun_wf`, `rich_analyze_wf`) do not mention `ClightBigstep` in their statement; they are in the class because their proofs go through the combined statement `rt_stmt_ok`. The host tests pin the `12` names and check that every theorem whose statement mentions `exec_stmt`, `eval_funcall` or `bigstep_program_terminates` is in the class.

### Upstream CompCert 3.18 Bridge

[`./rocq/RichClightBridge.v`](./rocq/RichClightBridge.v) imports `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}` and `compcert.common.{AST,Values,Memory,Globalenvs}` directly; no file redefines `eval_expr`, `eval_lvalue`, `exec_stmt` or `eval_funcall` (host test). The whole-program theorem `rich_main_sound` is stated over `bigstep_program_terminates function_entry2`, for every Clight program related to the AST by `rich_program_of`; `rich_program_exists` shows the relation is inhabited when the composite environment builds and the function names are distinct, so the theorem is not vacuous for such programs. The relation ([`./rocq/RichEngineApi.v`](./rocq/RichEngineApi.v)) fixes `prog_types`, `prog_defs` and `prog_main` exactly, so the program has the translated functions and no other global definition; `prog_public` is left free.

### Negative Witnesses

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) holds no `WITNESS` line: `known_bugs` of [`./diff/diff_report.json`](./diff/diff_report.json) is empty, and gate 6 and the host tests require the two sets to be equal. Its seven `trap_*` theorems are stated on CompCert definitions only (`Cop.sem_binary_operation`, `Clight.eval_expr`, `seq_of_labeled_statement`, `Mem.free`, `Int.add`), each documented in the file header. They do not mention the engine: they justify design choices and prove nothing about `RichEngine_core` itself. Six are closed; `trap_freed_frame_load` is stated on `Mem.mem` and depends on the `Stdlib.Reals` axioms.

---

## 2. OCaml Extraction and Shim Audit

- **Size:** [`./rocq/extracted/rich_engine_core_rocq.ml`](./rocq/extracted/rich_engine_core_rocq.ml) `15,037` LoC and [`./rocq/extracted/rich_engine_core_rocq.mli`](./rocq/extracted/rich_engine_core_rocq.mli) `3,613` LoC. The closure contains CompCert code (`Integers`, `Floats`, `Maps`, `Ctypes`, `Cop`, `Clight` data types) because the AST is translated to Clight inside the extracted module, and the code of the sibling theories it uses.
- **Zero unsafe constructs:** `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` `ref` / `:=` / `mutable`; enforced by gate 4 and by the host tests on the comment-stripped code.
- **Operation count:** `rich_exported_ops` is extracted as a binary literal that the host tests decode to `12` and compare with the `Extraction` command of [`./rocq/Extract.v`](./rocq/Extract.v), the `Definition` in [`./rocq/RichEngineApi.v`](./rocq/RichEngineApi.v) and the Rocq report. The `.mli` exposes the whole closure, not only these 12 values; the other values are reachable by a client but are not part of the documented interface.
- **No runtime module outside the pure core:** no reference to `Obj`, `Unix`, `Sys`, `Marshal`, `Printf`, `Format`, `Hashtbl`, `Array` or `Bytes`. The only direct references to OCaml library values outside the shims are `Stdlib.succ` (realization of `nat`) and `Stdlib.Int32.shift_left`, `Stdlib.Int32.logor`, `Stdlib.Int32.float_of_bits`, `Stdlib.Int64.shift_left`, `Stdlib.Int64.logor`, `Stdlib.Int64.float_of_bits` (the realizations of `IvalUnified.flt32_of_bits` and `IvalUnified.flt64_of_bits`, as in `Engine_core`); the realization of `B754_finite` is not reached by the extracted code. The host tests pin this set.
- **Shims:** [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) and [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) are byte-identical to the files of [`../fval-verified/rocq/`](../fval-verified/README.md) (host test); their audit is in [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md) and [`../cvalue-verified/TCB_AUDIT.md`](../cvalue-verified/TCB_AUDIT.md). The extracted code references `22` `Float_shim` names, including the directed rounding modes `DN` and `UP` and `f_is_finite`, which the `Engine_core` extraction does not use.
- **Extraction directives:** the directive block of [`./rocq/Extract.v`](./rocq/Extract.v) is the block of [`../engine-verified/rocq/Extract.v`](../engine-verified/rocq/Extract.v), audited in [`../engine-verified/TCB_AUDIT.md`](../engine-verified/TCB_AUDIT.md) (including the hand-written realization of `B754_finite`, used at one place), plus three directives added for this closure: an inline realization of `Z.odd`, and `IvalSpec.ediv_eucl` / `IvalSpec.erem_eucl` mapped to `Zarith_shim.z_ediv` / `Zarith_shim.z_erem`. These three are trusted (OCaml text and shim functions with the intended meaning of the Rocq functions); they are not covered by a proof. The float pattern-matching stub `(fun _ _ _ _ _ -> Float_shim.f_nan)` does not occur in the extracted `.ml` (`0` occurrences), so no extracted function matches on a float; the check must be repeated after any change of the closure.
- **Trusted toolchain:** the Rocq `9.2.0` kernel and extractor; upstream `coq-compcert.3.18`; Flocq `4.2.2`; OCaml `5.5.2`; Zarith `1.14` / GMP; GCC and glibc for the float stubs; and the seven sibling theories, audited in their own documents.

---

## 3. C99 Oracle and Differential Probe Audit

[`./diff/run_diff.sh`](./diff/run_diff.sh) runs inside `framac-analysis:latest`, offline, and writes [`./diff/diff_report.json`](./diff/diff_report.json) (`status: "passed"`, `seed: 42`, `random_cases: 120`).

- **One corpus, three readings.** The `67` oracle programs and the `120` seeded snippets are `RichEngine_core` ASTs in [`./diff/diff_probe.ml`](./diff/diff_probe.ml). The probe prints them as C99, analyzes the ASTs with the extracted code, and parses the logs of two Eva runs per program. [`./diff/c99_rich_engine_oracle.c`](./diff/c99_rich_engine_oracle.c) is the printed oracle; it is committed and `run_diff.sh` fails when the regenerated file is not byte-identical.
- **Ground truth.** The oracle is compiled by `gcc` and `clang` at `-O2` and `-O0` with `-std=c99 -Wall -Wextra -Werror -ffp-contract=off`; the snippets with the same compilers and `-w`. The four outputs must be byte-identical. A `clang` build with `-fsanitize=undefined,address` must give the same output; a `-fsanitize=memory` build is compared as well when it links in the container, and the report records `ubsan+asan+msan` for this run. `1,445` concrete results are checked.
- **Soundness check.** Every concrete result must lie in the returned interval of `RichEngine_core` and in the value Eva prints for the result (`Frama_C_show_each_res`), in both configurations: `0` outside either.
- **Independence.** Soundness is decided from compiled executions, never by the extracted code. The probe's own concrete interpreter is used to select snippets free of undefined behaviour and is cross-checked against the compiled results (`903` checks).
- **Limits of the probe.**
  - The C printer is unverified: the theorems are about the Clight translation of an AST, the measurements about the printed C. An error in the printer would be seen only if it changes a result on a tested input.
  - Inputs are enumerated or sampled per program; soundness is checked on those inputs only.
  - Only the returned value of the entry function is compared, not intermediate states.
  - Alarm classes are compared by class per program, not by site, and Eva's alarm messages are recognized by phrases in its log; an unrecognized phrase would be missed.
  - Precision is compared on integer results; a result that is top for one analyzer counts as less precise whatever the cause.
  - The comparison with `Engine_core` converts each AST to the `Engine_core` mini-AST when it has no call, `switch` or composite; that conversion is testing code.
