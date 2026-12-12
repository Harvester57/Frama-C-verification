# Trusted Computing Base (TCB) Audit (`SubdividedEval_core`)

Independent axiom, shim, extraction, and oracle audit for the formally verified `SubdividedEval_core` prototype in [`./README.md`](./README.md) (`34` exported operations across abstract value splitting, budgeted non-linear subdivided evaluation, and finite-enumeration guard reduction, proved against upstream CompCert `3.18` `Clight` and `Cop`).

`Print Assumptions` totals, theorem and lemma counts, LoC, and build timing are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh). Differential and oracle figures are recorded in [`./diff/diff_report.json`](./diff/diff_report.json) by [`./diff/run_diff.sh`](./diff/run_diff.sh). Both are produced offline (`--network=none`).

---

## 1. Rocq 9.2.0 Proof and Axiom Boundary

### Toolchain and Build

- **Container image:** `subdivided-eval-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, OCaml `5.5.2`, `dune`, and `ocamlfind`. Every layer before `LABEL` is byte-identical to [`../engine-verified/docker/Dockerfile.rocq`](../engine-verified/docker/Dockerfile.rocq) (asserted by [`./tests/test_subdivided_eval_verified.py`](./tests/test_subdivided_eval_verified.py)).
- **Isolated 7-theory dune build:** [`./rocq/verify.sh`](./rocq/verify.sh) copies unmodified sibling theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`, `EngineVerified`, without their `Extract.v` drivers) alongside `SubdividedEvalVerified` into a temporary workspace, so no `.lia.cache` / `.nia.cache` / `.nra.cache` file reaches the repository (`61.128s` clean offline build).
- **Six gates:** `[1/6]` source hygiene (forbidden holes/declarations on comment-stripped sources, pure ASCII, LF, no tabs, no solver caches); `[2/6]` clean offline build of all seven theories; `[3/6]` strict three-class `Print Assumptions` audit against every `Theorem`; `[4/6]` fresh extraction byte-identical to committed [`./rocq/extracted/subdivided_eval_rocq.ml`](./rocq/extracted/subdivided_eval_rocq.ml) and [`./rocq/extracted/subdivided_eval_rocq.mli`](./rocq/extracted/subdivided_eval_rocq.mli) with zero `Obj.magic`, `assert false`, `==`, mutable state, or float pruning stubs; `[5/6]` native `ocamlopt` build of shims + extracted OCaml + `SUBDIVIDED_EVAL_CORE` interface check and smoke tests; `[6/6]` bidirectional cross-check of `NegativeWitnesses.v` against [`./diff/diff_report.json`](./diff/diff_report.json) and emission of [`./rocq/rocq_report.json`](./rocq/rocq_report.json).
- **Proof holes and custom declarations:** `0` `Admitted`, `0` `Axiom(s)`, `0` `Parameter(s)`, `0` `Conjecture`, `0` `Variable(s)`, `0` `Hypothesis`/`Hypotheses`, `0` `Context`, `0` `Abort`, and `0` `Program`/`Function` declarations across all `6` `.v` files.

| Rocq Source File | LoC | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/SubdivSplit.v`](./rocq/SubdivSplit.v) | 1,133 | 20 | 21 | `split_int_set`, `split_itv`, `split_fval`, `split_ival`, `split_cval`, `split_env_list`, `enumerate_ival`, `enumerate_cval` (wf, cover, decrease) |
| [`./rocq/SubdivEval.v`](./rocq/SubdivEval.v) | 1,138 | 20 | 24 | Candidate selection (volatile/imprecise rejection), budgeted two-pass `subdiv_evaluate`, `flatten_disjuncts`, `reduce_by_enumeration` |
| [`./rocq/SubdivApi.v`](./rocq/SubdivApi.v) | 367 | 4 | 1 | 34-operation non-dependent `SUBDIVIDED_EVAL_CORE` extraction API |
| [`./rocq/SubdivCompCertBridge.v`](./rocq/SubdivCompCertBridge.v) | 1,240 | 24 | 21 | End-to-end soundness against upstream CompCert `3.18` `Clight.eval_expr` and `Cop` |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 234 | 10 | 0 | Closed negative witnesses for `SUBDIV-01` (`bug_subdiv_volatile_lvalue_unsound`) and structural hazards |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 342 | 0 | 0 | `Print Assumptions` on all `78` theorems and OCaml extraction directives |
| **Total** | **4,454** | **78** | **67** | **`145` proved statements** |

### Axiom Partition (`Print Assumptions` Audit)

[`./rocq/Extract.v`](./rocq/Extract.v) executes `Print Assumptions` on every top-level `Theorem` (`78`/`78`); both gate 3 of [`./rocq/verify.sh`](./rocq/verify.sh) and [`./tests/test_subdivided_eval_verified.py`](./tests/test_subdivided_eval_verified.py) fail if the directive set drifts from the `Theorem` set. `SubdividedEvalVerified` declares zero custom axioms and zero parameters:

1. **`33` theorems print `Closed under the global context`:** all `10` theorems of [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v), discrete splitting/selection/lattice theorems of `SubdivSplit.v`, `SubdivEval.v`, `SubdivApi.v`, and `1` discrete theorem of `SubdivCompCertBridge.v`.
2. **`45` theorems depend only on the 4 standard `Stdlib.Reals` axioms** (reached through Flocq's real-number model of IEEE-754 floats and `Clight.eval_expr` / `Mem.load`):
   1. `ClassicalDedekindReals.sig_forall_dec`
   2. `ClassicalDedekindReals.sig_not_dec`
   3. `Classical_Prop.classic`
   4. `FunctionalExtensionality.functional_extensionality_dep`
3. **`0` theorems depend on CompCert `Events` parameters** (`Events.external_functions_sem`, `Events.inline_assembly_sem`), because all bridge theorems are stated at the expression/guard level (`Clight.eval_expr`, `Cop.sem_*`, `Cop.bool_val`) rather than `ClightBigstep.exec_stmt`.
4. **`0` unexpected axioms.**

### Upstream CompCert 3.18 Bridge

[`./rocq/SubdivCompCertBridge.v`](./rocq/SubdivCompCertBridge.v) (`24` Theorems, `21` Lemmas) directly imports `compcert.cfrontend.{Ctypes,Cop,Clight}` and `compcert.lib.*` / `compcert.common.*` with zero manual CompCert mirrors (enforced by `test_no_manual_compcert_mirrors`). It proves:

- General subdivided expression evaluation soundness (`clight_subdiv_eval_expr_sound`, `clight_subdiv_eval_defined`, `clight_subdiv_eval_hyps_sound`, `clight_subdiv_only_true_covering`).
- Integer arithmetic, wraparound, division/modulo, shifts, and UB-implies-alarm contrapositives (`clight_subdiv_binop_sound`, `clight_subdiv_no_alarm_progress_div`, `clight_subdiv_div_ub_implies_alarm`, `clight_subdiv_no_alarm_progress_shift`, `clight_subdiv_shift_ub_implies_alarm`).
- IEEE-754 binary64/binary32 float splitting and non-linear evaluation including `-0.0`/`+0.0`/`+/-inf`/`NaN`, `x - x`, and `x * (1.0 - x)` (`split_fval_cc64_cover`, `split_fval_cc32_cover`, `clight_subdiv_float64_eval_sound`, `clight_subdiv_float32_eval_sound`, `clight_subdiv_float_x_sub_x_sound`, `clight_subdiv_float_x_mul_one_minus_x_sound`).
- Multi-base pointer splitting and pointer arithmetic/differences (`split_cval_cc_ptr_cover`, `clight_subdiv_ptr_diff_sound`, `clight_subdiv_ptr_add_sound`), 32-bit load progress (`clight_subdiv_no_alarm_progress_read_int32`), and `reduce_by_enumeration` soundness against `Cop.bool_val` (`clight_reduce_by_enumeration_sound`).

### Negative Witnesses

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`10` Theorems, all `Closed under the global context`) declares `WITNESS bug_subdiv_volatile_lvalue_unsound diff=bug_subdiv_volatile_lvalue_unsound`, matching `known_bugs` in [`./diff/diff_report.json`](./diff/diff_report.json) and `negative_witnesses` in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) 1:1. It refutes volatile lvalue subdivision (`SUBDIV-01`, Issue #42) and proves that `SubdivEval.select_nonlinear_vars` satisfies the volatile-exclusion specification, alongside closed witnesses for dropping alarms from bottom disjuncts, correlating reads through an imprecise pointer `*p - *p`, dropping `-0.0`/`NaN` in float splits, and injecting `0` for unbounded non-zero-residue congruences in `bounds_int`.

---

## 2. OCaml Extraction and Shim Audit

### Extracted Code Hygiene

- **Size & integrity:** [`./rocq/extracted/subdivided_eval_rocq.ml`](./rocq/extracted/subdivided_eval_rocq.ml) (`10,646` LoC, SHA-256 `d6004492b6f8f027ffc2cfb665b5e84620500dc639c67ab7bce962ab01578e73`) and [`./rocq/extracted/subdivided_eval_rocq.mli`](./rocq/extracted/subdivided_eval_rocq.mli) (`2,490` LoC, SHA-256 `0579a83a2b754dc5a17b36dc9e48cd6004dc6cfb359526cc50c402309c2a40b5`), verified byte-identical to fresh extraction in gate 4.
- **Zero unsafe constructs:** `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` `ref` / `:=` / `mutable`, `0` float pruning stubs, and zero references to impure runtime modules (`Obj`, `Unix`, `Sys`, `Marshal`, `Printf`, `Format`, `Hashtbl`, `Array`, `Bytes`), enforced by both gate 4 and [`./tests/test_subdivided_eval_verified.py`](./tests/test_subdivided_eval_verified.py).
- **Operation count:** `api_exported_ops` decodes to `34` in `subdivided_eval_rocq.ml`, matching `SubdivApi.v`, `rocq_report.json`, and `diff_report.json`.

### Shims (Byte-Identical Copies)

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC), and [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC) are byte-identical to [`../fval-verified/rocq/`](../fval-verified/README.md) (asserted by `test_shim_parity_with_fval_verified`). Their symbol-by-symbol audit is documented in [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md) and [`../engine-verified/TCB_AUDIT.md`](../engine-verified/TCB_AUDIT.md).

### Trusted Toolchain vs. Unverified Testing Code

- **In TCB:** Rocq `9.2.0` kernel and extractor; upstream `coq-compcert.3.18`; Flocq `4.2.2`; OCaml `5.5.2`; Zarith `1.14` / GMP; GCC/glibc for `float_shim_stubs.c` (`-frounding-math`, `fesetround`); the extraction realizations in [`./rocq/Extract.v`](./rocq/Extract.v); and the six audited sibling theories.
- **Outside proof TCB (testing only):** [`./diff/c99_subdiv_oracle.c`](./diff/c99_subdiv_oracle.c), [`./diff/diff_probe.ml`](./diff/diff_probe.ml), and [`./diff/run_diff.sh`](./diff/run_diff.sh).

---

## 3. C99 Oracle and Differential Probe Audit

[`./diff/run_diff.sh`](./diff/run_diff.sh) runs offline (`--network=none`) inside `framac-analysis:latest` and writes [`./diff/diff_report.json`](./diff/diff_report.json) (`status: "passed"`, `seed: 42`, `random_cases: 120`, `elapsed_seconds: 2.732`):

- **Part A (`Subdivided_eval_rocq` API, `11,751` cases):** directly exercises the extracted OCaml module (`34` exported ops) across integer/float/pointer split cover preservation, enumeration, volatile/imprecise rejection, `reduce_by_enumeration`, and `api_subdiv_evaluate` (`0` soundness failures, `0` crashes).
- **Part B (C99 non-linear oracle, `40` programs, `4,066` records):** [`./diff/c99_subdiv_oracle.c`](./diff/c99_subdiv_oracle.c) (`1,098` LoC) is compiled four ways (`gcc`/`clang` at `-O2`/`-O0`, plus ASan+UBSan) with bit-for-bit identical outputs, then checked against Frama-C `34.0~beta` across `-eva-subdivide-non-linear {0, 2, 4, 16, 64, 256}` (`37,002` checks, `0` soundness failures, `0` crashes, monotonic precision improvement `33 -> 35 -> 36 -> 38` tighter variables, alarms `6 -> 4`).
- **Part C (seeded snippets, `120` snippets, `1,767` runs):** cross-checked with `ubsan+asan+msan` (`10,602` Frama-C checks, `0` soundness failures, `0` crashes).
- **Part D (`SUBDIV-01` live reproducer):** runs `repro_volatile_subdiv.c` under `subdiv=0` (control) and `subdiv=256`, confirming live reproduction of `bug_subdiv_volatile_lvalue_unsound` (Issue #42).
