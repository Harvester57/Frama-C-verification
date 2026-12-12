# Trusted Computing Base (TCB) Audit (`Engine_core`)

Independent axiom, shim, extraction and oracle audit for the formally verified `Engine_core` interpreter core in [`./README.md`](./README.md) (64 exported operations across `Alarmset`, expression and lvalue evaluation, statement transfer and the loop fixpoint solver, proved against upstream CompCert `3.18` `Clight` and `ClightBigstep`).

`Print Assumptions` totals, theorem and lemma counts, LoC and build timing are recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) by [`./rocq/verify.sh`](./rocq/verify.sh). Differential and oracle figures are recorded in [`./diff/diff_report.json`](./diff/diff_report.json) by [`./diff/run_diff.sh`](./diff/run_diff.sh). Both are produced offline (`--network=none`).

---

## 1. Rocq 9.2.0 Proof and Axiom Boundary

### Toolchain and Build

- **Container image:** `engine-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, OCaml `5.5.2`, `dune` and `ocamlfind`. The layers before `LABEL` are byte-identical to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) (asserted by [`./tests/test_engine_verified.py`](./tests/test_engine_verified.py)).
- **Isolated multi-theory dune build:** [`./rocq/verify.sh`](./rocq/verify.sh) builds unmodified copies of `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified` and `ModelVerified` next to `EngineVerified` in a temporary workspace, so no `.lia.cache` / `.nia.cache` / `.nra.cache` file reaches the repository.
- **Six gates:** `[1/6]` source hygiene (forbidden holes and declarations on comment-stripped sources, encoding, solver caches); `[2/6]` clean offline build of the six theories (the sibling theories are copied without their `Extract.v` drivers); `[3/6]` strict three-class `Print Assumptions` audit against every `Theorem`; `[4/6]` the fresh extraction must be byte-identical to the committed [`./rocq/extracted/`](./rocq/extracted/engine_core_rocq.mli) files (which are compared, never rewritten) and free of `Obj.magic`, `assert false`, `==`, mutable state and float pruning stubs; `[5/6]` OCaml compile of the Zarith and float shims and of the extraction, with an `ENGINE_CORE` interface check (the `api_*` values of the `.mli` must be the `EngineApi.v` operations plus the two `CvalApi` dependencies) and smoke tests; `[6/6]` cross-check of the negative witnesses against [`./diff/diff_report.json`](./diff/diff_report.json) in both directions and report. A failing gate exits non-zero and leaves a report with `"status": "failed"`.
- **Proof holes and custom declarations:** zero `Admitted`, `Axiom(s)`, `Parameter(s)`, `Conjecture`, `Variable(s)`, `Hypothesis`/`Hypotheses`, `Context` and `Abort` across all `.v` files (gate 1 and the host test suite). Genericity is obtained with explicit records (`eval_ops`), not with section variables.

| Rocq Source File | LoC | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [`./rocq/EngineTypes.v`](./rocq/EngineTypes.v) | 424 | 0 | 9 | Frozen types, alarm keys and sets, `gamma` against Clight states, `eval_ops` contract |
| [`./rocq/AlarmsetSpec.v`](./rocq/AlarmsetSpec.v) | 895 | 61 | 21 | `Alarmset` statuses and sets, lattice laws, soundness |
| [`./rocq/EvalExprs.v`](./rocq/EvalExprs.v) | 5,162 | 18 | 270 | Abstract evaluation of `Clight.expr`, verified `b64_to_flt`/`b32_to_flt`, alarms, backward reduction, progress |
| [`./rocq/TransferStmt.v`](./rocq/TransferStmt.v) | 2,726 | 21 | 118 | State lattice, `fixpoint_loop`, statement transfer over `Clight.statement` |
| [`./rocq/EngineApi.v`](./rocq/EngineApi.v) | 1,078 | 31 | 10 | 64-operation extraction API over the mini-AST and its re-exported theorems |
| [`./rocq/ClightBridge.v`](./rocq/ClightBridge.v) | 1,258 | 32 | 15 | End-to-end theorems against `Clight` / `ClightBigstep` |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 499 | 0 | 0 | `Print Assumptions` and extraction directives |
| **Total of these seven files** | **12,055** | **163** | **443** | **`606` proved statements** |

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) is the eighth file (`590` LoC, `12` Theorems, all `Closed under the global context`, `14` Lemmas), which brings the grand totals to `12,632` LoC and `632` proved statements (`175` Theorems + `457` Lemmas, of which `111` theorems closed). The authoritative figures are those of [`./rocq/rocq_report.json`](./rocq/rocq_report.json) (`theorems_by_file`, `lemmas_by_file`, `rocq_loc_by_file`), which the host tests compare with the sources.

### Axiom Partition (`Print Assumptions` Audit)

[`./rocq/Extract.v`](./rocq/Extract.v) runs `Print Assumptions` on every top-level `Theorem` of every engine file; the host tests and gate 3 fail unless the directive set equals the `Theorem` set exactly. `EngineVerified` declares no axiom and no parameter of its own. The audit has three classes; the figures below are for the `163` theorems of the seven files in the table, measured on the offline build:

1. **`99` theorems print `Closed under the global context`**: all `61` of `AlarmsetSpec.v`, `12` of `TransferStmt.v` (fixpoint solver and state-lattice results), `19` of `EngineApi.v` and `7` of `ClightBridge.v` (alarm accounting and the concretization of the plain-data initial states, including the non-vacuity witness `gamma_state_inhabited_example`).
2. **`50` theorems depend only on the 4 standard `Stdlib.Reals` axioms**: all `18` of `EvalExprs.v`, `7` of `TransferStmt.v`, `10` of `EngineApi.v` and `15` of `ClightBridge.v`. They are stated over `Clight.eval_expr`, CompCert floats or `Mem.load`, whose definitions reach Flocq's real-number model. The 4 axioms, and nothing else, may appear:
   1. `ClassicalDedekindReals.sig_forall_dec`
   2. `ClassicalDedekindReals.sig_not_dec`
   3. `Classical_Prop.classic`
   4. `FunctionalExtensionality.functional_extensionality_dep`
3. **`14` theorems depend on those 4 axioms plus two parameters that CompCert `3.18` itself declares** in `compcert.common.Events`: `Events.external_functions_sem` and `Events.inline_assembly_sem`. They are exactly the theorems stated over `ClightBigstep.exec_stmt` (whose rules `exec_Scall` and `exec_Sbuiltin` mention external calls):
   1. `TransferStmt.transfer_stmt_exec_sound`
   2. `TransferStmt.analyze_stmt_sound`
   3. `EngineApi.api_transfer_stmt_sound`
   4. `EngineApi.api_analyze_sound`
   5. `ClightBridge.exec_stmt_clight_sound`
   6. `ClightBridge.exec_stmt_clight_transfer_sound`
   7. `ClightBridge.exec_stmt_clight_normal_sound`
   8. `ClightBridge.exec_stmt_clight_break_sound`
   9. `ClightBridge.exec_stmt_clight_continue_sound`
   10. `ClightBridge.exec_stmt_clight_return_sound`
   11. `ClightBridge.exec_stmt_clight_bottom_unreachable`
   12. `ClightBridge.sloop_iterations_clight_sound`
   13. `ClightBridge.analyze_stmt_zero_alarm_safe`
   14. `ClightBridge.analyze_stmt_zero_alarm_safe_none`

The third class is a property of the upstream semantics, not a proof shortcut: the two parameters are the uninterpreted semantics of external functions and inline assembly in CompCert, and the engine analyzes `Scall` and `Sbuiltin` to the top outcome without using any property of them. The class lists of [`./tests/test_engine_verified.py`](./tests/test_engine_verified.py) (`REALS_ONLY_THEOREMS`, `COMPCERT_PARAM_THEOREMS`) pin the theorem names, and that suite also checks that every theorem whose statement mentions `exec_stmt` is in the third class.

### Upstream CompCert 3.18 Bridge

[`./rocq/ClightBridge.v`](./rocq/ClightBridge.v) (`32` Theorems, `15` Lemmas) imports `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, `compcert.common.{AST,Values,Memory,Globalenvs}` and `compcert.lib.{Coqlib,Maps,Integers}` directly (zero manual mirrors; the host tests reject any file that redefines `eval_expr`, `eval_lvalue` or `exec_stmt`). Its results: expression, lvalue, cast and condition soundness (`eval_expr_clight_sound`, `eval_lvalue_clight_sound`, `sem_cast_clight_sound`, `bool_val_clight_reduce_sound`) and definedness; progress for division, modulo, shifts and 32-bit loads; statement soundness for every `Clight.statement` (`exec_stmt_clight_sound`) with its per-outcome corollaries; the loop invariant (`sloop_iterations_clight_sound`); alarm accounting, write progress (`exec_assign_clight_no_alarm_progress`) and the zero-alarm corollary (`analyze_stmt_zero_alarm_safe`); the concretization of the API's initial states. The scope of these statements (terminating, UB-free executions; premises on alignment and block liveness) is spelled out in [`./README.md`](./README.md).

### Negative Witnesses

[`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) follows the convention of [`../model-verified/rocq/NegativeWitnesses.v`](../model-verified/rocq/NegativeWitnesses.v): its header lists one `WITNESS <id> diff=<diff_report id>` line per defect, and the host tests assert that this list, `negative_witnesses` in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and the `known_bugs` ids of [`./diff/diff_report.json`](./diff/diff_report.json) (`bug_stale_status_after_tuning_revert`, `bug_alarmset_combine_noncanonical`) are the same set, and that every theorem named in `negative_witness_details` exists. The two witnesses are of different strength:

- **`bug_alarmset_combine_noncanonical`:** Part 1 transcribes `merge`, `combine`, `is_empty` and `equal` of `alarmset.ml` on the alarm maps of [`./rocq/EngineTypes.v`](./rocq/EngineTypes.v), refutes the transcription on the witness `combine (set a True all) none` (`refute_buggy_alarmset_combine_noncanonical`, `_is_empty`, `_equal`), and proves that the verified `AlarmsetSpec.as_combine` satisfies the same specification (`fixed_alarmset_combine_noncanonical_satisfies_spec`).
- **`bug_stale_status_after_tuning_revert`:** Part 2 is an abstract model of the likely cause in the kernel's property-status table (a table keyed by a hash of mutable emitter fields), not a transcription of verified-against code. The cause was identified by reading kernel sources of a local development checkout and the `-kernel-msg-key emitter:clear,prop-status:emit` traces of the reproducer; it is not confirmed by a patch of Frama-C and the cited lines were not compared with the `34.0~beta` sources. The corrected table of `fixed_stale_status_after_tuning_revert_satisfies_spec` is a model as well: `Engine_core` keeps no property-status table, so there is no verified `Engine_core` operation to compare with for this defect. The live evidence for it is the reproducer in [`./diff/diff_report.json`](./diff/diff_report.json), not the Rocq model.

The file also carries a theorem for the documented precondition `precond_alarmset_combine_inconsistent` (a `PRECONDITION` header line; `precondition_witnesses` in the report), which is not a defect. Every theorem of the file prints `Closed under the global context`.

---

## 2. OCaml Extraction and Shim Audit

### Extracted Code Hygiene

- **Size:** [`./rocq/extracted/engine_core_rocq.ml`](./rocq/extracted/engine_core_rocq.ml) `13,143` LoC + [`./rocq/extracted/engine_core_rocq.mli`](./rocq/extracted/engine_core_rocq.mli) `3,042` LoC. The extraction closure contains CompCert code (`Integers`, `Floats`, `Maps`, `Ctypes`, `Cop`, `Clight` data types), because the mini-AST is translated to Clight inside the extracted module.
- **Zero unsafe constructs:** `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` `ref` / `:=` / `mutable`, `0` `Stdlib.ldexp`, `0` `Q.to_float` / `Q.of_bigint` / `Q.to_int`, `0` float pruning stubs; enforced by [`./rocq/verify.sh`](./rocq/verify.sh) and again by the host tests on the comment-stripped code.
- **Operation count:** `api_exported_ops` is extracted as the binary literal `z_2p (z_2p (z_2p (z_2p (z_2p (z_2p z_one)))))` = `64`; the host tests decode it and check that it equals the number of `EngineApi.api_*` values in the `Extraction` command of [`./rocq/Extract.v`](./rocq/Extract.v) (excluding the constant itself), the `Definition` in [`./rocq/EngineApi.v`](./rocq/EngineApi.v), `exported_operations_count` in the Rocq report and `config.engine_core.api_exported_ops` in the diff report. The `.mli` declares `66` `api_*` values besides the constant: the `64` operations and the two `CvalueVerified.CvalApi` values `api_iv_inject_range` and `api_cv_inject_ival`, which enter the closure through `api_cv_range`.
- **No runtime module outside the pure core:** no reference to `Obj`, `Unix`, `Sys`, `Marshal`, `Printf`, `Format`, `Hashtbl`, `Array` or `Bytes`. The only direct references to OCaml library values outside the shims are `Stdlib.succ` (realization of `nat`) and `Stdlib.Int32.{shift_left,logor,float_of_bits}` / `Stdlib.Int64.{shift_left,logor,float_of_bits}` (the inherited `cvalue-verified` bit-level realizations of `IvalUnified.flt32_of_bits` / `IvalUnified.flt64_of_bits`, qualified with `Stdlib.` so CompCert's extracted `Int64` module cannot shadow them); the host tests pin this exact set and forbid `Stdlib.ldexp` and `Q.*`.

### Shims (byte-identical copies)

[`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC), [`./rocq/float_shim.ml`](./rocq/float_shim.ml) (`361` LoC) and [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`125` LoC) are byte-identical to the files of [`../fval-verified/rocq/`](../fval-verified/README.md) (host test `test_shim_parity_with_fval_verified`); their symbol-by-symbol audit is in [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md) and [`../cvalue-verified/TCB_AUDIT.md`](../cvalue-verified/TCB_AUDIT.md). The extracted `.ml` references (counted with `grep -o`):

- **`41` `Zarith_shim.*` names** (the type `z` and `40` values): `z_zero`, `z_one`, `z_2p`, `z_2p1`, `z_case`, `z_pos_case`, `z_n_case`, `z_double`, `z_succ_double`, `z_pred_double`, `z_succ`, `z_pred`, `z_add`, `z_sub`, `z_mul`, `z_opp`, `z_abs`, `z_min`, `z_max`, `z_compare`, `z_eqb`, `z_leb`, `z_ltb`, `z_geb`, `z_gtb`, `z_fdiv`, `z_fmod`, `z_fdiv_rem`, `z_quot`, `z_rem`, `z_quot_rem`, `z_gcd`, `z_lcm`, `z_pow`, `z_log2`, `z_land`, `z_lor`, `z_lxor`, `z_shiftl`, `z_shiftr`.
- **`18` `Float_shim.*` names** (the rounding mode `NE` and `17` values): `f_zero`, `f_inf`, `f_max_fin`, `f_is_nan`, `f_sign`, `f_neg`, `f_abs`, `f_next`, `f_prev`, `f_add`, `f_mul`, `f_div`, `f_conv`, `f_of_Z`, `f_trunc_to_Z`, `f_total_compare`, `f_ieee_compare`.

### Extraction Realizations Written for This Domain ([`./rocq/Extract.v`](./rocq/Extract.v))

The directive block of [`./rocq/Extract.v`](./rocq/Extract.v) starts with the block of [`../cvalue-verified/rocq/Extract.v`](../cvalue-verified/rocq/Extract.v) and adds the following five pure integer realizations, which are trusted (they are OCaml text, not extracted from proofs):

| Rocq Constant | Realization | Why it is needed here |
| :--- | :--- | :--- |
| `Z.to_pos` (both `Stdlib` and `Corelib` names) | `x` if `x > 0`, else `z_one` | Exact meaning; reachable through CompCert code |
| `Z.even` (both names) | `(x land 1) = 0` | Exact meaning |
| `Pos.div2` | `a` if `a = 1`, else `a lsr 1` | Exact meaning |
| `Pos.iter` | recursion on the binary digits with `z_pos_case` | Exact meaning (`f` applied `n` times) |
| `Pos.size` | `z_succ (z_log2 p)` | Number of binary digits |

About floating-point constant conversion (`fconst64` / `fconst32`):

- `EvalExprs.b64_to_flt` and `EvalExprs.b32_to_flt` convert CompCert `float` / `float32` constants via Flocq's Rocq-extracted `Bits.bits_of_b64` / `Bits.bits_of_b32` composed with `IvalUnified.flt64_of_bits` / `IvalUnified.flt32_of_bits`. Four audited theorems in [`./rocq/EvalExprs.v`](./rocq/EvalExprs.v) (`b64_to_flt_eq_B2BSN`, `b32_to_flt_eq_B2BSN`, `b64_to_flt_of_bits`, `b32_to_flt_of_bits`) prove exact equality with `Binary.B2BSN` and round-trip preservation on every IEEE-754 binary64 and binary32 bit pattern (zeros, subnormals, normals, infinities, and NaNs).
- Consequently, `Binary.B2BSN` and the `BinarySingleNaN.B754_finite` constructor are completely unreachable in [`./rocq/extracted/engine_core_rocq.ml`](./rocq/extracted/engine_core_rocq.ml) (`0` occurrences of `b2BSN`, `Stdlib.ldexp`, `Q.to_float`, `Q.of_bigint`, `Q.to_int`, and `Stdlib.Float.neg`).
- Both the `B754_finite` constructor stub `(fun _ _ _ -> Float_shim.f_nan)` and the pattern-matching stub `(fun _ _ _ _ _ -> Float_shim.f_nan)` of the single `Extract Inductive BinarySingleNaN.binary_float` directive (inherited from `cvalue-verified`) have `0` occurrences in [`./rocq/extracted/engine_core_rocq.ml`](./rocq/extracted/engine_core_rocq.ml), enforced by gate 4 of [`./rocq/verify.sh`](./rocq/verify.sh) and by the host tests.
- The bit-level realizations of `IvalUnified.flt32_of_bits` and `IvalUnified.flt64_of_bits` (inherited from `cvalue-verified` and qualified with `Stdlib.Int32` / `Stdlib.Int64`) assemble exact 32-bit / 64-bit IEEE-754 patterns purely from `Zarith_shim` bits and convert them via `Stdlib.Int32.float_of_bits` / `Stdlib.Int64.float_of_bits` without modifying `zarith_shim.ml` or `float_shim.ml`. Gate 5 of [`./rocq/verify.sh`](./rocq/verify.sh) smoke-tests `api_eval_expr` on 26 binary64 and binary32 constant edge cases (`+/-0.0`, min/max subnormals, min/max normals, exact rationals, `+/-inf`, and `qNaN`).

### Trusted Toolchain

The Rocq `9.2.0` kernel and extractor; upstream `coq-compcert.3.18` (the definitions of `Clight`, `ClightBigstep`, `Cop`, `Ctypes`, `Memory`, `Values`, `Globalenvs`, `Events`, `Integers`, `Floats`, including the two parameters `Events.external_functions_sem` and `Events.inline_assembly_sem`); Flocq `4.2.2`; OCaml `5.5.2`; Zarith `1.14` / GMP; GCC and glibc for [`./rocq/float_shim_stubs.c`](./rocq/float_shim_stubs.c) (`-frounding-math`, `fesetround`); and the five sibling theories, themselves audited in their own `TCB_AUDIT.md` / `COMPARISON.md`.

### What Is Not in the Proof TCB

The mini-AST-to-Clight translators (`mini_type_to_clight`, `mini_expr_to_clight`, `mini_stmt_to_clight`) are Rocq definitions and the API theorems are stated through them, so they are verified code. What is unverified, and used for testing only, is the translation of C program text to the mini-AST and the comparison logic in [`./diff/diff_probe.ml`](./diff/diff_probe.ml), and the C99 oracle [`./diff/c99_engine_oracle.c`](./diff/c99_engine_oracle.c). An error there can hide a defect or report a false one in the differential results; it cannot make a Rocq theorem false.

---

## 3. C99 Oracle and Differential Probe Audit

[`./diff/run_diff.sh`](./diff/run_diff.sh) runs three parts inside `framac-analysis:latest`, offline, and writes [`./diff/diff_report.json`](./diff/diff_report.json) (`status: "passed"`, `seed: 42`, `random_cases: 150`, `20.612s`).

- **Part A, `Alarmset` API (`19,511` cases):** the extracted `api_as_*` operations and Frama-C's `Eva.Alarmset`, called directly, are compared against a reference model on a fixed pool and seeded random terms. `Engine_core`: `0` wf, `0` soundness, `0` law failures, `0` crashes. Frama-C: `0` soundness and `0` law failures; `573` exceptions, all attributed to `precond_alarmset_combine_inconsistent`; `859` non-canonical results, of which `212` are all-`True` sets with `is_empty = false`, attributed to `bug_alarmset_combine_noncanonical`.
- **Part B, C99 engine oracle (`92` programs, `17,251` records):** [`./diff/c99_engine_oracle.c`](./diff/c99_engine_oracle.c) (`3,272` LoC) holds strictly UB-free C99 programs between `PROG-BEGIN` / `PROG-END` markers, with declared input ranges (`IN`, `SPECIALS`) and observed variables (`OBS`), and a driver that prints the final value of every observed variable for each concrete run. It is compiled four ways (`gcc` and `clang`, each at `-std=c99 -O2` and `-O0` with `-Wall -Wextra -Werror`) and the four outputs must be byte-identical (`cmp`). Each program is analyzed from its declared input ranges by `Engine_core` (through the mini-AST) and by Eva in three configurations; every concrete final value must lie in the abstract post-state: `53,347` checks per analyzer in the default configuration and `106,694` more for Eva's two other configurations, `0` failures, `0` crashes, `0` `Engine_core` timeouts, `0` skipped programs.
- **Part C, generated snippets (`608` snippets, `19,693` runs):** seeded snippets in `19` families (`arith` `126`, `guard` `150`, `loop` `150`, `float` `75`, `nested` `24`, six memory families `75` in total, `8` fixed regression snippets). The concrete driver stops before every undefined behaviour it knows of; the four `gcc`/`clang` builds must agree, and `ubsan+asan+msan` builds check that the driver knows all of them (`3,523` runs stopped before undefined behaviour, `1,863` at a failing assertion, `140` by the step limit). `Engine_core`: `97,414` checks, `0` soundness failures, `0` crashes, `0` timeouts. Frama-C: `411,987` checks, `0` value failures, `0` reachability failures, `0` missed alarms, `0` proved failing assertions, `0` crashes.
- **Standalone reproducer:** `run_diff.sh` also runs the command-line reproducer of `bug_stale_status_after_tuning_revert`, its control and the concrete run; the report fails when the defect no longer reproduces.
- **UB hygiene (from the oracle's own header):** no signed overflow, no division by zero, no out-of-range shift, no out-of-bounds access, no uninitialized read, no out-of-range float-to-integer conversion on any declared input; results depend only on two's complement, the usual x86_64 type sizes, modular conversion to signed types, IEEE-754 round-to-nearest without contraction, and little-endian layout in the programs marked `ENDIAN little`.
- **Oracle independence:** soundness is decided from the concrete records and, in Part A, from an independent reference model; the probe never calls the extracted `Engine_core` code to decide whether a result is sound (`engine_core_failure_samples: []`, `framac_unexplained_samples: []`).
- **Probe limits:** `Engine_core` runs with widening fuel `40`, narrowing fuel `2` and a `60` s timeout per program; soundness is checked on the enumerated and sampled inputs of each program only; `Engine_core` is compared for precision with Eva's default configuration.
