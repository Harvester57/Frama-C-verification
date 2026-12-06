# Architecture & Verification Plan: Formally Verified `Gauges_core` (`gauges-verified/`)

> **Status: COMPLETED (Shipped in [`../gauges-verified/`](../gauges-verified/README.md))**
>
> Sections 0 to 2 are the plan as executed. Section 3 records the deviations from it and the shipped results, with figures from [`../gauges-verified/rocq/rocq_report.json`](../gauges-verified/rocq/rocq_report.json) and [`../gauges-verified/diff/diff_report.json`](../gauges-verified/diff/diff_report.json).

---

## 0. Goal

`Gauges_core` is Frama-C `34.0~beta`'s affine loop-counter relational domain (`src/plugins/eva/domains/gauges/gauges_domain.ml`, `1,282` LoC, module `G` and the `Abstract_domain.Leaf` wrapper `D`), specified, implemented and proved in Rocq `9.2.0` on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md), composed on the sibling theories `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md)) and `CvalueVerified` ([`../cvalue-verified/README.md`](../cvalue-verified/README.md)), bridged to upstream CompCert `3.18` with zero manual mirrors, extracted to OCaml and compared with live Frama-C and a four-way `gcc`/`clang` C99 oracle.

---

## 1. Architecture (`gauges-verified/`)

### 1.1 Frozen design decisions (Phase 0, [`../gauges-verified/rocq/GaugesTypes.v`](../gauges-verified/rocq/GaugesTypes.v))

1. **Stack and staging.** [`../gauges-verified/docker/Dockerfile.rocq`](../gauges-verified/docker/Dockerfile.rocq) differs from the `Engine_core` image only in its `LABEL`. The theory `GaugesVerified` declares `(theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified)` and is built in an isolated staging workspace with unmodified copies of the four sibling theories. `zarith_shim.ml` is a byte-identical copy of [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml). The domain is integer-only: no float shim.
2. **The types follow the source, not a sketch.** Upstream has `PreciseIteration of int | MultipleIterations of {nb; coeffs}` and a state `MV.t * (stmt * iteration_info) list`; the frozen types are `iter_info` and `gstate` with the loops listed innermost first. `Bounds` (`gbounds`) is one type used both for counter bounds (`wf_nb`: finite lower end `>= 0`) and for coefficients (any sign, either end infinite).
3. **Values.** Invariant 2 of `MV` (an integer, or a pointer into one base with an integer offset) is the type itself: `gval` is one `CvalueVerified` base (`0` is NULL) and one non-empty `IvalVerified` congruence interval. `gv_to_cval` gives the same value as a `CvalueVerified` `cval`. Small integer sets of `Cvalue.V` are not kept; this only costs precision.
4. **Maps.** `MV` and `MC` are association lists (`amap`) with first-binding-wins lookup and no canonical form. A missing key is top in `MV` and a zero coefficient in `MC`.
5. **Concretization.** A concrete state is an environment `base_id -> (base_id * Z)` plus one ghost counter per enclosing loop. A tracked base is its constant part plus one displacement per loop, and the displacement `d` of a loop with counter `lam` and coefficient `[m, M]` satisfies `lam * m <= d <= lam * M` (an infinite end leaves that side free) and `d = 0` when `lam = 0` (`in_scaled`). It is not "`d = k * lam` for one `k`": increments of `1` then `2` give `3` after two iterations.
6. **Totality.** Upstream `assert false` paths become options: `g_store_gauge` fails on a non-zero coefficient facing a `PreciseIteration` loop, joins of states with different loop stacks (`MessyJoin`) return `None`. `g_extract_gauge` is the total version of gauge extraction; upstream's truncating `gauge_from_state` is studied as a negative witness.
7. **Parallel-phase seam.** `GaugesTypes.v` holds every definition `GaugesTransfer.v` needs from the lower layers (bounds, values, gauges, `g_extract_gauge`, `g_eval_gauge`, `g_store_gauge`, `g_kill_base`, `g_top`). Their soundness statements are frozen as a contract (names and statements) that `GaugesBounds.v` proves and `GaugesTransfer.v` relies on.
8. **Modelled away.** Bases with variable validity (weak bases), `function_calls_handling` other than the shipped `IntraproceduralNonReferenced`, and memexec are outside the model. Tracked variables are non-global, non-address-taken integer or pointer scalars, so indirect writes cannot reach them.

### 1.2 Axiom footprint (measured in Phase 0)

`Print Assumptions` inside the staging build: `IvalArith.add_sound`, `scale_sound`, `neg_sound`, `cast_sound`, `IvalLattice.join_sound`, `widen_sound`, `narrow_sound`, `CvalPointerArith.cv_add_untyped_sound_int`, `CvalLattice.cv_join_sound` and the `GaugesTypes` lemmas are all `Closed under the global context`. `Clight.eval_expr` depends on the 4 standard `Stdlib.Reals` axioms and `ClightBigstep.exec_stmt` additionally on CompCert's own `Events.external_functions_sem` and `Events.inline_assembly_sem`. The audit therefore has the three classes of `Engine_core`: closed (every theorem of the types, bounds, lattice, transfer, API and negative-witness files), `Stdlib.Reals`-only, and upstream-CompCert-parameters (only theorems stated over `Clight` / `ClightBigstep`). No axiom of our own is allowed.

### 1.3 Modular proof stack

1. `GaugesTypes.v` (frozen): types, concretization, primitive definitions.
2. `GaugesBounds.v`: soundness of `Bounds`, values, gauges and state accessors (the contract), plus the `MV` / `MC` map operations (`delta_mv`, `mv_minus_mc`, `forget`).
3. `GaugesLattice.v`: `enter_loop`, `inc`, `leave_loop`, `join`, `is_included`, `widen`, `narrow`, `kill_bases`.
4. `GaugesTransfer.v`: expression translation with overflow and cast guards, assignment, backward loop-counter reduction, variable evaluation.
5. `GaugesApi.v`: non-dependent `GAUGES_CORE` extraction API.
6. `GaugesCompCertBridge.v`: `compcert.lib.Integers`, `compcert.common.Values`, `compcert.cfrontend.Clight` / `ClightBigstep`. Tracked variables are Clight temporaries, so the bridge works on `temp_env` and needs no memory model.
7. `NegativeWitnesses.v`, `Extract.v`, `verify.sh`.

### 1.4 C99 oracle contract (shared by `oracle-builder` and `diff-hunter`)

[`../gauges-verified/diff/c99_gauges_oracle.c`](../gauges-verified/diff/c99_gauges_oracle.c) is one self-contained C99 file.

- **Program markers.** Each program is a function `static void prog_<n>(...)` between the comments `/* PROG-BEGIN id=<n> name=<ident> */` and `/* PROG-END id=<n> */` (ids consecutive from 1, at least one parameter). Inside the markers, each alone on its line: one `/* IN <param> <lo> <hi> */` per parameter (inclusive decimal range) and one `/* OBS <name> <kind> */` per observed local with kind `int`, `uint`, `long`, `ulong` (the value, 32 or 64 bits) or `ofs <array>` (a pointer, observed as its signed byte offset from the start of the named local array).
- **Body, snapshots and epilogue.** Everything between the opening brace and the comment `/* EPILOGUE */` is the analyzable body, with a single exit at its end. A statement `SNAP(<point>, <name>);` (alone on its line, `<point>` a decimal id unique in the program, `<name>` an observed local) records the current value of the local each time it is executed, inside or outside loops. The lines `OBSERVE(<k>, <name>);` after the epilogue belong to the driver and record the final value of the k-th observed local.
- **Analyzable subset.** Locals only. Fixed-width integer types of 8 to 64 bits, pointers into one-dimensional constant-size local arrays; assignments, compound assignments, `++` / `--` as statements, `if` / `else`, `while`, `do`-`while`, `for`, `break`, `continue`, braced blocks, loops nested up to depth 3. No function calls, `switch`, `goto`, `return`, comma or conditional operator, and no undefined or unspecified behaviour on any input of the declared ranges. Unsigned wraparound and narrowing conversions are allowed and are part of what is tested.
- **Output.** One line per snapshot execution, `S <id> <point> <in0> ... <ink> | <name>=<hex>`, and one line per run, `R <id> <in0> ... <ink> | <name0>=<hex0> ... <namem>=<hexm>`. Inputs are decimal; values are exactly 16 lowercase hexadecimal digits (sign-extended for `int`, `long` and `ofs`, zero-extended for `uint`, `ulong`). A final line `TOTAL <records>` counts the `S` and `R` lines.
- **Build contract.** Byte-identical output across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0` with `-std=c99 -Wall -Wextra -Werror`; deterministic input enumeration (full ranges when small, otherwise corners and samples from a fixed-seed generator); at least `15,000` records.

---

## 2. Phased Execution (Swarm Topology)

| Phase | Worker | Files |
| :--- | :--- | :--- |
| 0 | coordinator | `docker/Dockerfile.rocq`, `rocq/dune`, `rocq/dune-project`, `rocq/zarith_shim.ml`, `rocq/GaugesTypes.v`, this plan |
| 1 | `bounds-lattice-prover` | `rocq/GaugesBounds.v`, `rocq/GaugesLattice.v` |
| 1 | `transfer-prover` | `rocq/GaugesTransfer.v`, `rocq/GaugesApi.v` |
| 1 | `oracle-builder` | `diff/c99_gauges_oracle.c` |
| 2 | `compcert-prover` | `rocq/GaugesCompCertBridge.v`, `rocq/Extract.v` |
| 2 | `diff-hunter` | `diff/diff_probe.ml`, `diff/run_diff.sh` |
| 3 | `witness-prover` | `rocq/NegativeWitnesses.v`, `rocq/verify.sh`, `rocq/rocq_report.json` |
| 3 | `qa-auditor` | `tests/test_gauges_verified.py`, `README.md`, `TCB_AUDIT.md`, this plan, root `README.md`, `pyproject.toml` |

- **Gate 1:** offline Rocq build of Phase 1 and four-way C99 oracle agreement.
- **Gate 2:** offline build and extraction, live differential probe, defect catalog.
- **Final gate:** `verify.sh`, all host gates across the eight domains, and the offline Docker integration suite.

A live Frama-C defect is catalogued only when a live `frama-c -eva -eva-domains gauges` run or a direct call of the installed module contradicts the C oracle or crashes. Per Section 1 of [`../AGENTS.md`](../AGENTS.md) no upstream report is created in this repository.

---

## 3. Deviations and Results

### 3.1 Deviations from the plan

1. **Composition.** The dune stanza lists the four sibling theories as planned, but the `.v` files import only `IvalVerified` and `CvalueVerified`.
2. **API size.** `GaugesApi.v` exports 92 operations. Six of them (`api_fits_in_type_upstream`, `api_gauge_from_state_upstream`, `api_translate_exp_upstream`, `api_assign_upstream`, `api_join_upstream`, `api_widen_upstream`) are faithful transcriptions of upstream code, added so that the probe can run them; they are not verified operations.
3. **Three explicit pointer assumptions.** `GaugesTransfer.v` states A1 (offsets into a variable never overflow), A2 (absolute-address pointer arithmetic wraps at pointer width without alarm) and A3 (a pointer cast to a narrower integer is an unknown integer). The verified `g_fits_in_type` never skips the range check for a pointer type (A2) and refuses a pointer cast to a narrower integer (A3); the transcribed upstream function does neither, which is the subject of the two live defects.
4. **Bridge scope.** The bridge covers integer temporaries and counted `Sloop` loops. Pointer arithmetic is not bridged, because CompCert's `Ptrofs.add` wraps and A1 says offsets do not. Memory-resident variables, calls, `switch`, `goto` and floats are not covered, there is no nested-loop instance, the theorems hold for terminating executions and claim nothing for `Out_return`, and the two example theorems are conditional on the temporary holding an integer at exit.
5. **Negative-witness classes.** The class of an entry (`bug`, `design`, `precond`, `cand`) is a field of a `WITNESS` line, not part of a theorem name, so that an entry can be reclassified without touching a proof. Only entries confirmed live by the probe are of class `bug`.
6. **Part E of the probe.** Sections 0 to 2 do not describe it: the probe registers the extracted code as two Eva domains through hand-written glue. The glue is trusted testing code: it canonicalises states and replaces a `None` join by a top state.
7. **Oracle readings.** The oracle uses an `OBSERVE_BASE` extension for pointer offsets and a few readings of the contract of Section 1.4, listed in the header of the oracle file.
8. **Build warning.** The build of the gauges theory emits one warning (`gauges_build_warning_count: 1`).

### 3.2 Proof figures

| File | Lines | Theorems | Lemmas |
| :--- | ---: | ---: | ---: |
| `GaugesTypes.v` | 661 | 0 | 7 |
| `GaugesBounds.v` | 2,083 | 120 | 72 |
| `GaugesLattice.v` | 1,544 | 42 | 51 |
| `GaugesTransfer.v` | 2,090 | 37 | 65 |
| `GaugesApi.v` | 440 | 18 | 0 |
| `GaugesCompCertBridge.v` | 2,204 | 73 | 40 |
| `NegativeWitnesses.v` | 833 | 42 | 5 |
| `Extract.v` | 621 | 0 | 0 |
| Total | `10,476` | `332` | `240` |

`verify.sh` passes 6/6 gates. Of the `332` theorems, `305` are closed under the global context, `10` depend only on the 4 standard `Stdlib.Reals` axioms and `17` additionally on CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`; all `27` are bridge theorems. There is no `Admitted` and no axiom of our own. The extraction has `2,235` lines and references 24 names of the Zarith shim.

### 3.3 Differential figures

- C99 oracle: `143` programs, `20,433` records, four-way agreement (the contract asked for at least `15,000`).
- Live gauges domain on the oracle programs: `25,908` checks in 4 option sets, `0` failures.
- Live gauges domain on `150` generated snippets: `149,512` checks in 14 option sets and as many in the control runs, `0` failures.
- Extracted code as an Eva domain: `77,581` checks for the verified operations and as many for the upstream variants, `0` soundness failures, `0` crashes; per configuration `172` to `503` joins fell back to top in the glue.
- Precision at the show points of the default run: against upstream's gauges domain the extracted domain is equal on `630` and `1,969` points, tighter on `1` and `4`, and less precise on `3` and `99` (oracle programs and snippets).

### 3.4 Findings

Live defects of Frama-C `34.0~beta` (2), listed for later packaging in the `frama-c` repository:

- `bug_gauges_pointer_narrow_cast`, category `soundness`: a pointer cast to a narrower integer keeps the gauge of the pointer; a reachable branch is reported dead with `0` alarms.
- `bug_gauges_absolute_pointer_wrap`, category `soundness_outside_iso_c`: with `-warn-unsigned-overflow` the range check is skipped for pointer arithmetic. The reproducer is undefined behaviour in ISO C (arithmetic on an absolute address, reported by the sanitizer); the result is unsound only with respect to Eva's own wrapping semantics for absolute addresses.

Model-level findings, proved on the transcription only and never shown reachable from a C program (5): `design_join_iterations_swap`, `design_messy_join`, `design_gauge_from_state_truncation`, `design_bounds_delta_not_pointwise`, `design_mul_ct_zero_imprecise`.

Documented preconditions (3): `precond_backward_loop_distinct_ids`, `precond_store_gauge_precise_coeff`, `precond_empty_loop_stack`.

The probe also records 8 rejected candidates; some of the rejections rest on manual container runs that `run_diff.sh` does not replay. Details are in [`../gauges-verified/README.md`](../gauges-verified/README.md).

### 3.5 Limitations

The limits of the model, of the bridge and of the evidence are listed in [`../gauges-verified/README.md`](../gauges-verified/README.md) and [`../gauges-verified/TCB_AUDIT.md`](../gauges-verified/TCB_AUDIT.md). In short: the model is a transcription compared with upstream by testing; the pointer cases rest on A1 to A3; the bridge is a fragment; and the domain is not wired into Eva.
