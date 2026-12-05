# Architecture & Verification Plan: Formally Verified `Gauges_core` (`gauges-verified/`)

> **Status: IN PROGRESS (Phase 0 frozen)**
>
> This plan is rewritten as shipped and marked COMPLETED at the end of Phase 3.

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
