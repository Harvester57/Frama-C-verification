# Stage 43 Verification Plan: `FromPdgSlicing_core` (`from-pdg-slicing-verified/`)

## 1. Scope & Target

Stage 43 (`FromPdgSlicing_core`) formally specifies, proves sound, extracts to OCaml `5.5.2`, bridges directly to upstream `coq-compcert.3.18`, and differentially validates the five coupled dependency, slicing, impact, and scope plug-ins of Frama-C `35.0~~dev` (`framac-dropin-src:local`, commit `438c6df4c2`):

1. **`From`** (`plugins/from/src/`): `from_memory.ml`, `from_compute.ml`, `functionwise.ml`, `callwise.ml`, `from_register.ml`
2. **`Pdg`** (`plugins/pdg/src/` & `pdg_types/`): `build.ml`, `ctrlDpds.ml`, `pdg_state.ml`, `annot.ml`, `marks.ml`, `sets.ml`, `pdgIndex.ml`, `pdgMarks.ml`, `pdgTypes.ml`
3. **`Slicing` & `Sparecode`** (`plugins/slicing/src/`, `plugins/sparecode/src/`): `fct_slice.ml`, `slicingMarks.ml`, `slicingActions.ml`, `slicingSelect.ml`, `slicingTransform.ml`, `slicingCmds.ml`, `api.ml`, `spare_marks.ml`, `globs.ml`, `transform.ml`
4. **`Impact`** (`plugins/impact/src/`): `compute_impact.ml`, `pdg_aux.ml`, `reason_graph.ml`, `register.ml`
5. **`Scope`** (`plugins/scope/src/`): `datascope.ml`, `defs.ml`, `zones.ml`, `scope.ml`

## 2. Upstream Audit Summary (20 Confirmed Live Defects, `#311`--`#330`)

Every defect below was confirmed live against Frama-C `35.0~~dev` (`commit 438c6df4c2`) and immediately filed on `Harvester57/Frama-C-verification`:

| Defect | Issue | Plugin | Class | Upstream File & Lines | Summary |
| --- | --- | --- | --- | --- | --- |
| `FPS-01` | `#311` | `From` | Soundness | `from_compute.ml:420-436` | Local array `CompoundInit` strong-overwrites explicit initializers with `Deps.bottom` (`\result FROM \nothing`) |
| `FPS-02` | `#312` | `From` | Soundness | `from_compute.ml:63-78, 103-123` | Prototype `assigns` clobbers overlapping clauses via sequential strong updates |
| `FPS-03` | `#313` | `From` | Soundness | `from_compute.ml:551-553, 602-606, 632` | Functionwise `-deps` returns empty/bottom on recursion, dropping deps on 0-alarm unrolled recursion |
| `FPS-04` | `#314` | `From`/`Pdg`/`Sparecode` | Soundness | `from_compute.ml:293-305`, `pdg/build.ml:590-612`, `spare_marks.ml:267-279` | Strong updates ignore `volatile` qualification (`\result FROM \nothing`; dropped volatile accesses) |
| `FPS-05` | `#315` | `From` (`-calldeps`) | Soundness/Functional | `callwise.ml:74-113`, `from_compute.ml:502, 582` | `-calldeps` leaks dead callee formals on indirect calls and marks non-terminating calls terminating via global reachability |
| `FPS-06` | `#316` | `Pdg`/`Slicing` | Soundness | `pdg/ctrlDpds.ml:207-227` | Asymmetric `PdgPostdom.preds` on nested loops drops `if (cond)` ctrl-dpd, causing `-slice-return` to miscompile `f(1,1,1)` from `0` to `1` |
| `FPS-07` | `#317` | `Pdg`/`Slicing` | Soundness | `pdg/build.ml:836-843` | `process_init` ignores implicit zero-init in partial array `CompoundInit`, causing `-slice-return` to emit uninitialized stack read (UB) |
| `FPS-08` | `#318` | `Pdg`/`Slicing` | Soundness | `pdg/build.ml:680-688` | Indirect-call `CallCtrl` omits `func_dpds`/`VarDecl`, causing `-slice-assert` to emit `(*p)()` with undeclared `p` |
| `FPS-09` | `#319` | `Pdg` | Soundness | `pdg/build.ml:545-579` | `finalize_pdg` for spec-only functions resolves `\result` in post-`assigns` `new_state`, dropping `In(g)` |
| `FPS-10` | `#320` | `Pdg` | Soundness | `pdg/sets.ml:128-137` | `find_location_nodes_at_stmt ~before:false` reads entry `stmt.succs` on `Block`, missing writes inside the block |
| `FPS-11` | `#321` | `Pdg`/`Slicing` | Crash | `pdg/pdg_types/pdgIndex.ml:246-256` | `Signature.merge` asserts `implicit_inputs = []`, crashing `Slicing.Api.Request.merge_slices` on any function reading a global |
| `FPS-12` | `#322` | `Sparecode` | Soundness | `sparecode/transform.ml:34-36, 119-148` | Mutates signatures of address-taken functions, `extern` declarations, and `main(argc, argv)`, producing ill-typed/undeclared C |
| `FPS-13` | `#323` | `Sparecode` | Soundness | `sparecode/transform.ml:69-76, 136-148`, `spare_marks.ml:267-279` | Ignores `-sparecode-no-annot` (valid assert becomes false), ignores `-eva-use-spec` (invalid `void` cast), deletes `while (1) {}` |
| `FPS-14` | `#324` | `Slicing` | Soundness | `slicing/fct_slice.ml:410-419, 1293-1305` | `apply_change_call` filters `InImpl` via C-only `Inout`, deleting `g = 42` while keeping `assert g == 42` |
| `FPS-15` | `#325` | `Slicing` | Soundness | `slicingCmds.ml:91-115`, `slicingTransform.ml:51-61, 262-318`, `api.ml:93-94` | `-slice-rd` misses `return x`, `fun_postcond_visible` keeps false `\forall`, single-callee fnptr emits bodyless `static`, `Mark.is_data`/`is_addr` swapped |
| `FPS-16` | `#326` | `Impact` | Soundness | `impact/compute_impact.ml:168-172, 310-339` | `filter` unconditionally drops `InCtrl` entry node into callees, missing `G = 1` inside `if (x) callee()` |
| `FPS-17` | `#327` | `Impact` | Soundness | `impact/compute_impact.ml:294-366`, `pdg_aux.ml:153-168` | Misses downward `InImpl` propagation when no `SigCallKey` is impacted and filters `InImpl` by `over_inputs_if_termination` |
| `FPS-18` | `#328` | `Impact` | Soundness/Crash | `impact/compute_impact.ml:202-215`, `pdg_aux.ml:180-198` | `add_to_do_aux` overwrites `cur.zone` (dropping `int ua = s.a`), and `all_call_out_nodes` crashes `Not_found` on nonterm indirect callee |
| `FPS-19` | `#329` | `Scope` (`RedundantAlarms`) | Soundness | `scope/datascope.ml:112, 467-485` | `-eva-remove-redundant-alarms` ignores `AAssert` behavior guards and `Asm` outputs, marking FALSE assertions `[ Valid ]` |
| `FPS-20` | `#330` | `Scope` (`Datascope`/`Zones`/`Defs`) | Soundness/Nonterm | `datascope.ml:193, 220-222`, `zones.ml:135-139, 201-202, 222`, `defs.ml:48-124` | `BackwardScope` swallows `Modif` on non-`Instr`; `Zones` drops defs (`CompoundInit`, call, loop) and hangs on loop swap; `Defs` diverges on recursion |

## 3. Rocq `9.2` + CompCert `3.18` (Track B) Module Decomposition

All `.v` files live in [from-pdg-slicing-verified/rocq/](../from-pdg-slicing-verified/rocq/), kept modular (`<= 1,500` lines each, zero `Admitted`, zero custom axioms, ASCII/LF):

1. **`FpsBase.v`**: Common finite-set/zone/location algebra (`Z`-indexed locations & volatile tags), deterministic relational store semantics (`store := loc -> Z`, volatile oracle streams), expression/statement mini-IMP+call+array+pointer+annot IR, and small/big-step fuel-indexed concrete execution.
2. **`FpsFrom.v`**: Verified `From` abstract domain (`Deps`, `DepsOrUnassigned`, `FromMem`, `FromSummary`), semilattice laws, `compose`/`substitute` algebraic laws (with `Bottom` absorbing and `substitute Top bot = bot`), volatile-aware strong/weak update, fixed array `CompoundInit` (zero-init before explicit fold), simultaneous prototype `assigns` merge, recursive call fixpoint/`Top` fallback, and per-callee `Callwise` summary merging (`callwise_indirect_no_formal_leak`, `callwise_nonterm_is_bottom`).
3. **`FpsFromProof.v`**: End-to-end two-execution relational non-interference soundness theorem **`from_sound`** (and generalized `from_sound_gen`) covering direct, address, control, array-initializer, volatile, branch, loop-fixpoint, and inline-assembly dependencies.
4. **`FpsPdg.v`**: Verified CFG symmetry (`succs`/`preds` transpose invariant), greatest-fixpoint post-dominator computation (`ToReturn` / `ToInfinity`), control-dependence construction, `PdgState` (`loc_info`, `under_outputs`) with dedicated `Bottom`/`Top` and fixed partial `CompoundInit` + `volatile` + indirect-call `CallCtrl` `func_dpds` + pre-state spec `\result` + exit-successor `~before:false` lookup, backward/forward reachability closures, and soundness theorems **`postdom_sound`**, **`pdg_data_addr_sound`**, **`pdg_ctrl_sound`**, **`pdg_slice_closed`**, **`pdg_impact_sound`**.
5. **`FpsSlicing.v`**: Verified 9-element `SlicingMarks` distributive lattice (`Bot < Spare < {A,D,C} < {AD,AC,DC} < ADC`) and `MarkPair` (`m1, m2`), 4-element `BoolMark` lattice for `Sparecode`, interprocedural mark propagation without C-only `Inout` filtering of ACSL `InImpl`, ABI/signature-preservation guard (address-taken, `extern`, `main`), annotation/postcondition/volatile/non-termination preservation, `-slice-rd` including `Return`, and semantic preservation theorems **`slice_sound`** and **`sparecode_sound`** (including interprocedural call-parameter pruning and global-initializer pruning).
6. **`FpsImpactScope.v`**: Verified `Impact` worklist fixpoint (allowing `InCtrl` entry node, triggering downward `InImpl` propagation via `over_inputs`, joining `cur.zone` in `add_to_do`, safe non-terminating callee handling) with **`impact_sound`**; verified `Scope` (`Datascope` forward/backward + behavior- and `Asm`-aware `rm_asserts`, `Zones` backward fixpoint with monotone join + threaded `CompoundInit` + separated post-call `process_froms`, `Defs` visited-guarded interprocedural reaching definitions) with **`datascope_rm_asserts_sound`**, **`zones_sound`**, and **`defs_sound`**.
7. **`NegativeWitnesses.v`**: Faithful `_upstream` models of Frama-C `35.0~~dev` for all 20 confirmed defects (`FPS-01`..`FPS-20`) with proved `refute_buggy_*` and universally quantified `fixed_*_satisfies_spec` theorem pairs.
8. **`FromPdgSlicingApi.v`**: Extractable `api_*` interface exposing all 75 verified operations and `_upstream` mirrors, with `api_*_spec` soundness theorems.
9. **`FromPdgSlicingCompCertBridge.v`**: Direct bridge to upstream `coq-compcert.3.18` (`compcert.lib.Integers`, `compcert.common.Values`, `compcert.common.Memory`, `compcert.cfrontend.Cop`, `compcert.cfrontend.Clight`, `compcert.cfrontend.ClightBigstep` — zero manual CompCert mirrors) proving:
   - Two-execution relational non-interference for `From` over `ClightBigstep.exec_stmt` (`compcert_from_noninterference`);
   - Semantic preservation of statement/variable slicing over `ClightBigstep.exec_stmt` (`compcert_slice_preserves_exec`);
   - Forward `Impact` soundness over `ClightBigstep.exec_stmt` (`compcert_impact_sound`);
   - Disjoint memory store/load frame preservation (`compcert_mem_store_disjoint_load`).
10. **`Extract.v`**: Complete `Print Assumptions` audit over every top-level `Theorem` and `Corollary`, plus OCaml `5.5.2` extraction to `extracted/from_pdg_slicing_core_rocq.{ml,mli}` using the byte-identical `zarith_shim.ml` from [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).

## 4. Verification & Differential Validation Plan

- **`docker/Dockerfile.rocq`**: Track B image with identical `RUN` layers before `LABEL` as [wp-region-why3-verified/docker/Dockerfile.rocq](../wp-region-why3-verified/docker/Dockerfile.rocq).
- **`rocq/verify.sh`**: 6 offline gates (source hygiene + byte-identical `zarith_shim.ml`, clean `dune build`, 3-class `Print Assumptions` audit with `unexpected_axioms: []`, extraction byte-identity + OCaml hygiene, standalone OCaml compile + `.mli` + smoke test, negative-witness cross-check against `diff_report.json`).
- **`diff/` (5-Part Offline Suite in `framac-dropin-src:local`)**:
  - **Part A**: C99 ground-truth oracle (`c99_fps_oracle.c`, 4-way `gcc`/`clang` x `-O0`/`-O2` + ASan/UBSan clean) validating non-interference and sliced-program equivalence against extracted OCaml.
  - **Part B**: Live Frama-C `35.0~~dev` reproducers + paired controls (`diff/live/` + `manifest.json`) confirming all 20 defects (`FPS-01`..`FPS-20`, `#311`..`#330`), including C99 runtime witnesses for miscompiled slices (`FPS-06`, `FPS-07`, `FPS-12`) and false-Valid assertions (`FPS-19`).
  - **Part C**: Seeded C program corpus (`seed=42`, `40` programs) run through `-deps`, `-pdg`, `-slice-return`, `-sparecode-analysis`, and `-impact-pragma`, with 4-way (`gcc`/`clang` `-O0`/`-O2` + UBSan) execution comparing original vs. `-print -ocode` sliced/pruned binaries (`0` unexplained soundness disagreements).
  - **Part D**: Direct in-process Frama-C OCaml probe (`diff_probe_upstream.ml`) querying live `From`/`Pdg`/`Slicing`/`Impact`/`Scope` APIs against extracted `_upstream` models.
  - **Part E**: Extracted OCaml sweep (`diff_probe_extracted.ml`) covering 100% of exported `api_*` functions, Part A oracle replay, all 20 negative witnesses, and mutation testing catching 100% of injected mutants.
