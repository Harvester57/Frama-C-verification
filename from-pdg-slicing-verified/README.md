# Stage 43: `FromPdgSlicing_core` (`from-pdg-slicing-verified`)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A structured imperative language over integer locations with assignment, indirect store, array initialisation, sequence, conditional, while loop and inline assembly, with an interpreter over stores of integers. On it the model defines a dependency memory mapping locations to dependency zones, a dependence graph of nodes and typed edges with backward and forward closure, slicing marks with a statement slicer, and impact and scope helpers.
>
> **Central types:** `stmt` (inductive type, `8` constructors, [`FpsBase.v`](./rocq/FpsBase.v)); `expr` (inductive type, `4` constructors, [`FpsBase.v`](./rocq/FpsBase.v)); `from_mem` (inductive type, `3` constructors, [`FpsFrom.v`](./rocq/FpsFrom.v)); `pdg_graph` (record, `2` fields, [`FpsPdg.v`](./rocq/FpsPdg.v)).
>
> **Limits of the model:**
>
> - Locations are integers and a zone is a finite list of locations; bases, offsets and bit ranges are not distinguished. (`loc` in [`FpsBase.v`](./rocq/FpsBase.v))
> - The statement type has no call, goto or return form. (`stmt` in [`FpsBase.v`](./rocq/FpsBase.v))
> - Indirect reads and writes carry their possible target zone as a field of the syntax node. (`expr` in [`FpsBase.v`](./rocq/FpsBase.v))
> - Values are unbounded integers; the binary operators are addition, subtraction, multiplication, equality and less-than. (`binop` in [`FpsBase.v`](./rocq/FpsBase.v))
>
> **Operations:** `47` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v), and `28` more that model upstream logic (their names contain `upstream` or `buggy`). In the verified fork, of these operations: `4` class A1, `15` class B, `28` class C (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `2` of the operations that analyses call received the same arguments in every counted call. Analyses also call `6` functions of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-16`. The inputs of the differential script changed after its replay of `2026-12-14`, which therefore says nothing here. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Formal Rocq `9.2` + CompCert `3.18` (Track B) verification, OCaml `5.5.2`
extraction, and offline 5-part differential validation of Frama-C `35.0~~dev`
(`framac-dropin-src:local`, commit `438c6df4c2`) across the six coupled
dependency and program-transformation plug-ins: **`From`**, **`Pdg`**,
**`Slicing`**, **`Sparecode`**, **`Impact`**, and **`Scope`**.

Design rationale and upstream audit notes are in
[../docs/PLAN_FROM_PDG_SLICING_VERIFIED.md](../docs/PLAN_FROM_PDG_SLICING_VERIFIED.md);
trusted computing base boundaries are documented candidly in
[./TCB_AUDIT.md](./TCB_AUDIT.md).

## Verification Summary

| Metric | Value | Source |
| --- | --- | --- |
| Track / Stack | Track B (`rocq-core 9.2.0`, `coq-flocq 4.2.2`, `coq-compcert 3.18`, `OCaml 5.5.2`, `zarith 1.14`) | [./docker/Dockerfile.rocq](./docker/Dockerfile.rocq) |
| Rocq Modules / LoC | 10 `.v` files, 6,603 LoC (max 1,248 LoC/file) | [./rocq/rocq_report.json](./rocq/rocq_report.json) |
| Proved Statements | 195 total (87 `Theorem`s + 108 `Lemma`s) | [./rocq/rocq_report.json](./rocq/rocq_report.json) |
| Axiom Audit (`Print Assumptions`) | 87/87 audited: 83 Closed, 1 Stdlib.Reals-only, 3 CompCert bridge, 0 unexpected | [./rocq/axiom_coverage.json](./rocq/axiom_coverage.json) |
| Proof & Extraction Hygiene | 0 `Admitted`, 0 warnings, 0 `Obj.magic`, 0 `assert false`, 0 `==`, 0 mutable refs | [./rocq/verify.sh](./rocq/verify.sh) |
| Exported OCaml API | 75 `api_*` operations (47 verified + 28 `_upstream`), 100% covered in Part E | [./rocq/FromPdgSlicingApi.v](./rocq/FromPdgSlicingApi.v) |
| Confirmed Live Frama-C Defects | 20 (`FPS-01` .. `FPS-20`, GitHub `#311` .. `#330`), 20/20 reproduced live | [./diff/diff_report.json](./diff/diff_report.json) |
| Seeded Differential Corpus | 40 programs (`seed=42`), 4-way `gcc`/`clang` `-O0`/`-O2` + UBSan, 0 disagreements | [./diff/seeded_programs.py](./diff/seeded_programs.py) |
| Mutation Testing | 12/12 injected mutants caught (100%) | [./diff/diff_probe_extracted.ml](./diff/diff_probe_extracted.ml) |

## Rocq Module Layout

- [./rocq/FpsBase.v](./rocq/FpsBase.v) (478 LoC): Finite zones, concrete store/volatile semantics, expression non-interference (`eval_expr_noninterference`).
- [./rocq/FpsFrom.v](./rocq/FpsFrom.v) (792 LoC): `From` dependency lattice (`deps`, `dou`, `from_mem`), volatile-aware binding, fixed `CompoundInit` (`FPS-01`), simultaneous prototype `assigns` (`FPS-02`), recursion fallback (`FPS-03`), per-callee Callwise indirect-call merge and callsite reachability (`FPS-05`).
- [./rocq/FpsFromProof.v](./rocq/FpsFromProof.v) (945 LoC): End-to-end two-execution relational non-interference (`from_sound_gen`, `from_sound`) over direct/indirect stores, array initializers, volatile accesses, branches, loops, and inline assembly.
- [./rocq/FpsPdg.v](./rocq/FpsPdg.v) (561 LoC): Symmetric CFG predecessors (`cfg_succs_preds_sym`), post-dominator fixpoint soundness (`postdom_sound`), control-dependence soundness (`pdg_ctrl_sound`), PDG state merge/range-write (`pdg_partial_array_init_covers_all`), backward slice / forward impact closure (`pdg_slice_closed`, `pdg_impact_sound`), spec-only pre-state resolution (`pdg_spec_ret_uses_pre_state`), block exit-state lookup (`pdg_block_after_sees_body_write`), and signature merge (`pdg_sig_merge_preserves_implicit`).
- [./rocq/FpsSlicing.v](./rocq/FpsSlicing.v) (828 LoC): Slicing mark lattice (`mark_make_predicates`, `mark_lattice_laws`), statement slicing semantic preservation (`slice_sound`), interprocedural parameter pruning (`call_param_prune_sound`), global/annotation/non-termination preservation (`sparecode_sound`), and `InImpl`/`-slice-rd`/postcondition fixes.
- [./rocq/FpsImpactScope.v](./rocq/FpsImpactScope.v) (409 LoC): Forward impact soundness (`impact_sound`, `impact_enters_callee_ctrl`, `impact_add_todo_preserves_zones`, `impact_downward_inimpl_sound`, `impact_call_out_nonterm_safe`), `Datascope` redundant-alarm soundness (`datascope_rm_asserts_sound`), `BackwardScope` (`bw_scope_no_modif_swallow`), `Zones` (`zones_sound`, `zones_compound_init_preserves_elem0`), and visited-set `Defs` (`defs_sound`).
- [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (821 LoC): Faithful `_upstream` Frama-C `35.0~~dev` models and 20 `refute_buggy_*` / universally quantified `fixed_*_satisfies_spec` theorem pairs for `FPS-01` .. `FPS-20`.
- [./rocq/FromPdgSlicingApi.v](./rocq/FromPdgSlicingApi.v) (200 LoC): Extractable 75-operation API (`47` verified + `28` `_upstream`) with 8 top-level `api_*_spec` theorems.
- [./rocq/FromPdgSlicingCompCertBridge.v](./rocq/FromPdgSlicingCompCertBridge.v) (1,248 LoC): Direct bridge to upstream `coq-compcert 3.18` (`Clight`, `ClightBigstep`, `Memory`) proving `compcert_from_noninterference`, `compcert_slice_preserves_exec`, `compcert_impact_sound`, and `compcert_mem_store_disjoint_load`.
- [./rocq/Extract.v](./rocq/Extract.v) (321 LoC): Complete `Print Assumptions` audit and OCaml `5.5.2` extraction to [./rocq/extracted/from_pdg_slicing_core_rocq.ml](./rocq/extracted/from_pdg_slicing_core_rocq.ml) and [./rocq/extracted/from_pdg_slicing_core_rocq.mli](./rocq/extracted/from_pdg_slicing_core_rocq.mli).

## Confirmed Live Frama-C `35.0~~dev` Defects (`FPS-01` .. `FPS-20`)

Every defect below is confirmed live on `framac-dropin-src:local` (commit
`438c6df4c2`), tracked on GitHub (`Harvester57/Frama-C-verification`),
reproduced with paired controls in [./diff/live/manifest.json](./diff/live/manifest.json),
and refuted/fixed in [./rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v):

| ID | GitHub Issue | Plug-in | Failure Class | Summary |
| --- | --- | --- | --- | --- |
| `FPS-01` | `#311` | `From` | Soundness | Local array `CompoundInit` overwrites explicit initializers with `Deps.bottom` (`\result FROM \nothing`) |
| `FPS-02` | `#312` | `From` | Soundness | Prototype `assigns` clobbers overlapping clauses via sequential strong updates |
| `FPS-03` | `#313` | `From` | Soundness | Functionwise `-deps` returns empty/bottom on recursion, dropping `y` on 0-alarm unrolled recursion |
| `FPS-04` | `#314` | `From` / `Pdg` / `Sparecode` | Soundness | Strong updates ignore `volatile` qualification (`\result FROM \nothing`; dropped volatile accesses) |
| `FPS-05` | `#315` | `From` (`Callwise`) | Soundness | `-calldeps` merges indirect calls per callsite (leaking dead formals `p1`, `q2`) and checks global reachability |
| `FPS-06` | `#316` | `Pdg` (`ctrlDpds`) | Soundness | Asymmetric `PdgPostdom.preds` drops outer-loop entry on nested loops; `-slice-return` deletes `if (cond)` and returns `1` instead of `0` |
| `FPS-07` | `#317` | `Pdg` (`build`) | Soundness | `process_init` ignores implicit zero-init in partial array `CompoundInit`; `-slice-return` emits uninitialized stack read (UB) |
| `FPS-08` | `#318` | `Pdg` (`build`) | Soundness | Indirect-call `CallCtrl` omits `func_dpds`/`VarDecl`; `-slice-assert` emits `(*p)()` with undeclared `p` |
| `FPS-09` | `#319` | `Pdg` (`build`) | Soundness | Spec-only `finalize_pdg` resolves `\result` in post-`assigns` state, dropping `In(g)` |
| `FPS-10` | `#320` | `Pdg` (`sets`) | Soundness | `find_location_nodes_at_stmt ~before:false` reads entry `stmt.succs` on `Block`, missing inner writes |
| `FPS-11` | `#321` | `Pdg_types` (`pdgIndex`) | Crash | `Signature.merge` asserts `implicit_inputs = []`, crashing `Slicing.Api.Request.merge_slices` with `Assert_failure` |
| `FPS-12` | `#322` | `Sparecode` | Soundness | Mutates signatures of address-taken functions, `extern` decls, and `main(argc, argv)` |
| `FPS-13` | `#323` | `Sparecode` | Soundness | Ignores `-sparecode-no-annot` (valid assert becomes false), ignores `-eva-use-spec`, deletes `while(1){}` |
| `FPS-14` | `#324` | `Slicing` | Soundness | `apply_change_call` filters `InImpl` via C-only `Inout`, deleting `g = 42` while keeping `assert g == 42` |
| `FPS-15` | `#325` | `Slicing` | Soundness | `-slice-rd` misses `return x`, `fun_postcond_visible` keeps false `\forall`, `Mark.is_data`/`is_addr` swapped |
| `FPS-16` | `#326` | `Impact` | Soundness | `filter` unconditionally drops callee `InCtrl` entry node, missing `G = 1` inside `if (x) callee()` |
| `FPS-17` | `#327` | `Impact` | Soundness | Misses downward `InImpl` propagation without `SigCallKey` and filters by `over_inputs_if_termination` |
| `FPS-18` | `#328` | `Impact` | Soundness + Crash | `add_to_do_aux` overwrites `cur.zone` (dropping `ua = s.a`); `all_call_out_nodes` crashes `Not_found` on non-terminating callee |
| `FPS-19` | `#329` | `Scope` (`Datascope`) | Soundness | `-eva-remove-redundant-alarms` ignores `AAssert` behavior guards and inline `Asm` outputs, proving FALSE assertions Valid |
| `FPS-20` | `#330` | `Scope` | Soundness + Non-term | `BackwardScope` swallows `Modif` on non-`Instr`; `Zones` drops `CompoundInit`/call/loop defs and hangs on loop swap; `Defs` diverges on recursion |

## Reproducing Offline

1. **Rocq verification & extraction (6/6 gates offline)**:
   Run [./rocq/verify.sh](./rocq/verify.sh) inside the offline Track B image
   built from [./docker/Dockerfile.rocq](./docker/Dockerfile.rocq).
2. **5-part differential suite (offline)**:
   Run [./diff/run_diff.sh](./diff/run_diff.sh) inside `framac-dropin-src:local`
   (`--network=none`) to regenerate [./diff/diff_report.json](./diff/diff_report.json).
3. **Host QA test suite**:
   Run `python -m pytest from-pdg-slicing-verified/tests -n 0` from the
   repository root (see [./tests/test_from_pdg_slicing_verified.py](./tests/test_from_pdg_slicing_verified.py)).
