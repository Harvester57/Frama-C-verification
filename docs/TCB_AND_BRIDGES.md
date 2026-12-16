# Trusted Computing Base, Axiom Audits, and CompCert 3.18 Bridges

Back to [repository overview](../README.md).

<!-- BEGIN GENERATED: stage-audits (python tools/ledger/render_docs.py) -->
## 1. Per-Stage TCB Audits and Technical Reports

Each row links a stage's audit document and gives its `Print Assumptions` audit. The six columns headed *Relayed* are copied from the stage's committed `rocq/rocq_report.json`, which its `verify.sh` wrote when it last ran in the proof image. The ledger does not run Rocq, so it has not recomputed them. The last two columns are computed by [`../tools/ledger/build_ledger.py`](../tools/ledger/build_ledger.py): *Report vs sources* compares the report's per-file `Theorem` and `Lemma` counts with the committed `.v` files, and *Shim lines* counts the hand-written files linked with the extracted code. `n/r` means the report does not state the figure.

| # | Core | Audit document | Relayed: theorems | Relayed: audited | Relayed: closed | Relayed: `Stdlib.Reals` axioms only | Relayed: `Stdlib.Reals` + CompCert `Events` | Relayed: unexpected axioms | Report vs sources | Shim lines |
| :-: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| 1 | **`Ival_core`** | [`../ival-verified/COMPARISON.md`](../ival-verified/COMPARISON.md) | 176 | 178 | 178 | n/r | n/r | 0 | same | 121 (own `zarith_shim.ml`) |
| 2 | **`Fval_core`** | [`../fval-verified/TCB_AUDIT.md`](../fval-verified/TCB_AUDIT.md) | 265 | 226 | 135 | 91 | n/r | 0 | same | 607 |
| 3 | **`Offsetmap_core`** | [`../offsetmap-verified/TCB_AUDIT.md`](../offsetmap-verified/TCB_AUDIT.md) | 278 | 278 | 271 | 7 | n/r | 0 | same | 121 (own `zarith_shim.ml`) |
| 4 | **`Cvalue_core`** | [`../cvalue-verified/TCB_AUDIT.md`](../cvalue-verified/TCB_AUDIT.md) | 667 | 667 | 576 | 91 | n/r | 0 | same | 607 |
| 5 | **`Octagons_core`** | [`../octagons-verified/TCB_AUDIT.md`](../octagons-verified/TCB_AUDIT.md) | 307 | 307 | 103 | 204 | n/r | 0 | same | 607 |
| 6 | **`Model_core`** | [`../model-verified/TCB_AUDIT.md`](../model-verified/TCB_AUDIT.md) | 470 | 470 | 463 | 7 | n/r | 0 | same | 121 |
| 7 | **`Engine_core`** | [`../engine-verified/TCB_AUDIT.md`](../engine-verified/TCB_AUDIT.md) | 175 | 175 | 111 | 50 | 14 | 0 | same | 607 |
| 8 | **`Gauges_core`** | [`../gauges-verified/TCB_AUDIT.md`](../gauges-verified/TCB_AUDIT.md) | 384 | 384 | 357 | 10 | 17 | 0 | same | 121 |
| 9 | **`RichEngine_core`** | [`../rich-engine-verified/TCB_AUDIT.md`](../rich-engine-verified/TCB_AUDIT.md) | 104 | 104 | 34 | 58 | 12 | 0 | same | 607 |
| 10 | **`Equality_core`** | [`../equality-verified/TCB_AUDIT.md`](../equality-verified/TCB_AUDIT.md) | 323 | 323 | 291 | 20 | 12 | 0 | same | 121 |
| 11 | **`Multidim_core`** | [`../multidim-verified/TCB_AUDIT.md`](../multidim-verified/TCB_AUDIT.md) | 124 | 124 | 95 | 24 | 5 | 0 | same | 121 |
| 12 | **`MemExec_core`** | [`../memexec-verified/TCB_AUDIT.md`](../memexec-verified/TCB_AUDIT.md) | 76 | 76 | 62 | 10 | 4 | 0 | same | 121 |
| 13 | **`MultidimGlue_core`** | [`../multidim-glue-verified/TCB_AUDIT.md`](../multidim-glue-verified/TCB_AUDIT.md) | 194 | 194 | 190 | 3 | 1 | 0 | same | 121 |
| 14 | **`BitwiseOffsm_core`** | [`../bitwise-offsm-verified/TCB_AUDIT.md`](../bitwise-offsm-verified/TCB_AUDIT.md) | 170 | 170 | 156 | 13 | 1 | 0 | same | 121 |
| 15 | **`SubdividedEval_core`** | [`../subdivided-eval-verified/TCB_AUDIT.md`](../subdivided-eval-verified/TCB_AUDIT.md) | 78 | 78 | 33 | 45 | 0 | n/r | same | 607 |
| 16 | **`Taint_core`** | [`../taint-verified/TCB_AUDIT.md`](../taint-verified/TCB_AUDIT.md) | 296 | 296 | 278 | 18 | n/r | 0 | same | 121 |
| 17 | **`BuiltinsMem_core`** | [`../builtins-mem-verified/TCB_AUDIT.md`](../builtins-mem-verified/TCB_AUDIT.md) | 148 | 148 | 148 | 0 | n/r | 0 | same | 121 |
| 18 | **`SymbolicLocs_core`** | [`../symbolic-locs-verified/TCB_AUDIT.md`](../symbolic-locs-verified/TCB_AUDIT.md) | 227 | 227 | 95 | 117 | 15 | 0 | same | 607 |
| 19 | **`LogicEval_core`** | [`../logic-eval-verified/TCB_AUDIT.md`](../logic-eval-verified/TCB_AUDIT.md) | 151 | 151 | 143 | 4 | 4 | 0 | same | 121 |
| 20 | **`InitScoping_core`** | [`../init-scoping-verified/TCB_AUDIT.md`](../init-scoping-verified/TCB_AUDIT.md) | 109 | 109 | 103 | 5 | 1 | 0 | same | 607 |
| 21 | **`Partitioning_core`** | [`../partitioning-verified/TCB_AUDIT.md`](../partitioning-verified/TCB_AUDIT.md) | 162 | 162 | 137 | 11 | 14 | 0 | same | 607 |
| 22 | **`Traces_core`** | [`../traces-verified/TCB_AUDIT.md`](../traces-verified/TCB_AUDIT.md) | 172 | 172 | 142 | 0 | 30 | 0 | same | 121 |
| 23 | **`Mthread_core`** | [`../mthread-verified/TCB_AUDIT.md`](../mthread-verified/TCB_AUDIT.md) | 164 | 164 | 147 | 11 | 6 | 0 | same | 121 |
| 24 | **`DomainProduct_core`** | [`../domain-product-verified/TCB_AUDIT.md`](../domain-product-verified/TCB_AUDIT.md) | 96 | 96 | 89 | 3 | 4 | 0 | same | 121 |
| 25 | **`BuiltinsFloat_core`** | [`../builtins-float-verified/TCB_AUDIT.md`](../builtins-float-verified/TCB_AUDIT.md) | 84 | 84 | 52 | 32 | n/r | 0 | same | 607 |
| 26 | **`EvalTransfer_core`** | [`../eval-transfer-verified/TCB_AUDIT.md`](../eval-transfer-verified/TCB_AUDIT.md) | 40 | 40 | 30 | 10 | 0 | 0 | same | 607 |
| 27 | **`InoutSign_core`** | [`../inout-sign-verified/TCB_AUDIT.md`](../inout-sign-verified/TCB_AUDIT.md) | 228 | 228 | 197 | 25 | 6 | 0 | same | 121 |
| 28 | **`ApronGlue_core`** | [`../apron-glue-verified/TCB_AUDIT.md`](../apron-glue-verified/TCB_AUDIT.md) | 78 | 78 | 72 | 3 | 3 | 0 | same | 121 |
| 29 | **`LogicEvalExt_core`** | [`../logic-eval-ext-verified/TCB_AUDIT.md`](../logic-eval-ext-verified/TCB_AUDIT.md) | 84 | 84 | 81 | 0 | 3 | 0 | same | 607 |
| 30 | **`Numerors_core`** | [`../numerors-verified/TCB_AUDIT.md`](../numerors-verified/TCB_AUDIT.md) | 89 | 89 | 2 | 87 | n/r | 0 | same | 607 |
| 31 | **`EvaInfra_core`** | [`../eva-infra-verified/TCB_AUDIT.md`](../eva-infra-verified/TCB_AUDIT.md) | 107 | 107 | 100 | 5 | 2 | 0 | same | 121 |
| 32 | **`WpQed_core`** | [`../wp-qed-verified/TCB_AUDIT.md`](../wp-qed-verified/TCB_AUDIT.md) | 353 | 353 | 274 | 77 | 2 | 0 | same | 607 |
| 33 | **`Eacsl_core`** | [`../eacsl-verified/TCB_AUDIT.md`](../eacsl-verified/TCB_AUDIT.md) | 168 | 168 | 137 | 25 | 6 | 0 | same | 607 |
| 34 | **`Cil_core`** | [`../cil-verified/TCB_AUDIT.md`](../cil-verified/TCB_AUDIT.md) | 121 | 121 | 86 | 32 | 3 | 0 | same | 607 |
| 35 | **`Rte_core`** | [`../rte-verified/TCB_AUDIT.md`](../rte-verified/TCB_AUDIT.md) | 80 | 80 | 19 | 57 | 4 | 0 | same | 607 |
| 36 | **`EvaGlue_core`** | [`../eva-glue-verified/TCB_AUDIT.md`](../eva-glue-verified/TCB_AUDIT.md) | 95 | 95 | 82 | 11 | 2 | 0 | differs in 2 files | 121 |
| 37 | **`KernelSpec_core`** | [`../kernel-spec-verified/TCB_AUDIT.md`](../kernel-spec-verified/TCB_AUDIT.md) | 79 | 79 | 53 | 24 | 2 | 0 | same | 121 |
| 38 | **`WpVc_core`** | [`../wp-vc-verified/TCB_AUDIT.md`](../wp-vc-verified/TCB_AUDIT.md) | 81 | 81 | 76 | 4 | 1 | 0 | same | 121 |
| 39 | **`WpRegionWhy3_core`** | [`../wp-region-why3-verified/TCB_AUDIT.md`](../wp-region-why3-verified/TCB_AUDIT.md) | 147 | 147 | 142 | 5 | 0 | 0 | same | 121 |
| 40 | **`AcslTyping_core`** | [`../acsl-typing-verified/TCB_AUDIT.md`](../acsl-typing-verified/TCB_AUDIT.md) | 109 | 109 | 103 | 6 | 0 | 0 | same | 121 |
| 41 | **`CilTransform_core`** | [`../cil-transform-verified/TCB_AUDIT.md`](../cil-transform-verified/TCB_AUDIT.md) | 72 | 72 | 62 | 6 | 4 | 0 | same | 607 |
| 42 | **`WpBackend_core`** | [`../wp-backend-verified/TCB_AUDIT.md`](../wp-backend-verified/TCB_AUDIT.md) | 138 | 281 | 275 | 3 | 3 | 0 | same | 121 |
| 43 | **`FromPdgSlicing_core`** | [`../from-pdg-slicing-verified/TCB_AUDIT.md`](../from-pdg-slicing-verified/TCB_AUDIT.md) | 87 | 87 | 83 | 1 | 3 | 0 | same | 121 |
| 44 | **`EacslExt_core`** | [`../eacsl-ext-verified/TCB_AUDIT.md`](../eacsl-ext-verified/TCB_AUDIT.md) | 130 | 130 | 123 | 5 | 2 | 0 | same | 607 |
| 45 | **`Parser_core`** | [`../parser-verified/TCB_AUDIT.md`](../parser-verified/TCB_AUDIT.md) | 213 | 213 | 206 | 7 | 0 | 0 | same | 121 |
| 46 | **`SpecializedPlugins_core`** | [`../specialized-plugins-verified/TCB_AUDIT.md`](../specialized-plugins-verified/TCB_AUDIT.md) | 212 | 212 | 203 | 4 | 5 | 0 | differs in 6 files | 121 |
| 47 | **`Hptmap_core`** | [`../hptmap-verified/TCB_AUDIT.md`](../hptmap-verified/TCB_AUDIT.md) | 133 | 133 | 133 | n/r | n/r | 0 | same | 121 |
| 48 | **`KernelStdlibAux_core`** | [`../kernel-stdlib-aux-verified/TCB_AUDIT.md`](../kernel-stdlib-aux-verified/TCB_AUDIT.md) | 413 | 413 | 387 | 24 | 2 | 0 | same | 121 |
| 49 | **`WpGap_core`** | [`../wp-gap-verified/TCB_AUDIT.md`](../wp-gap-verified/TCB_AUDIT.md) | 172 | 172 | 159 | 13 | 0 | 0 | differs in 1 file | 121 |
| 50 | **`EvaGap_core`** | [`../eva-gap-verified/TCB_AUDIT.md`](../eva-gap-verified/TCB_AUDIT.md) | 295 | 295 | 291 | 4 | 0 | 0 | same | 121 |
| 51 | **`GaugesTerm_core`** | [`../gauges-term-verified/TCB_AUDIT.md`](../gauges-term-verified/TCB_AUDIT.md) | 110 | 203 | 192 | 1 | 10 | 0 | same | 121 |
| | **Sum** | | `9,234` | `9,433` | `7,957` | `1,273` | `203` | `0` | `3` reports differ | |

How to read the relayed columns:

- *Audited* is the number of statements the stage passed to `Print Assumptions`. It is below the stage's theorem count in `1` of the stages and above it in `3`, so an audit does not cover exactly the statements introduced by `Theorem`.
- *Closed*, *`Stdlib.Reals` axioms only* and *`Stdlib.Reals` + CompCert `Events`* partition the audited statements; they fail to add up to *Audited* in `0` stages.
- A report that differs from the sources was written for an earlier state of the `.v` files, or counts theorems by another rule than the ledger's scanner. Either way its relayed figures do not describe the committed files exactly.

Axioms the audits accept (relayed). `46` reports list them and `5` list none:

- `ClassicalDedekindReals.sig_forall_dec`: `46` reports
- `ClassicalDedekindReals.sig_not_dec`: `46` reports
- `Classical_Prop.classic`: `46` reports
- `FunctionalExtensionality.functional_extensionality_dep`: `46` reports
- `ProofIrrelevance.proof_irrelevance`: `2` reports: `FromPdgSlicing_core`, `SpecializedPlugins_core`

Axioms outside the Rocq audits (computed):

- [`../ival-verified/cameleer/z_spec.mli`](../ival-verified/cameleer/z_spec.mli) declares `21` axioms. They belong to the Cameleer/Why3 track of that stage (Track A) and no Rocq report lists them.

Shim files (computed). A stage links the files of this name found in its `rocq/` directory:

| Shim file | Lines | SHA-256, first hex digits | Stages |
| :--- | ---: | :--- | ---: |
| `zarith_shim.ml` | `121` | `63301c0e6b33` | `49` |
| `float_shim.ml` | `361` | `caee97fa1ed2` | `19` |
| `float_shim_stubs.c` | `125` | `ca37392c4810` | `19` |
| `zarith_shim.ml` | `121` | `21aca3f67e9e` | `1` |
| `zarith_shim.ml` | `121` | `c6ddc1f09aa2` | `1` |
<!-- END GENERATED: stage-audits -->

<!-- BEGIN GENERATED: self-reports (python tools/ledger/render_docs.py) -->
### Counts stated by the stage reports

The operation and statement counts printed in this repository are computed from the sources: the identifiers named in the `Extraction` command of `rocq/Extract.v`, and a keyword census of the `.v` files. Each stage's `rocq_report.json` also states counts of its own, written by its `verify.sh`. `46` of the `51` reports state an operation count, and those sum to `3,761` against `2,815` extraction roots. The `31` stages below state an operation or `Theorem` count other than the computed one, or state no operation count. The ledger does not say which of two differing counts is right: a report may count by another rule, or may describe an earlier state of the sources.

| # | Core | Extraction roots (computed) | Report: `exported_operations_count` | `Theorem` statements (computed) | Report: `theorem_count` |
| :-: | :--- | ---: | ---: | ---: | ---: |
| 1 | **`Ival_core`** | 34 | not stated | 176 | 176 |
| 2 | **`Fval_core`** | 55 | not stated | 265 | 265 |
| 3 | **`Offsetmap_core`** | 55 | 117 | 278 | 278 |
| 4 | **`Cvalue_core`** | 91 | 165 | 667 | 667 |
| 5 | **`Octagons_core`** | 40 | 148 | 307 | 307 |
| 6 | **`Model_core`** | 57 | 166 | 470 | 470 |
| 7 | **`Engine_core`** | 11 | 64 | 175 | 175 |
| 8 | **`Gauges_core`** | 35 | 131 | 384 | 384 |
| 9 | **`RichEngine_core`** | 18 | 12 | 104 | 104 |
| 10 | **`Equality_core`** | 33 | 145 | 323 | 323 |
| 12 | **`MemExec_core`** | 35 | 34 | 76 | 76 |
| 13 | **`MultidimGlue_core`** | 33 | not stated | 194 | not stated |
| 14 | **`BitwiseOffsm_core`** | 55 | 124 | 170 | 170 |
| 15 | **`SubdividedEval_core`** | 35 | 34 | 78 | 78 |
| 16 | **`Taint_core`** | 42 | 145 | 296 | 296 |
| 17 | **`BuiltinsMem_core`** | 49 | 48 | 148 | 148 |
| 18 | **`SymbolicLocs_core`** | 34 | 131 | 227 | 227 |
| 20 | **`InitScoping_core`** | 44 | 43 | 109 | 109 |
| 21 | **`Partitioning_core`** | 6 | 60 | 162 | 162 |
| 24 | **`DomainProduct_core`** | 48 | 47 | 96 | 96 |
| 25 | **`BuiltinsFloat_core`** | 36 | 35 | 84 | 84 |
| 26 | **`EvalTransfer_core`** | 29 | 28 | 40 | 40 |
| 27 | **`InoutSign_core`** | 42 | 127 | 228 | 228 |
| 28 | **`ApronGlue_core`** | 43 | not stated | 78 | not stated |
| 30 | **`Numerors_core`** | 51 | 50 | 89 | 89 |
| 32 | **`WpQed_core`** | 27 | 148 | 353 | 353 |
| 36 | **`EvaGlue_core`** | 54 | 54 | 93 | 95 |
| 46 | **`SpecializedPlugins_core`** | 116 | 116 | 193 | 212 |
| 47 | **`Hptmap_core`** | 32 | not stated | 133 | 133 |
| 49 | **`WpGap_core`** | 48 | 48 | 171 | 172 |
| 51 | **`GaugesTerm_core`** | 14 | 28 | 110 | 110 |
<!-- END GENERATED: self-reports -->

<!-- BEGIN GENERATED: replay (python tools/ledger/render_docs.py) -->
### Replay of the stage scripts

Each stage has a proof script (Rocq build, `Print Assumptions` audit, extraction, OCaml compilation) and a differential script (the extracted code against stock Frama-C and C compilers). The reports committed in the stage directories were written when each stage was built. [`../tools/ledger/replay_stage.py`](../tools/ledger/replay_stage.py) runs the scripts again in offline containers and records the status of each in [`../ledger/replay.json`](../ledger/replay.json), with the day, the image ids and a digest of the script's inputs. The ledger runs nothing: it recomputes the digests and counts an entry only while the inputs it names are unchanged.

| Script | Stages that have one | Passed | Did not pass | Inputs changed since the replay | Not replayed | Day | Images (id) | Stock Frama-C |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- | :--- | :--- |
| Proof script (`rocq/verify.sh`) | `51` | `51` | `0` | `0` | `0` | `2026-12-15`, `2026-12-16` | `frama-c-verification-track-b:local` (`11c492a07cdb`, `2a259cfeb063`); `framac-dropin-src:local` (`4df42b12398b`); `ghcr.io/harvester57/frama-c-verification-track-b:latest` (`11c492a07cdb`); `hptmap-rocq:local` (`f70b3d2f110b`) | - |
| Differential script (`diff/run_diff.sh`) | `51` | `27` | `0` | `24` | `0` | `2026-12-13`, `2026-12-14`, `2026-12-15`, `2026-12-16` | `framac-dropin-src:local` (`4df42b12398b`); `hptmap-rocq:local` (`f70b3d2f110b`) | `35.0~~dev (Bromine)` |

A proof script also checks that a fresh extraction equals the committed one; the replay tool reports a difference as `stale` for the scripts that do not. A differential script that does not pass leaves the stage's committed `diff_report.json` as it was: that report comes from an earlier run, on the Frama-C version it names, and the tree and image of the replay do not reproduce it. The digest covers the stage's own files only, not the sibling theories it builds on or the image.

No entry of the record has a status other than `passed`.
<!-- END GENERATED: replay -->

<!-- BEGIN GENERATED: hook-tables (python tools/ledger/render_docs.py) -->
### Hook tables of the drop-in layers

The audit document of a drop-in layer lists, row by row, which upstream function is routed to which extracted function. Those tables are now data: [`../ledger/hooks.json`](../ledger/hooks.json) holds their cells, and `13` layer documents render them from it. The rows were written by hand when each layer was built. They say what the author of the patch intended, not what runs: whether a named function is called on live data is measured by the coverage run and the wiring audit of Phase 2, and no class is derived from these tables. Their wording and figures stay counted as hand-written in the claims inventory.

| Tables | Rows | Rows naming an extracted function | Functions named | Declared by one extracted interface | Declared by several, attributed to none | Not declared | Stages with an attributed function |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `32` | `293` | `228` | `348` | `321` | `0` | `27` | `31` |

Names that no extracted interface of this repository declares (a table that no longer matches the code, a name of hand-written code, or a module extracted elsewhere):

| Layer document | Table | Row | Name | Status |
| :--- | :--- | ---: | :--- | :--- |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `2` | `Eva_infra_core_rocq.eval_land` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `2` | `Eva_infra_core_rocq.cast_int_to_float32` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `5` | `Eva_infra_core_rocq.range_lower_bound` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `5` | `Eva_infra_core_rocq.range_upper_bound` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `8` | `Eva_infra_core_rocq.eval_lval_aggregate` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `9` | `Eva_infra_core_rocq.get_results_filter` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `10` | `Eva_infra_core_rocq.results_is_bottom` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `10` | `Eva_infra_core_rocq.results_is_empty` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `10` | `Eva_infra_core_rocq.callee_compatible` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `11` | `Eva_infra_core_rocq.is_red` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-1` | `12` | `Eva_infra_core_rocq.apply_builtin_clobbered` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-2` | `1` | `Eva_glue_core_rocq.api_eq_coop_eval_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-2` | `2` | `Eva_glue_core_rocq.api_prec_step_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-2` | `3` | `Eva_glue_core_rocq.api_lhs_shift_msg_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-2` | `4` | `Eva_glue_core_rocq.api_help_opt_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-5` | `1` | `Apron_glue_core_rocq.api_cast_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-5` | `2` | `Apron_glue_core_rocq.api_start_call_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-5` | `3` | `Apron_glue_core_rocq.api_truncate_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-5` | `4` | `Apron_glue_core_rocq.api_reduce_itv_fixed` | not declared |
| [`eva_core_v7_patch`](../dropin-integration/eva_core_v7_patch/TCB_AUDIT.md) | `hooks-5` | `5` | `Apron_glue_core_rocq.api_env_union_fixed` | not declared |
| [`glue_v10_patch`](../dropin-integration/glue_v10_patch/TCB_AUDIT.md) | `hooks-1` | `13` | `pop_one_state` | not declared |
| [`glue_v10_patch`](../dropin-integration/glue_v10_patch/TCB_AUDIT.md) | `hooks-1` | `16` | `Fps_rocq.api_cfg_preds` | module not extracted here |
| [`glue_v10_patch`](../dropin-integration/glue_v10_patch/TCB_AUDIT.md) | `hooks-1` | `17` | `Kernel_stdlib_aux_core_rocq.scanf` | not declared |
| [`glue_v10_patch`](../dropin-integration/glue_v10_patch/TCB_AUDIT.md) | `hooks-1` | `18` | `must_merge` | not declared |
| [`glue_v10_patch`](../dropin-integration/glue_v10_patch/TCB_AUDIT.md) | `hooks-1` | `18` | `true` | not declared |
| [`hptmap_kernel_patch`](../dropin-integration/hptmap_kernel_patch/TCB_AUDIT.md) | `hooks-1` | `6` | `Hptmap_core_rocq.pt_prefix` | not declared |
| [`wp_full_v8_patch`](../dropin-integration/wp_full_v8_patch/TCB_AUDIT.md) | `hooks-1` | `10` | `Wp_qed_core_rocq.cfloat_of_Z_mode` | not declared |
<!-- END GENERATED: hook-tables -->

<!-- BEGIN GENERATED: liveness (python tools/ledger/render_docs.py) -->
### Use of the extracted code inside the verified fork

What the [verified fork](https://github.com/Harvester57/Frama-C-verified-fork) does with each stage operation was measured on one state of it (manifest content digest `5f4b1fd9f06a`, image `sha256:4df42b12398b`, Frama-C `35.0~~dev (Bromine)`), in two ways. That state is commit `f21e4434d4` of the fork with no tracked file changed, which was the head of `origin/verified-main` in the checkout that was measured; both records name it.

**Calls** ([`../ledger/live_coverage.json`](../ledger/live_coverage.json), taken `2026-12-16` by [`../tools/ledger/coverage_run.py`](../tools/ledger/coverage_run.py)). A generated wrapper around every extracted module counted the calls that cross its interface while the fork's assessment and the upstream test suites ran. The `51` extracted interfaces declare `12,272` top-level functions in `14` directories. The fork builds one directory (`verified/fc_certc`) with a script of its own, and neither suite runs its validator: its calls were counted on a workload of its own, the showcase of `cil-clight-bridge` in this repository certified by the fork's copy of fc-certc ([`../tools/ledger/coverage_certc.py`](../tools/ledger/coverage_certc.py)), whose report was the same with and without the wrappers. Its processes are not analyses. The `1,330` values declared in nested modules have no entry. Processes that wrote counts, by distinct command line:

| Suite | Analyses asking for no verified domain | Analyses asking for a verified domain | Analyses driven by an upstream test module | Processes loading other OCaml code (probes) | Other processes |
| :--- | ---: | ---: | ---: | ---: | ---: |
| fc-certc on the `cil-clight-bridge` showcase | 0 | 0 | 0 | 0 | 41 |
| The fork's assessment | 835 | 215 | 0 | 41 | 195 |
| The upstream test suites | 2,865 | 0 | 492 | 0 | 47 |

Only the first three kinds count as an analysis: `frama-c` given a C source. A probe that loads its own OCaml code and calls an extracted function directly is not one. An analysis that an upstream test module drives counts: the collector found `0` files of the upstream test directories that name an extracted module (a record with any is refused), so such a module reaches extracted code only through Frama-C's own functions. `12` functions are called in an analysis only when such a module drives it. Before the wrappers were generated, the same tree was built and assessed as it is; the instrumented build then gave the same tallies in `19` sections of the assessment and on each of the `3,317` cases of the upstream suites. It differed in `manifest_audit`, the audit that rejects an instrumented tree by design. A second run on the same tree agreed, for each of the `12,272` counted functions, on which kinds of process call it and on whether an analysis gave it one argument tuple only; the raw call counts of `53` functions differed.

**Call sites** ([`../ledger/wiring_audit.json`](../ledger/wiring_audit.json), taken `2026-12-16` by [`../tools/ledger/wiring_audit.py`](../tools/ledger/wiring_audit.py)). The typed trees of a build of the fork (`1,031`) were read for what `910` hand-written sources do with extracted functions: `1,205` applications of `988` functions, `0` flagged sites (constant or made-up arguments, a dropped result, a binding over an earlier definition of the same name, a record built partly from constants), and `384` of `916` calling functions with a result that derives from no extracted call. The audit is static: a call it accepts may never run.

The class of a stage operation is computed from both records by [`../tools/ledger/liveness.py`](../tools/ledger/liveness.py). A module that the fork holds in two libraries is measured in each, and the better class is counted.

| Class | Stage operations | Rule |
| :-: | ---: | :--- |
| A1 | `279` | An analysis that asks for no verified domain calls it, from hand-written code outside the opt-in domains. No call site is flagged, and every result of the calling functions derives from an extracted call. |
| A2 | `157` | The same, where every calling function belongs to the opt-in verified domains (`plugins/verified_eva_domains/`), or only analyses that ask for a verified domain call it. |
| B | `350` | An analysis calls it, and a call site is flagged, or a calling function has a result that does not derive from an extracted call, or the operation is only passed on as a function, or the audit finds no call site in hand-written code. |
| C | `1,424` | No analysis calls it across its module's interface, or every call site passes constants or made-up data or drops the result, or the fork holds no module of the stage. The stage has a differential report. |
| D | `0` | The same, in a stage that has no differential report. |
| - | `140` | Not classified: constants, which a call counter cannot see. |

Of the class C operations, `1,329` are not called by any analysis across their module's interface, `0` are called by analyses but only from call sites that pass constants or made-up data or drop the result, and `95` belong to the `3` stages of which the fork holds no module.

Class C says that the stage has a differential report, not that the report tests the operation. Of the `48` stages with class C operations, the differential script of `23` has no passed offline replay on its current inputs ([Replay of the stage scripts](#replay-of-the-stage-scripts)): `Multidim_core`, `MultidimGlue_core`, `Taint_core`, `LogicEval_core`, `Traces_core`, `Mthread_core`, `EvalTransfer_core`, `LogicEvalExt_core`, `Numerors_core`, `EvaInfra_core`, `WpQed_core`, `Eacsl_core`, `Cil_core`, `Rte_core`, `EvaGlue_core`, `KernelSpec_core`, `CilTransform_core`, `WpBackend_core`, `FromPdgSlicing_core`, `EacslExt_core`, `SpecializedPlugins_core`, `KernelStdlibAux_core`, `WpGap_core`.

What the classes do not say:

- They describe what the fork's assessment and the upstream test suites exercise, not every program.
- Only calls that cross the interface of an extracted module are counted. An operation that runs only as a helper of another function of its module reads as not called, and so does one whose work another module's copy of the same definition does at run time.
- A1 and A2 say that no branch of a calling function bypasses the extracted code. A hand-written function applied to an extracted result still derives from it: they do not say that no hand-written logic surrounds the call.
- The audit reads each call site on its own. A value built from constants under a name and then passed to an operation is not recognised as a constant. `57` operations of classes A1, A2 and B received the same arguments in every counted call (a process keeps at most `64` distinct argument hashes per function).
- Models of upstream behaviour (extraction roots whose name contains `upstream` or `buggy`) are not classified; `0` of them are called by an analysis.

`28` operations were counted under another name of the same function: extraction defines `api_f` as `f`, and the fork calls `f`. Analyses also call `85` functions of the extracted modules that no `Extraction` command names; they are listed per stage in `ledger/stages/*.json` (`operations.liveness.called_not_exported`) and have no class.

| # | Core | Stage operations | A1 | A2 | B | C | D | Not classified | Same arguments in every call | Called, not exported |
| :-: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Ival_core` | 34 | 2 | 0 | 2 | 29 | 0 | 1 | 0 | 0 |
| 2 | `Fval_core` | 55 | 20 | 0 | 20 | 12 | 0 | 3 | 0 | 0 |
| 3 | `Offsetmap_core` | 55 | 33 | 0 | 11 | 8 | 0 | 3 | 0 | 0 |
| 4 | `Cvalue_core` | 91 | 61 | 0 | 15 | 10 | 0 | 5 | 2 | 0 |
| 5 | `Octagons_core` | 40 | 0 | 14 | 19 | 2 | 0 | 5 | 2 | 0 |
| 6 | `Model_core` | 57 | 36 | 0 | 15 | 6 | 0 | 0 | 0 | 0 |
| 7 | `Engine_core` | 11 | 9 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| 8 | `Gauges_core` | 35 | 0 | 20 | 1 | 7 | 0 | 7 | 0 | 0 |
| 9 | `RichEngine_core` (not in the fork) | 18 | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 |
| 10 | `Equality_core` | 33 | 0 | 17 | 8 | 4 | 0 | 4 | 1 | 0 |
| 11 | `Multidim_core` (not in the fork) | 63 | 0 | 0 | 0 | 63 | 0 | 0 | 0 | 0 |
| 12 | `MemExec_core` | 32 | 2 | 0 | 1 | 24 | 0 | 5 | 0 | 1 |
| 13 | `MultidimGlue_core` | 33 | 0 | 24 | 1 | 5 | 0 | 3 | 0 | 0 |
| 14 | `BitwiseOffsm_core` | 55 | 2 | 20 | 15 | 10 | 0 | 8 | 0 | 0 |
| 15 | `SubdividedEval_core` | 35 | 0 | 0 | 0 | 33 | 0 | 2 | 0 | 0 |
| 16 | `Taint_core` | 42 | 1 | 16 | 8 | 11 | 0 | 6 | 0 | 0 |
| 17 | `BuiltinsMem_core` | 49 | 6 | 0 | 1 | 41 | 0 | 1 | 1 | 0 |
| 18 | `SymbolicLocs_core` | 34 | 0 | 20 | 7 | 3 | 0 | 4 | 0 | 0 |
| 19 | `LogicEval_core` | 50 | 1 | 0 | 12 | 33 | 0 | 4 | 2 | 0 |
| 20 | `InitScoping_core` | 44 | 3 | 0 | 10 | 25 | 0 | 6 | 8 | 3 |
| 21 | `Partitioning_core` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 22 | `Traces_core` | 95 | 1 | 0 | 4 | 70 | 0 | 20 | 0 | 0 |
| 23 | `Mthread_core` | 98 | 5 | 0 | 4 | 68 | 0 | 21 | 0 | 0 |
| 24 | `DomainProduct_core` | 44 | 2 | 0 | 1 | 40 | 0 | 1 | 0 | 0 |
| 25 | `BuiltinsFloat_core` | 33 | 0 | 0 | 13 | 19 | 0 | 1 | 0 | 0 |
| 26 | `EvalTransfer_core` | 29 | 0 | 0 | 0 | 27 | 0 | 2 | 0 | 3 |
| 27 | `InoutSign_core` | 42 | 6 | 26 | 2 | 4 | 0 | 4 | 2 | 0 |
| 28 | `ApronGlue_core` | 43 | 0 | 0 | 0 | 41 | 0 | 2 | 0 | 0 |
| 29 | `LogicEvalExt_core` | 52 | 2 | 0 | 5 | 45 | 0 | 0 | 0 | 0 |
| 30 | `Numerors_core` | 45 | 3 | 0 | 10 | 30 | 0 | 2 | 3 | 0 |
| 31 | `EvaInfra_core` | 40 | 0 | 0 | 0 | 32 | 0 | 8 | 0 | 23 |
| 32 | `WpQed_core` | 27 | 19 | 0 | 0 | 8 | 0 | 0 | 5 | 0 |
| 33 | `Eacsl_core` | 54 | 0 | 0 | 2 | 52 | 0 | 0 | 0 | 3 |
| 34 | `Cil_core` | 36 | 1 | 0 | 6 | 29 | 0 | 0 | 1 | 8 |
| 35 | `Rte_core` | 35 | 0 | 0 | 7 | 26 | 0 | 2 | 0 | 1 |
| 36 | `EvaGlue_core` | 48 | 0 | 0 | 3 | 41 | 0 | 4 | 1 | 1 |
| 37 | `KernelSpec_core` | 25 | 1 | 0 | 8 | 16 | 0 | 0 | 2 | 2 |
| 38 | `WpVc_core` | 52 | 0 | 0 | 7 | 45 | 0 | 0 | 3 | 3 |
| 39 | `WpRegionWhy3_core` | 37 | 1 | 0 | 8 | 28 | 0 | 0 | 1 | 2 |
| 40 | `AcslTyping_core` | 39 | 1 | 0 | 3 | 35 | 0 | 0 | 0 | 6 |
| 41 | `CilTransform_core` | 32 | 1 | 0 | 3 | 28 | 0 | 0 | 0 | 7 |
| 42 | `WpBackend_core` | 32 | 2 | 0 | 10 | 20 | 0 | 0 | 3 | 1 |
| 43 | `FromPdgSlicing_core` | 47 | 4 | 0 | 15 | 28 | 0 | 0 | 2 | 6 |
| 44 | `EacslExt_core` | 43 | 0 | 0 | 2 | 41 | 0 | 0 | 1 | 1 |
| 45 | `Parser_core` | 56 | 6 | 0 | 25 | 24 | 0 | 1 | 3 | 2 |
| 46 | `SpecializedPlugins_core` | 64 | 1 | 0 | 10 | 53 | 0 | 0 | 2 | 1 |
| 47 | `Hptmap_core` | 32 | 31 | 0 | 1 | 0 | 0 | 0 | 1 | 1 |
| 48 | `KernelStdlibAux_core` | 116 | 5 | 0 | 20 | 89 | 0 | 2 | 3 | 1 |
| 49 | `WpGap_core` | 33 | 0 | 0 | 4 | 28 | 0 | 1 | 0 | 9 |
| 50 | `EvaGap_core` | 135 | 5 | 0 | 31 | 99 | 0 | 0 | 8 | 0 |
| 51 | `GaugesTerm_core` (not in the fork) | 14 | 0 | 0 | 0 | 14 | 0 | 0 | 0 | 0 |
<!-- END GENERATED: liveness -->

<!-- BEGIN GENERATED: extraction-realizations (python tools/ledger/render_docs.py) -->
### Extraction realizations

An `Extract Constant`, `Extract Inlined Constant` or `Extract Inductive` command replaces a Rocq definition by OCaml text. Rocq does not check that text, so a theorem about the Rocq definition says nothing about extracted code that runs a realization computing something else. [`../tools/ledger/extraction.py`](../tools/ledger/extraction.py) reads the `7,805` directives of the `70` extraction files (the stages and `cil-clight-bridge`) and gives each of the `199` distinct realizations one verdict:

| Verdict | Realizations | Meaning |
| :--- | ---: | :--- |
| `checked` | `102` | A standard-library function over `positive`, `N`, `Z` or `nat`. The probe compared the realization with Rocq's own evaluation on a fixed grid of arguments and found no difference. A grid is not a proof. |
| `differs` | `0` | The same comparison found arguments on which the realization and Rocq disagree. |
| `trusted` | `44` | Reviewed by hand: a floating-point or bit-level primitive of a shim. No tool compares it with the Rocq definition. |
| `mapping` | `49` | Reviewed by hand: a constructor or the match function of a datatype mapped by `Extract Inductive`. |
| `placeholder` | `4` | Reviewed by hand: does not compute the Rocq definition. It stands for a definition the extracted code is expected not to use. |

The probe run is recorded in [`../ledger/extraction_probe.json`](../ledger/extraction_probe.json): image `frama-c-verification-track-b:local`, `The Rocq Prover, version 9.2.1`, OCaml `5.5.2`, `279` cases. The ledger does not rerun it. The gate fails when a probed directive has no record for the integer shim of its file, so a changed realization or shim needs a new run ([`../tools/ledger/realization_probe.py`](../tools/ledger/realization_probe.py), offline in the proof image).

Directives that are not counted above. The extraction files require `3` extraction libraries of the Rocq distribution: `ExtrOcamlBasic` (required by `70`), `ExtrOcamlNativeString` (required by `1`), `ExtrOcamlString` (required by `2`). Each brings directives of its own (for `bool`, `list`, `prod`, `option`, characters and strings), which the gate does not parse. They are accepted by name, as part of the Rocq distribution, after one reading of the files shipped in the proof image; the reasons are in [`../ledger/extraction_allowlist.toml`](../ledger/extraction_allowlist.toml). A library that is not on that list fails the gate: several libraries of the distribution map `nat` or `Z` to machine integers, which overflow.

The `4` realizations that are not accepted (`differs` or `placeholder`). *Declared in* counts extraction files. *Use* reads the committed extracted OCaml of those files: *applied* means the text is applied to an argument and realizes nothing else in that file; *text shared* means the text occurs, but an accepted realization of the same file has the same text, so the OCaml alone does not show which Rocq definition an occurrence stands for; *absent* means the text is never applied or passed as a value.

| Rocq definition | Realized by | Verdict | Declared in | Use in the extracted OCaml | Evidence |
| :--- | :--- | :--- | ---: | :--- | :--- |
| `binary_float (constructor 4)` | `(fun _ _ _ -> Float_shim.f_nan)` | `placeholder` | 5 | absent from 5 | hand review |
| `binary_float (constructor 4)` | `(fun _ _ _ -> assert false)` | `placeholder` | 4 | absent from 4 | hand review |
| `binary_float (match)` | `(fun _ _ _ _ _ -> Float_shim.f_nan)` | `placeholder` | 7 | absent from 7 | hand review |
| `binary_float (match)` | `(fun _ _ _ _ _ -> assert false)` | `placeholder` | 4 | absent from 4 | hand review |

Recorded uses. `0` uses of these definitions reach committed extracted OCaml (`0` definitions, `0` stages).

Not settled. `0` cases: no extracted OCaml uses a text that a not-accepted realization shares with an accepted one (`0` pinned in the allowlist).

[`../tools/ledger/check_extraction.py`](../tools/ledger/check_extraction.py) runs in CI on every push. It fails when a directive has no verdict, when a probed directive has no probe record, when a directive names a shim function the shim does not define, when an extraction file requires an extraction library that is not on the reviewed list or uses `Extraction Implicit`, when the extracted OCaml applies a not-accepted realization that is not in the table of recorded uses, when a shared-text case appears that is neither recorded nor pinned, and when a recorded use, one of its quotations or a pinned case is no longer in the tree. It passes today with no recorded use and no pinned case.
<!-- END GENERATED: extraction-realizations -->

---

## 2. Logical Axiom Footprint, Toolchain, Shims, and C99 Assumptions

Items 2 to 4 of this section and Sections 3 and 4 are written by hand. Their figures are not recomputed by the ledger; [`../ledger/claims_inventory.json`](../ledger/claims_inventory.json) lists each of them with its line.

Formal verification narrows what you have to trust; it does not remove the need for trust. The assumptions and TCB for this initiative are explicitly audited and bounded as follows:

1. **Logical Axiom Footprint**
   - The per-stage `Print Assumptions` figures are in the table of Section 1. They are relayed from each stage's `rocq_report.json`; the ledger checks only whether a report still matches the committed sources.
   - A theorem proved inside a `Section` takes the section's `Hypothesis`, `Variable` and `Context` declarations as premises once the section is closed, and `Print Assumptions` does not list them as axioms. Their counts are in the headline table of the [repository overview](../README.md); they have not been reviewed.
2. **Proof Assistant, Extraction, and Runtime Toolchain**
   - We trust the Rocq `9.2.1` kernel and OCaml extractor, Flocq `4.2.2`'s IEEE-754 definitions, upstream `coq-compcert.3.18`'s `compcert.lib` and `compcert.common` C99 semantics definitions, OCaml `5.5.2` (`ocamlopt`), Zarith `1.14` / GMP, GCC `14.2.0` + glibc `libm`, and hardware IEEE-754 compliance (and on Track A, the patched Cameleer translator, Why3 `1.8.2`, and SMT solvers Alt-Ergo/CVC5).
3. **Audited Extraction Shims**
   - Every stage links its extracted code with hand-written OCaml, and some stages with C, that is trusted and not proved. The shim table of Section 1 gives the files, their line counts and their digests, and the *Shim lines* column of the stage table gives the total per stage. Copies that share a digest are byte-identical; a digest held by a single stage is that stage's own variant.
   - `zarith_shim.ml` maps the extracted `Z` and `positive` operations to Zarith. Its `z_pow` and shift functions convert the exponent or the shift count with `Z.to_int`. `Ival_core` defines a cap on shift counts in Rocq (`shift_cap` in [`../ival-verified/rocq/IvalBitwise.v`](../ival-verified/rocq/IvalBitwise.v)).
   - `float_shim_stubs.c` runs native `float` (`binary32`) and `double` (`binary64`) operations through `volatile` variables: it saves the rounding mode with `fegetround()`, sets it with `fesetround()`, and restores the saved mode before returning to OCaml. The `verify.sh` and `run_diff.sh` scripts of `fval-verified` compile it with `-frounding-math`. In `float_shim.ml`, the integer-to-float conversion `f_of_Z` is computed in OCaml over Zarith integers and calls no C stub.
   - Extraction directives are trusted too: each one replaces a Rocq definition by OCaml text that no proof covers. [`../ledger/extraction_realizations.json`](../ledger/extraction_realizations.json) lists every directive of every stage with a verdict, and the table *Extraction realizations* of Section 1 gives the realizations that do not compute their Rocq definition and where the extracted code uses them. The reviewed entries are in [`../ledger/extraction_allowlist.toml`](../ledger/extraction_allowlist.toml).
   - The probes and oracles under each stage's `diff/` directory (adapters from CIL or C text to the stage's AST, glue that registers extracted code as an Eva domain, C printers, concrete interpreters, C99 oracles) are unverified and used for testing only.
   - The drop-in patch layers carry their own audits under [`../dropin-integration/`](../dropin-integration/README.md). What the verified fork does with each stage operation is measured over its own test suites only; see [Use of the extracted code inside the verified fork](#use-of-the-extracted-code-inside-the-verified-fork).
4. **ISO C99 Semantic Assumptions**
   - Concrete machine integers are standard two's-complement 8/16/32/64-bit types; concrete C floating-point execution uses IEEE-754 `binary32`/`binary64` in default round-to-nearest-even (`FE_TONEAREST`); and soundness holds under explicit ISO C99 undefined-behavior guards (nonzero divisor, no `INT_MIN / -1`, valid shift count `0 <= y < width`, non-overflowing signed left shift, and finite in-range float-to-integer casts).

---

## 3. Upstream CompCert 3.18 C99 Semantics Bridges

Soundness against hand-written arithmetic definitions still leaves specification risk: does our formalization match ISO C99? To anchor the specifications with zero manual mirrors, we link the six foundational domains directly against upstream `coq-compcert.3.18`'s `compcert.lib.Integers` (`Byte`, `Short := Integers.Make(Wordsize_16)`, `Int`, `Int64`), `compcert.lib.Floats` + `compcert.lib.IEEE754_extra` (`Float32`, `Float`), `compcert.common.Values` (`Vint`, `Vlong`, `Vsingle`, `Vfloat`, `Vptr`), and `compcert.common.Memdata` + `compcert.common.Memory` (`Mem.alloc`, `Mem.store`, `Mem.load`, `Mem.loadbytes`, `Mem.storebytes`; for `Model_core`, a multi-block `Mem.mem` bridge over `Mem.alloc`, `Mem.free`, `Mem.store`, `Mem.load`, `Mem.loadbytes`, `Mem.storebytes`, `Mem.perm`, `Mem.range_perm` and `Mem.valid_access`, big- and little-endian), proving end-to-end bridge theorems with explicit ISO C99 undefined-behavior preconditions (division by zero, `INT_MIN / -1`, out-of-range shift counts, out-of-range float-to-integer conversions, and valid memory accesses). `Engine_core` goes one level up and links against `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`: its expression theorems are stated over `Clight.eval_expr` / `Clight.eval_lvalue`, and its statement theorems over `ClightBigstep.exec_stmt` (containment for terminating executions without undefined behaviour, plus expression-level and assignment-level progress when no alarm is raised). `Gauges_core` links against the same `Clight` / `ClightBigstep` modules for a narrower fragment: integer temporaries, `+`, `-`, `*`, unary minus and 32-bit and 64-bit integer casts, `Sset`, sequences, conditionals and counted `Sloop` loops, for terminating executions only. `RichEngine_core` extends this bridge to pointer- and float-carrying memory, direct calls (`eval_funcall`), `Sswitch`, composite `Efield`, and `bigstep_program_terminates`; `Equality_core` bridges symbolic expression equivalence, `Mem.store` frame separation, and `Oeq` guards over `Clight` / `ClightBigstep`; `Multidim_core` bridges typed memory trees, path loads/stores, an initialization loop, and tagged-structure updates against `Memory` and `ClightBigstep`; `MemExec_core` bridges `ClightBigstep.eval_funcall` frame separation, cached call replay, and `bigstep_program_terminates`; `MultidimGlue_core` bridges multi-base Clight states, struct copy with bound-variable mutation, pointer-indexed inner-array writes, unsigned-wraparound guards, and call/replay preservation; `BitwiseOffsm_core` bridges LE/BE bitwise operations, shifts, casts, float bit-punning, `Mem.store`/`Mem.load`, and `Sassign`; `SubdividedEval_core` bridges subdivided expression evaluation and `reduce_by_enumeration` over `Clight.eval_expr`/`Cop`; `Taint_core` proves two-execution relational non-interference over `ClightBigstep.exec_stmt` (`Sskip` through `Scall`/`eval_funcall`); `BuiltinsMem_core` bridges multi-block `Mem.alloc`/`Mem.free`/`Mem.loadbytes`/`Mem.storebytes`/`Mem.perm` across LE and BE; `SymbolicLocs_core` bridges lookup soundness, `Sset`, `Sassign` `Mem.store` frames, and control flow over `Clight`/`ClightBigstep`; and `LogicEval_core` bridges `\valid`/`\valid_read`/`\separated`/`\initialized`/`\offset`/`\base_addr`/`\block_length`, `Integers.Int` arithmetic/casts/`~`, and ACSL contract transfer (`bridge_contract_transfer`, instantiated on `*p = 7`) over `Memory`/`ClightBigstep`. Stages 20-27 extend direct upstream CompCert `3.18` bridging across `InitScoping_core` (`Genv.init_mem`, LE/BE `Mem.storebytes`, `Clight.alloc_variables`, `Mem.free_list`, `ClightBigstep.eval_funcall`), `Partitioning_core` (partitioned `ClightBigstep.exec_stmt`, bounded loop unrolling, WTO head soundness, and a `Mem.alloc` non-vacuity witness), `Traces_core` (instrumented `ClightBigstep` trace semantics proved equivalent to `exec_stmt`/`eval_funcall`), `Mthread_core` (sequentially-consistent `ClightBigstep` interleavings with shared `Mem.mem`, mutexes, and thread spawn), `DomainProduct_core` (`Clight.eval_expr` extraction and `ClightBigstep.eval_funcall` mode-switched copies), `BuiltinsFloat_core` (`Float`/`Float32` `abs`/`sqrt`, `Vfloat`/`Vsingle`, `Int64.signed`), `EvalTransfer_core` (`Clight.eval_expr`, `Cop.sem_cmp`, `select_switch_case`, `store_bitfield`, `assign_loc`/`deref_loc`), and `InoutSign_core` (`Cop` signed 32-bit sign transfers, `Mem` store/load/free, and `ClightBigstep` inout frame/read theorems). Stages 28-31 add direct upstream CompCert `3.18` bridging across `ApronGlue_core` (`Integers` 32/64-bit wraparound/casts, `Cop.sem_div`/`sem_mod`, `ClightBigstep.exec_stmt`, and `bind_parameter_temps`), `LogicEvalExt_core` (`Floats`, `Memory` validity/free, and `ClightBigstep` loop invariant/assigns/call contracts), `Numerors_core` (`Float`/`Float32` arithmetic/`sqrt`/`to_single`/`of_long` and `Int64.signed` with Flocq `4.2.2`), and `EvaInfra_core` (`Clight.eval_expr` AST normalization/folding and `ClightBigstep.exec_stmt` CFG reachability). Stage 32 (`WpQed_core`) bridges Qed/WP arithmetic, bitwise, IEEE-754 float, and `Typed`/`Typed+ref`/`Typed+cast` memory-model rewrite rules directly against upstream CompCert `3.18` `Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight.eval_expr`, and `ClightBigstep.exec_stmt`. Stage 33 (`Eacsl_core`) bridges E-ACSL integer/GMP typing, memory observation, RAC translation, and float literals directly against upstream CompCert `3.18` `Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Cop`, `Clight`, and `ClightBigstep` (worked `exec_stmt` examples). Stage 39 (`WpRegionWhy3_core`) bridges WP's Why3 standard theories (`cint`/`cdiv`/`cbits`, `membytes` LE/BE codecs, `memory`/`memaddr`) plus `WrwPointsTo`, `WrwRegion`, and `WrwAlias` (`mem_refines`) directly against upstream CompCert `3.18` `Integers`, `Memdata`, and `Memory` (`Mem.load_store_other`, `Mem.range_perm`). Stage 40 (`AcslTyping_core`) bridges integer wrapping, `_Bool` casts, signed division/modulo, and exact rational float literals (a decimal literal cast to `double`) directly against upstream CompCert `3.18` `Integers`, `Floats`, `Cop`, and Flocq `Binary`. Stage 41 (`CilTransform_core`) bridges universal integer casts, conditional `tresult` casts, `_Bool` stores, short-circuit `&&` lowering, and terminating `while` unrolling directly against upstream CompCert `3.18` `Cop.sem_cast` and `ClightBigstep.exec_stmt`. Stage 42 (`WpBackend_core`) bridges `TacShift` (`TLsr`/`TLsl`), `TacModMask` (`0 <= k < 32`), `TacBittest`, `Cop.sem_and`, bounded `Mem.store`/`Mem.load` arrays (`Mem.alloc`-inhabited `array_at`), Clight small-step silent `goto`-cycle divergence (`forever_silent`), and `ClightBigstep.execinf_stmt` directly against upstream CompCert `3.18`. Stage 43 (`FromPdgSlicing_core`) bridges two-execution `From` relational non-interference, statement/variable slicing semantic preservation, forward `Impact` soundness, and disjoint `Mem.store`/`Mem.load` framing directly against upstream CompCert `3.18` `Memory` and `ClightBigstep.exec_stmt`. Stage 44 (`EacslExt_core`) extends this CompCert `3.18` bridge to contract bitsets, unsigned-wrap logic function memoization, `Cop.sem_cmp` `interlang` coercions, Patricia-trie/`bittree` memory allocation/free/load/store/`object_pointer`, and `ClightBigstep` `continue`-in-`switch` and pattern-first inductive evaluation examples.

---

## 4. Domain-Specific Scope Boundaries and Platform Notes

3. **Domain-Specific Scope Boundaries**
   - **`Ival_core`:** Models congruence intervals (`Int_interval`) without Frama-C's `Int_set` small-set representation. On bounded constant-bit-mask and small-set bitwise cases, Frama-C's bit-by-bit `BitwiseOperator` + `Int_set` enumeration can still be tighter than `Ival_core` (whereas `Ival_core` Track B is tighter on half-unbounded operands and `shift_right`).
   - **`Fval_core`:** Covers IEEE-754 `binary32` (`Single`) and `binary64` (`Double`) only. It does **not** cover x87 80-bit `long double`, `binary128` (`__float128`), dynamic rounding modes inside analyzed C code (`fesetround` calls in target C programs), transcendental `libm` functions (`sin`, `cos`, `exp`, `log`, `pow`), fused multiply-add (`fma`), or `NaN` sign/payload preservation (matching Frama-C `Fval`'s canonical single-NaN flag; the CompCert bridge is universally quantified over NaN payload propagation).
   - **`Offsetmap_core`:** Models `V_Or_Uninitialized` over scalar congruence intervals (`VBot | VZero | VInt | VTop`) with explicit `{ v_init; v_esc }` flags (without pointer/garbled-mix bases or small-set `Int_set` enumeration); `c99_load_int64_sound` carries the explicit `no_fragments` precondition ruling out CompCert `Many64` opaque spill fragments on 64-bit targets.
   - **`Cvalue_core`:** Small sets are bounded by the extraction API's `small_cardinal` default (`sc_default = 8`) before promotion to a congruence interval, so Frama-C's own `Ival.Set` and bit-by-bit `BitwiseOperator` remain tighter on some small-set arithmetic and bitwise cases (the Frama-C-tighter cases of the differential report, mostly `api_iv_widen` thresholds, `api_iv_join`, and `api_iv_bitwise_*`). The integer singleton zero and the IEEE-754 signed zeros are kept as canonically distinct representations, which accounts for most of the incomparable cases of that report. The `Offsetmap_core` composition is proved through the `cval_or_uninit` embedding, not through a verified `Cvalue.Model`.
   - **`Octagons_core`:** Float diamonds are tracked over `binary64` intervals (`binary32` enters only through the `Float32.to_double` bridge lifting), and the real-sound `fval_add_real` / `fval_sub_real` fall back to top whenever an endpoint is infinite or `NaN` may be present, where Frama-C tracks infinite bounds and `NaN` flags separately (most of the Frama-C-tighter cases of the differential report). Integer joins use the congruence-interval hull rather than Frama-C's small `Ival.Set`. Memory-zone dependencies are modeled abstractly for invalidation (`oct_kill_zone`, `oct_kill_zones`); pointer subtraction scaling and self-indirect assignments are validated through the differential C-program reproductions, not a verified C front-end.
   - **`Model_core`:** Memory contents are the scalar `V_Or_Uninitialized` offsetmaps of `Offsetmap_core`, so `Cvalue.Model` is verified over pointer-free contents (no addresses or garbled mixes stored in memory, no full `Cvalue.V`). `Bits.convert_absolute_addresses` / `remove_absolute_addresses`, alignment, and `Base.final_empty_struct` are not modelled. Unbound variable bases are joined with their real default (uninitialized) rather than Bottom, stored values are congruence intervals without small sets, and narrowing never cuts allocated bases to Bottom; `api_m_join`, `api_m_widen` and `api_m_narrow` account for most of the Frama-C-tighter cases of the differential report; soundness is checked by the probe on sampled point sets over a fixed window of bases and offsets.
   - **`Engine_core`:** Statement theorems are containment results for terminating `ClightBigstep` executions without undefined behaviour; "no alarm implies defined" is proved as expression-level and assignment-level progress, with alignment and block liveness as premises. Calls, builtins, `switch`, `goto` and an exhausted fixpoint fuel go to top; assignments are precise only for integer values on a non-top memory; floating-point loads, pointer-typed loads with pointer fragments, pointer-minus-pointer subtraction, pointer comparisons and the float-to-integer alarm are not precise; the composite environment of the mini-AST API is empty. Frama-C's default configuration is tighter on part of the observed variables of the oracle programs and of the generated snippets; the counts are in the stage's differential report. Kernel evaluation (`vm_compute`) of configurations that run interval narrowing is stuck inside Rocq on an opaque accessibility proof of `IvalVerified`; extraction is unaffected.
   - **`Gauges_core`:** Maps are association lists and upstream's `assert false` and exception paths are made total with options. Soundness of the pointer cases rests on three stated assumptions of the model (offsets into a variable never overflow; absolute-address arithmetic wraps at pointer width without alarm; a pointer cast to a narrower integer is an unknown integer). The CompCert bridge covers integer temporaries only: pointer arithmetic, memory-resident variables, calls, `switch`, `goto` and floats are not bridged, there is no nested-loop instance, and nothing is claimed for `Out_return` or for non-terminating executions. In the live comparison the extracted domain is less precise than upstream's gauges domain on some of the compared show points of the generated snippets and of the oracle programs; the counts are in the stage's differential report.
   - **`RichEngine_core`:** Statement and program theorems (`rich_main_sound`, `rich_analyze_sound`) are containment results for terminating `ClightBigstep` executions without undefined behaviour. Memory cells are chunk-granular without alignment tracking; the octagon product pairs with function-local temporaries rather than memory cells and does not cross calls; the API AST has no global variables, and indirect/unknown calls, `Sbuiltin`, `Slabel` and `Sgoto` go to the top fallback. See [`../rich-engine-verified/README.md`](../rich-engine-verified/README.md) and [`./PLAN_RICH_ENGINE_VERIFIED.md`](./PLAN_RICH_ENGINE_VERIFIED.md) for current precision gaps and planned follow-ups.
   - **`Equality_core`:** Standalone symbolic equality model not wired into Eva; the CompCert bridge covers terminating big-step Clight executions on scalar values (`Sskip`, `Sbreak`, `Scontinue`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse`, `Sloop`) and does not cover `Scall`, `Sswitch`, `Sgoto`, or `Out_return`. See [`../equality-verified/README.md`](../equality-verified/README.md) and [`../equality-verified/TCB_AUDIT.md`](../equality-verified/TCB_AUDIT.md).
   - **`Multidim_core` & `MultidimGlue_core`:** `Multidim_core` models `abstract_offset.ml`, `segmentation.ml`, `abstract_structure.ml`, and `typed_memory.ml`; `MultidimGlue_core` closes the glue gap by formalizing `BoundExp`, `CellLocation`, `CellMemory`, and `MultidimDomain` on top of `MultidimVerified`, exporting `guard_no_wrap`, `guard_incr_no_wrap`, `add_index_checked`, and full referer-set preservation. Bounds remain linear `var + const` expressions, fuel sufficiency is not proved (fallback is sound), and the CompCert bridges cover terminating big-step executions on modeled scalar/array/struct/union fragments. See [`../multidim-verified/README.md`](../multidim-verified/README.md) and [`../multidim-glue-verified/README.md`](../multidim-glue-verified/README.md).
   - **`MemExec_core`:** Standalone interprocedural cache and recursion-unrolling model not wired into Eva; the CompCert bridge covers terminating big-step `Clight` executions over modeled `Sassign` frames and scalar globals rather than unstructured control flow (`Sgoto`), variadic calls, or unmodeled inline assembly/external builtins. See [`../memexec-verified/README.md`](../memexec-verified/README.md) and [`../memexec-verified/TCB_AUDIT.md`](../memexec-verified/TCB_AUDIT.md).
   - **`BitwiseOffsm_core`, `SubdividedEval_core`, `Taint_core`, `BuiltinsMem_core`, `SymbolicLocs_core`, and `LogicEval_core`:** Standalone verified prototypes not wired into Eva; their CompCert bridges cover terminating big-step `Clight` / `Memory` executions on their respective modeled fragments (`Sassign`/LE-BE bitwise ops, expression evaluation & `reduce_by_enumeration`, two-execution non-interference through `Scall`, multi-block `Memory` builtins, scalar `Sset`/`Sassign`/control-flow symbolic locations, and aligned 32-bit integer memory cells with ACSL memory predicates and contract transfer under `match_validity`) without unstructured `Sgoto` or widening convergence proofs. See each domain's `README.md` and `TCB_AUDIT.md`.
   - **Stages 20-27 (`InitScoping_core` through `InoutSign_core`):** Standalone verified prototypes whose stage-specific scope caveats (e.g., `InitScoping_core`'s witness-level `finalize_recursive_call` and LE `Genv.init_mem` bridge; `Partitioning_core`'s `_wf`-only `//@ split` directives and inherited `pout_top` for `Scall`/`Sswitch`/`Sgoto`; `Traces_core`'s identity `traces_filter` on `Mem_exec` replay and primary-vs-`_safe` companion split; `Mthread_core`'s SC-only interleaving over `Mint32` at offset zero without thread `join`; `DomainProduct_core`'s simplified leaf domains and scalar `Sassign` `eval_funcall` bridge; `BuiltinsFloat_core`'s empirical glibc Annex F premises and proof-only `IEEE754Helpers`; `EvalTransfer_core`'s integer-only valuation model without `ClightBigstep.exec_stmt`; and `InoutSign_core`'s whole-variable `Simple_memory` and 32-bit signed `Cop` bridge) are documented in each stage's `TCB_AUDIT.md`.
4. **Platform and Concurrency Scope of the C99 Floating-Point Shim**
   - [`../fval-verified/rocq/float_shim_stubs.c`](../fval-verified/rocq/float_shim_stubs.c) relies on GCC `-frounding-math` and C99 `<fenv.h>` (`fesetround`) tested on Linux x86-64. Behavior on non-x86-64 architectures, other C compilers, or concurrent OCaml 5 multicore domains sharing/switching FPU control state has not yet been audited.
5. **Soundness vs. Optimality and Termination**
   - The stage READMEs describe well-formedness and soundness theorems, stated against each stage's own specification. The ledger does not check which exported operations have such a theorem, nor whether the theorems would reject a wrong implementation (Phase 5 of [`./ALIGNMENT_PLAN.md`](./ALIGNMENT_PLAN.md)). Best-possible precision (optimality) is not proved for every arithmetic and bitwise transfer function, and widening convergence is not proved inside a full fixpoint solver.
6. **External Reference Image for Live Differential Tests**
   - All offline Rocq and Cameleer verification images build directly from the Dockerfiles in this repository, whereas the live Frama-C differential + C99 oracle suite requires an external Frama-C `34.0~beta` container image (`FRAMAC_IMAGE`, defaulting to `framac-analysis:latest`) that is not built from a Dockerfile checked into this repo.
7. **Compiler Versions in C99 Oracles**
   - The C99 ground-truth oracles currently use Debian 13 (Trixie)'s default stable compilers (`GCC 14.2.0` and `Clang 19.1.7`) inherited from the reference container rather than the latest upstream GCC/Clang releases.
