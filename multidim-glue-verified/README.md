# MultidimGlue_core (`multidim-glue-verified/`)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A map from base identifiers to a pair of a memory tree and a set of referring bases, with abstract locations as lists of a base and an optional offset, and index expressions over integer variables. Transfer operations for assignment, assumption, calls and scopes act on that map.
>
> **Central types:** `cm_state` (record, `2` fields, [`CellMemory.v`](./rocq/CellMemory.v)); `cloc` (definition, [`CellLocation.v`](./rocq/CellLocation.v)); `bexp` (inductive type, `10` constructors, [`BoundExp.v`](./rocq/BoundExp.v)); `dom_assigned_val` (inductive type, `3` constructors, [`MultidimDomain.v`](./rocq/MultidimDomain.v)).
>
> **Limits of the model:**
>
> - Index expressions have constants, variables, negation, addition, subtraction, address forms and casts; any other expression is kept only as its list of variables. (`bexp` in [`BoundExp.v`](./rocq/BoundExp.v))
> - The assume transfer receives a location and a value-reduction function; conditions are not syntax in the model. (`dom_assume` in [`MultidimDomain.v`](./rocq/MultidimDomain.v))
> - The assignment transfer receives the destination location, an optional source index expression and the assigned value already computed. (`dom_assign` in [`MultidimDomain.v`](./rocq/MultidimDomain.v))
> - Hash-consing and fast equality are a record of functions supplied by the caller. (`cm_hc` in [`CellMemory.v`](./rocq/CellMemory.v))
>
> **Operations:** `33` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `29` class A2, `1` class C; `3` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). `4` of the operations that analyses call received the same arguments in every counted call.
>
> **Last offline replay:** The proof script passed on `2026-12-19`. The differential script passed on `2026-12-17` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Formal verification in Rocq 9.2.0 (Track B) of the Eva `multidim` glue layer in Frama-C `34.0~beta` / `35.0~~dev`, composing read-only on top of the seven sibling verified theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`, and `MultidimVerified`).

Whereas [multidim-verified](../multidim-verified/README.md) verifies the single-base segmentation algebra (`Multidim_core`), `multidim-glue-verified/` formally verifies the multi-base Eva glue layer that surrounds it (`cell_oracle.ml`, `cell_location.ml`, `cell_memory.ml`, `multidim.ml`, and `Bound.of_exp`/`Bound.linearity` in `segmentation.ml`) and extracts it to OCaml so that wraparound guards, checked inner-array indexing, referer-set updates, and call/scope/memexec lifecycle transfers execute from verified extracted code rather than unverified plugin glue. [`Extract.v`](./rocq/Extract.v) extracts the 33 values that the Frama-C adapter names (`dropin-integration/eva_plugins/verified_multidim/verified_multidim.ml`: 32 operations and `IvalSpec.top`) to `multidim_glue_rocq`, the module Frama-C links; [`ExtractDiff.v`](./rocq/ExtractDiff.v) extracts, under the same directives, the 116 roots of `multidim_glue_diff_rocq`, the module the differential harness links: `IvalSpec.top`, the 10 `MultidimApi` operations and the complete `MultidimGlueApi` (105 operations), so every root of `Extract.v` is one of them. Every definition of `multidim_glue_rocq` appears verbatim in `multidim_glue_diff_rocq` (gate 4 of `verify.sh`).

See [PLAN_MULTIDIM_GLUE_VERIFIED.md](../docs/PLAN_MULTIDIM_GLUE_VERIFIED.md) for the design plan and [TCB_AUDIT.md](./TCB_AUDIT.md) for the trusted computing base and axiom audit.

## Verification Summary

| Metric | Value | Source |
| :--- | :--- | :--- |
| Proof stack | Track B (`rocq-core.9.2.0`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) | [Dockerfile.rocq](./docker/Dockerfile.rocq) |
| Verification gates | `6 / 6` passed (`60.948 s` offline build) | [rocq_report.json](./rocq/rocq_report.json) |
| Audited theorems (`Print Assumptions`) | `194` (`190` closed under global context, `3` Stdlib-4 bridge, `1` Stdlib-4 + CompCert `Events` bridge, `0` unexpected axioms) | [Extract.v](./rocq/Extract.v) |
| Helper lemmas | `108` (`302` proved statements total, `0` `Admitted`) | [rocq_report.json](./rocq/rocq_report.json) |
| Total Rocq source | `7,171` lines across 10 `.v` files | [rocq/](./rocq) |
| Extracted OCaml | `multidim_glue_rocq` (what Frama-C links, the 33 roots of `Extract.v`): `4,796` lines (`.ml`) / `1,310` lines (`.mli`); `multidim_glue_diff_rocq` (what the differential harness links, the 116 roots of `ExtractDiff.v`): `5,658` lines (`.ml`) / `1,663` lines (`.mli`); the same `121` directives, every block of the first module verbatim in the second; `0` `Obj.magic`/`assert false`/`==`/`ref`/`:=`/`Float.` | [multidim_glue_rocq.ml](./rocq/extracted/multidim_glue_rocq.ml), [multidim_glue_diff_rocq.ml](./rocq/extracted/multidim_glue_diff_rocq.ml) |
| Negative witnesses | `9` (`8` `class=bug` live defects + `1` `class=design` latent invariant defect) | [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) |
| C99 differential oracle | `158` programs, `22,814` concrete records, 4-way `gcc`/`clang` (`-O2`/`-O0`) + ASan/UBSan clean | [diff_report.json](./diff/diff_report.json) |
| Live Eva `multidim-glue` domain (Part E) | `44,320` checks across 4 configurations, `0` soundness failures | [diff_probe.ml](./diff/diff_probe.ml) |
| Direct extracted API checks (Part D) | `9 / 9` glue/guard model checks + `600` seeded multi-base state sequences, `0` `ref_inv` failures | [diff_report.json](./diff/diff_report.json) |
| Live reproducer catalogue | `10 / 10` reproduced on upstream Frama-C `34.0~beta`, `10 / 10` sound under `multidim-glue` | [live/](./diff/live) |

## Repository Layout

- [rocq/BoundExp.v](./rocq/BoundExp.v): Linear C index expression AST (including `AddrOf` and signed/unsigned widths), total oracle (`be_eval_oracle`), variable-dependency extraction (`be_vars`), and exported unsigned-wraparound guards (`guard_no_wrap`, `guard_incr_no_wrap`, `bound_of_exp_checked`).
- [rocq/CellLocation.v](./rocq/CellLocation.v): Lvalue and pointer-offset translation layered on `MultidimVerified.AbstractOffset`, with checked inner-array indexing (`add_index_checked`, `cl_add_offset`).
- [rocq/CellMemory.v](./rocq/CellMemory.v): Multi-base Patricia-tree memory map (`ptree (mem * pset)`) and Patricia tracked/referer sets (`pset`) backed by `HptmapVerified`, with parametric hash-consing / `fast_eq` hooks (`cm_hc` / `*_hc`) and the bound-variable referer-set invariant (`ref_inv`), proving well-formedness (`wf_cm_state`), invariant preservation, and concretization soundness across `cm_set_hc`, `cm_replace_hc` (structure copy), `cm_erase_hc`, `cm_reinforce_hc`, `cm_set_tracking_hc` (`eva_domain_scope`), `cm_filter_ps_hc`, `cm_overwrite_ps_hc` (`memexec` replay), `cm_join_hc`, `cm_widen_hc`, `cm_narrow_hc`, `cm_is_included_hc`, and `cm_segmentation_hint_hc`.
- [rocq/MultidimDomain.v](./rocq/MultidimDomain.v): Domain-level transfer entrypoints (`md_assign`, `md_assume`, `md_start_call`, `md_finalize_call`, `md_enter_scope`, `md_leave_scope`, `md_array_partition`, `md_eva_domain_scope`, `md_memexec_replay`) and their parametric `*_hc` counterparts.
- [rocq/MultidimGlueCexp.v](./rocq/MultidimGlueCexp.v): Verified adapter-side bound-expression fallback, raw-offset lowering, pure bit-offset scaling, cell-location builders, and extract/assume/assign/call/logic-assign/init dispatch (`18` closed theorems) powering the shrunk `verified_multidim.ml` adapter (`998 -> 451` LoC).
- [rocq/MultidimGlueApi.v](./rocq/MultidimGlueApi.v): Unified OCaml extraction facade re-exporting all glue operations, `*_hc` hash-consed operations, `api_glue_cexp_*` helpers, `pset` builders, and core constructors/operations; the transfer functions whose identity cases the core decides (`api_glue_cexp_assume_step_hc_fold` over Eva's valuation, `api_glue_cexp_assign_hc_after_steps` with its zero-size case, `api_glue_dom_acsl_extension_hc` on `md_acsl_ext`), with their case equations and well-formedness, `ref_inv` and (except for `array_partition`) soundness theorems.
- [rocq/MultidimGlueCompCertBridge.v](./rocq/MultidimGlueCompCertBridge.v): Direct upstream CompCert `3.18` (`compcert.common.*`, `compcert.cfrontend.*`) semantics bridge covering multi-base Clight states, struct copy followed by bound-variable mutation, pointer-indexed inner-array writes, unsigned wraparound guards, and call/replay preservation.
- [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v): Machine-checked negative witnesses stated directly on the real `MultidimGlue_core` types and exported operations, proving each upstream defect and its verified fix.
- [rocq/Extract.v](./rocq/Extract.v): 194 `Print Assumptions` audits and OCaml extraction of the 33 values Frama-C names to [rocq/extracted/multidim_glue_rocq.ml](./rocq/extracted/multidim_glue_rocq.ml) and [rocq/extracted/multidim_glue_rocq.mli](./rocq/extracted/multidim_glue_rocq.mli), the module Frama-C links.
- [rocq/ExtractDiff.v](./rocq/ExtractDiff.v): The same directives, and extraction of the 116 roots the differential harness links (`IvalSpec.top`, the 10 `MultidimApi` operations and the 105 `MultidimGlueApi` operations, so every root of `Extract.v`) to [rocq/extracted/multidim_glue_diff_rocq.ml](./rocq/extracted/multidim_glue_diff_rocq.ml) and [rocq/extracted/multidim_glue_diff_rocq.mli](./rocq/extracted/multidim_glue_diff_rocq.mli); no theorem and no `Print Assumptions`.
- [rocq/zarith_shim.ml](./rocq/zarith_shim.ml): Byte-identical copy of [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- [rocq/verify.sh](./rocq/verify.sh): 6-gate offline verification script producing [rocq/rocq_report.json](./rocq/rocq_report.json).
- [diff/c99_multidim_glue_oracle.c](./diff/c99_multidim_glue_oracle.c): 158-program C99 concrete oracle (153 multidim patterns + 5 targeted glue programs `154`-`158`).
- [diff/diff_probe.ml](./diff/diff_probe.ml) and [diff/run_diff.sh](./diff/run_diff.sh): Thin CIL-to-AST Eva plugin registering extracted `MultidimGlue_core` (the harness module `multidim_glue_diff_rocq`) as `-eva-domains multidim-glue`, plus Part A/B/D/E and 10-reproducer live differential suite producing [diff/diff_report.json](./diff/diff_report.json).
- [tests/test_multidim_glue_verified.py](./tests/test_multidim_glue_verified.py): Automated hygiene, parity, and report validation suite.

## Upstream Defects Verified and Fixed

All 8 live glue/guard defects (`#25`-`#31` and `oracle_addrof_crash`) are upgraded from reduced models to full theorems directly on `MultidimGlue_core` types and exported operations, alongside 1 newly identified latent lattice-invariant defect (`narrow_drops_referers`, `class=design`, not live-triggerable because `transfer_specification.ml`'s `logic_assign` passes `~weak:true`):

| Witness stem | Class | Upstream location | Verified fix in `MultidimGlue_core` | Live reproducer |
| :--- | :--- | :--- | :--- | :--- |
| `bound_unsigned_wrap` | `bug` | `segmentation.ml:166-184` | `guard_no_wrap` / `bound_of_exp_checked` | [unsigned_wrap_bound.c](./diff/live/unsigned_wrap_bound.c) |
| `incr_unsigned_wrap` | `bug` | `cell_memory.ml:234-249` | `guard_incr_no_wrap` | [unsigned_wrap_incr.c](./diff/live/unsigned_wrap_incr.c) |
| `add_index_out_of_range` | `bug` | `abstract_offset.ml:96-115` | `add_index_checked` | [pointer_index_range.c](./diff/live/pointer_index_range.c) |
| `copy_loses_referers` | `bug` | `cell_memory.ml:310-343,626-637` | `cm_write_base` / `cm_replace` | [copy_loses_referers.c](./diff/live/copy_loses_referers.c) |
| `scope_drops_referers` | `bug` | `cell_memory.ml:212-217,741-747` | `cm_set_tracking` | [scope_drops_referers.c](./diff/live/scope_drops_referers.c) |
| `memexec_stale_bounds` | `bug` | `cell_memory.ml:446-452,774-780` | `cm_overwrite_sound_op` | [memexec_stale_bounds.c](./diff/live/memexec_stale_bounds.c) |
| `linearity_addrof` | `bug` | `segmentation.ml:137-160` | `be_vars` (recurses into `AddrOf`) | [linearity_addrof.c](./diff/live/linearity_addrof.c) |
| `oracle_addrof_crash` | `bug` | `cell_oracle.ml:42-45` | `be_eval_oracle` (total over `AddrOf`) | [oracle_addrof_crash.c](./diff/live/oracle_addrof_crash.c) |
| `narrow_drops_referers` | `design` | `cell_memory.ml:73,395-401` | `cm_narrow` (via `cm_combine`) | N/A (latent) |

In addition, the two `Multidim_core` reproducers ([union_padding.c](./diff/live/union_padding.c) and [partition_empty_crash.c](./diff/live/partition_empty_crash.c)) are also verified sound under `multidim-glue` (`10 / 10` total).

## Reproducing Offline

All Docker commands use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (no host `-v` bind mounts).

### 1. Build the Track B Rocq image (reuses sibling layer cache)

```powershell
docker build -f multidim-glue-verified/docker/Dockerfile.rocq -t multidim-glue-rocq:local .
```

### 2. Run the 6-gate Rocq verification and extraction

Copy the seven read-only sibling `rocq/` directories (`hptmap-verified` plus the six core/multidim siblings) and `multidim-glue-verified/` into a container created from `multidim-glue-rocq:local` with `--network=none`, run `/tmp/work/multidim-glue-verified/rocq/verify.sh`, and copy out `rocq_report.json` and `extracted/multidim_glue_rocq.{ml,mli}` and `extracted/multidim_glue_diff_rocq.{ml,mli}`.

### 3. Run the live Frama-C differential suite

Copy `multidim-glue-verified/` into a container created from `framac-analysis:latest` with `--network=none --entrypoint sh`, run `/tmp/work/diff/run_diff.sh`, and copy out `diff/diff_report.json`.

### 4. Run Python hygiene and report tests

```powershell
pytest multidim-glue-verified/tests/test_multidim_glue_verified.py
ruff check multidim-glue-verified/tests/test_multidim_glue_verified.py
ruff format --check multidim-glue-verified/tests/test_multidim_glue_verified.py
mypy multidim-glue-verified/tests/test_multidim_glue_verified.py
```
