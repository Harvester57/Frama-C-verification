# ApronGlue_core (`apron-glue-verified/`)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A translation from an integer C expression type to Apron tree expressions and constraints (constants, intervals, variables, negation and binary arithmetic over mathematical integers), and domain operations written against a record of numerical-manager operations. One executable manager is defined: a box that is bottom or a list binding variables to integer intervals; location and context products are defined over record interfaces.
>
> **Central types:** `c_exp` (inductive type, `8` constructors, [`ApronTypes.v`](./rocq/ApronTypes.v)); `apron_texpr` (inductive type, `5` constructors, [`ApronTypes.v`](./rocq/ApronTypes.v)); `ApronManager` (record, `14` fields, [`ApronDomain.v`](./rocq/ApronDomain.v)); `box_state` (inductive type, `2` constructors, [`ApronBoxManager.v`](./rocq/ApronBoxManager.v)).
>
> **Limits of the model:**
>
> - The numerical manager is a record of operations taken as a parameter; the only instance defined is an interval box, and no octagon or polyhedra manager is defined. (`ApronManager` in [`ApronDomain.v`](./rocq/ApronDomain.v))
> - Apron expressions and variable valuations range over mathematical integers; a floating-point C expression is a single constructor without payload. (`c_exp` in [`ApronTypes.v`](./rocq/ApronTypes.v))
> - A memory lvalue carries only its type; no address expression is attached. (`c_lval` in [`ApronTypes.v`](./rocq/ApronTypes.v))
> - The Apron unary operator is negation only, and the binary operators are addition, subtraction, multiplication, division and modulo. (`apron_unop` in [`ApronTypes.v`](./rocq/ApronTypes.v))
>
> **Operations:** `43` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `41` class C; `2` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-12` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Formal verification in Rocq 9.2.0 (Track B) of the Frama-C `34.0~beta` / `master` Eva Apron numerical domain translation/glue layer (`plugins/eva/src/domains/apron/apron_domain.ml`, `fc_internal_apron.ml`), `Locations_product` (`plugins/eva/src/locations/locations_product.ml`), and `Context_product` (`plugins/eva/src/contexts/context_product.ml`, `abstract_context.ml`), composing read-only on top of the five sibling verified theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified`).

The Apron domain proofs are parameterized over an abstract sound numerical manager interface (`ApronManager`), keeping the C Apron libraries (`boxMPQ`, `octMPQ`, `polkaMPQ`) cleanly at the TCB boundary while also providing a fully verified executable `BoxManager` instance that is extracted to OCaml and exercised live inside Frama-C Eva.

See [PLAN_APRON_GLUE_VERIFIED.md](../docs/PLAN_APRON_GLUE_VERIFIED.md) for the design plan and [TCB_AUDIT.md](./TCB_AUDIT.md) for the trusted computing base audit, axiom breakdown, and explicit scope and modeling caveats.

## Verification Summary

| Metric | Value | Source |
| :--- | :--- | :--- |
| Proof stack | Track B (`rocq-core.9.2.0`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`) | [Dockerfile.rocq](./docker/Dockerfile.rocq) |
| Verification gates | `6 / 6` passed (`21.104 s` offline build) | [rocq_report.json](./rocq/rocq_report.json) |
| Audited theorems (`Print Assumptions`) | `78` (`72` closed under global context, `3` Stdlib-4 bridge, `3` Stdlib-4 + CompCert `Events` bridge, `0` unexpected axioms) | [Extract.v](./rocq/Extract.v) |
| Helper lemmas | `58` (`136` proved statements total, `0` `Admitted`) | [rocq_report.json](./rocq/rocq_report.json) |
| Total Rocq source | `4,984` lines across `9` `.v` files (max `911` lines per file) | [rocq/](./rocq) |
| Extracted OCaml | `2,204` lines (`.ml`) / `595` lines (`.mli`), `0` `Obj.magic`/`assert false`/`==`/`ref`/`:=`/`Float.` | [apron_glue_core_rocq.ml](./rocq/extracted/apron_glue_core_rocq.ml) |
| Negative witnesses | `12` (`9` `class=bug` covering `DEF-APRON-01`..`DEF-APRON-05` + `3` `class=trap`) | [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) |
| C99 differential oracle (Part A) | `36` programs, `71` concrete records, 4-way `gcc`/`clang` (`-O2`/`-O0`) + ASan/UBSan clean | [diff_report.json](./diff/diff_report.json) |
| Live Eva + reproducers (Part B) | `5 / 5` live reproducers reproduced (`apron-upstream-replay` / compiled Eva) and sound under `apron-glue` | [live/](./diff/live) |
| Seeded snippets (Part C) | `40` snippets (`seed=42`), `40` concrete records, 4-way + ASan/UBSan + live Eva `0` soundness failures | [gen_snippets.py](./diff/gen_snippets.py) |
| Direct OCaml + randomized checks (Part D) | `13 / 13` compiled upstream Eva product/`Ival`/`Eval_typ` checks + `3,000 / 3,000` randomized extracted checks | [diff_probe.ml](./diff/diff_probe.ml) |
| Extracted replay (Part E) | `5 / 5` defect classes + `2` design traps verified, `0` soundness failures | [diff_report.json](./diff/diff_report.json) |

## Repository Layout

- [rocq/ApronTypes.v](./rocq/ApronTypes.v) (`605` lines): C99 integer range and overflow configuration, exact modular and `_Bool` normalization (`c99_wrap`), C99 truncating division/modulo (`c99_div`, `c99_rem`), Apron interval (`apron_itv`) and `Texpr1`/`Tcons1` expression/constraint ASTs, and `Ival` conversion (`ival_to_aitv`, `reduce_apron_itv_verified`).
- [rocq/ApronTranslate.v](./rocq/ApronTranslate.v) (`911` lines): Parameterized C-expression and C-condition lowering (`translate_expr`, `coerce`, `reduce_texpr`, `truncate_interval`, `translate_cond`), proving soundness over arbitrary sound interval oracles and C99 overflow modes.
- [rocq/ApronDomain.v](./rocq/ApronDomain.v) (`687` lines): Abstract numerical manager interface (`ApronManager`), environment alignment (`env_union`), and soundness proofs for `apron_assign`, `apron_assume`, `apron_join`, `apron_widen`, `apron_narrow`, `apron_is_included`, `apron_enter_scope`, `apron_leave_scope`, `apron_start_call`, `apron_finalize_call`, `apron_logic_assign`, and `apron_memexec_replay`.
- [rocq/ApronBoxManager.v](./rocq/ApronBoxManager.v) (`850` lines): Verified executable `BoxManager` satisfying the full `ApronManager` soundness contract, including total antisymmetric `box_compare`, deduplicating `box_add_vars`, safe environment alignment, and `box_eval_texpr` / `box_meet_tcons` soundness.
- [rocq/LocationsContextProduct.v](./rocq/LocationsContextProduct.v) (`585` lines): Functorial soundness of `Locations_product` (intersection concretization, `is_volatile` conjunction soundness, checked `loc_prod_size_checked`, `enumerate_valid_bits`, `assume_no_overlap`) and `Context_product` (pairing `top`/`narrow`/`join`/`is_included`/`split`).
- [rocq/ApronGlueApi.v](./rocq/ApronGlueApi.v) (`157` lines): Unified OCaml extraction facade exporting verified translation, domain transfers, `BoxManager`, and location/context product operations.
- [rocq/ApronGlueCompCertBridge.v](./rocq/ApronGlueCompCertBridge.v) (`353` lines): Direct upstream CompCert `3.18` (`compcert.lib.*`, `compcert.common.*`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`) semantics bridge linking C99 wraparound, division/modulo, expression/condition lowering, assignment, conditional branch, and scope/call frame updates to `ClightBigstep.exec_stmt`.
- [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (`548` lines): `12` machine-checked `refute_buggy_*` / `fixed_*` theorem pairs (`24` theorems) covering all `5` confirmed upstream defect families and `3` design traps.
- [rocq/Extract.v](./rocq/Extract.v) (`288` lines): `78` `Print Assumptions` audits and OCaml extraction to [rocq/extracted/apron_glue_core_rocq.ml](./rocq/extracted/apron_glue_core_rocq.ml) and [rocq/extracted/apron_glue_core_rocq.mli](./rocq/extracted/apron_glue_core_rocq.mli).
- [rocq/zarith_shim.ml](./rocq/zarith_shim.ml): Byte-identical copy of [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml).
- [rocq/verify.sh](./rocq/verify.sh): 6-gate offline verification script producing [rocq/rocq_report.json](./rocq/rocq_report.json).
- [diff/c99_apron_glue_oracle.c](./diff/c99_apron_glue_oracle.c), [diff/gen_snippets.py](./diff/gen_snippets.py), [diff/live/](./diff/live), [diff/diff_probe.ml](./diff/diff_probe.ml), and [diff/run_diff.sh](./diff/run_diff.sh): 5-part offline differential suite producing [diff/diff_report.json](./diff/diff_report.json).
- [tests/test_apron_glue_verified.py](./tests/test_apron_glue_verified.py): Automated hygiene, parity, and report validation suite.

## Confirmed Upstream Defects and Design Traps

All five confirmed upstream defects in Frama-C `34.0~beta` / `master` are tracked as GitHub issues on `Harvester57/Frama-C-verification` with label `upstream-pending`:

| Defect ID | GitHub | Failure class | Upstream location | Summary and verified fix | Live reproducer |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `DEF-APRON-01` | `#118` | `soundness` | `apron_domain.ml:251-252` | `translate_expr` on `CastE` omits `coerce` on the operand type before coercing to target type, losing unsigned wraparound and unary negation across widening casts (`(unsigned long long)(a + 1u)` = `4294967296`, `(long long)(-u)` = `-1`). Fixed in `translate_expr`. | [repro_def01_cast_wrap.c](./diff/live/repro_def01_cast_wrap.c) |
| `DEF-APRON-02` | `#119` | `soundness` | `apron_domain.ml:636-637` | `start_call` omits `coerce` on call arguments, assigning out-of-range mathematical values to formals and triggering silent `Bottom` collapse. Fixed in `apron_start_call`. | [repro_def02_start_call.c](./diff/live/repro_def02_start_call.c) |
| `DEF-APRON-03` | `#120` | `soundness` | `apron_domain.ml:289-307` | `truncate_interval` inverts `SignedOverflow`/`UnsignedOverflow` guards (`not (Overflow.get ())`), clamping intervals under wraparound semantics instead of UB semantics. Fixed in `truncate_interval`. | [repro_def03_truncate_itv.c](./diff/live/repro_def03_truncate_itv.c) |
| `DEF-APRON-04` | `#121` | `crash` | `apron_domain.ml:730-745,324` | `reduce_apron_itv` injects `Some Ival.bottom` into `Main_values.Interval.t` when Cvalue and Apron intervals have empty intersection, raising uncaught `Abstract_interp.Error_Bottom` in `ival_to_interval`. Fixed in `reduce_apron_itv_verified` and `ival_to_aitv`. | [repro_def04_reduce_bottom.c](./diff/live/repro_def04_reduce_bottom.c) |
| `DEF-APRON-05` | `#122` | `crash_contract` | `apron_domain.ml:146,375-411,535` | Unchecked environment mismatches in `is_included`/`widen`/`narrow`/`compare`, non-antisymmetric `compare`, duplicate-variable crash in `enter_scope`, and swapped `Mpzf.sub min max` / uncaught half-bounded `Out_of_Scope` in `reduce`. Fixed via `env_union`, `box_add_vars`, `box_compare`, and `reduce_texpr`. | [repro_def05_env_scope.c](./diff/live/repro_def05_env_scope.c) |

Three defense-in-depth design traps are also formalized in [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v):

- `TRAP-BOOL` (`bool_cast_modulo`): `_Bool` normalization requires `v <> 0 -> 1` rather than modulo `256` (`Eval_typ.ik_range IBool` has `i_bits = 8`, mitigated in C front-end by CIL lowering `(_Bool)x` to `(_Bool)(x != 0)`).
- `TRAP-DIV` (`div_floor_vs_c99_trunc`): C99 `/` and `%` truncate toward zero (`-7 / 2 = -3`), whereas mathematical floor division gives `-4`.
- `TRAP-LOCSIZE` (`locations_product_size_mismatch`): `Locations_product.size` calls `Self.fatal` when disjoint product components report distinct concrete sizes; `loc_prod_size_checked` returns `Bottom` instead.

## Reproducing Offline

All Docker commands use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (no host `-v` bind mounts).

### 1. Build the Track B Rocq image (reuses sibling layer cache)

```powershell
docker build -f apron-glue-verified/docker/Dockerfile.rocq -t apron-glue-rocq:local .
```

### 2. Run the 6-gate Rocq verification and extraction

Copy the five read-only sibling `rocq/` directories (`ival-verified`, `fval-verified`, `offsetmap-verified`, `cvalue-verified`, `model-verified`) plus `apron-glue-verified/` into a container created from `apron-glue-rocq:local` (or `model-rocq:local`) with `--network=none`, run `/tmp/work/apron-glue-verified/rocq/verify.sh`, and copy out `rocq/rocq_report.json` and `rocq/extracted/apron_glue_core_rocq.{ml,mli}`.

### 3. Run the 5-part offline differential suite

Copy `apron-glue-verified/` into a container created from `framac-analysis:latest` with `--network=none --entrypoint bash`, run `/tmp/work/apron-glue-verified/diff/run_diff.sh`, and copy out `diff/diff_report.json`.

### 4. Run Python hygiene and report tests

```powershell
pytest apron-glue-verified/tests/test_apron_glue_verified.py
ruff check apron-glue-verified/tests/test_apron_glue_verified.py apron-glue-verified/diff/gen_snippets.py
ruff format --check apron-glue-verified/tests/test_apron_glue_verified.py apron-glue-verified/diff/gen_snippets.py
mypy apron-glue-verified/tests/test_apron_glue_verified.py apron-glue-verified/diff/gen_snippets.py
```
