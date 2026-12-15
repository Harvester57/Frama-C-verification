# Trusted Computing Base (TCB) Audit: `MultidimGlue_core`

This document audits the proof inventory, axiom footprint, CompCert bridge assumptions, OCaml extraction boundary, and Eva plugin marshalling layer for [multidim-glue-verified/](./README.md).

## 1. Proof Stack and Build Environment

- **Stack:** Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`), built from [docker/Dockerfile.rocq](./docker/Dockerfile.rocq) which is byte-identical before `LABEL` to [multidim-verified/docker/Dockerfile.rocq](../multidim-verified/docker/Dockerfile.rocq).
- **Read-only composition:** Compiles against the seven sibling verified theories (`HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`, `MultidimVerified`) without modifying any sibling source file.
- **Offline verification:** [rocq/verify.sh](./rocq/verify.sh) executes offline (`--network=none`), builds the 10 `.v` files of this stage (with the seven sibling theories) in `60.948 s`, and passes `6 / 6` gates as recorded in [rocq/rocq_report.json](./rocq/rocq_report.json).

## 2. Per-File Proof Inventory

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [rocq/BoundExp.v](./rocq/BoundExp.v) | 687 | 6 | 13 | Linear C index expressions, total `AddrOf` oracle, dependency extraction, unsigned-wraparound guards |
| [rocq/CellLocation.v](./rocq/CellLocation.v) | 279 | 8 | 0 | Lvalue/pointer-offset translation on `AbstractOffset`, checked inner-array indexing |
| [rocq/CellMemory.v](./rocq/CellMemory.v) | 3511 | 83 | 87 | Patricia-tree multi-base map (`ptree`/`pset`), `cm_hc` hash-cons/`fast_eq` hooks, `wf_cm_state`, `ref_inv`, struct copy, scope, memexec replay, single-pass lattice ops |
| [rocq/MultidimDomain.v](./rocq/MultidimDomain.v) | 367 | 31 | 0 | Domain transfer entrypoints and `*_hc` variants (`assign`, `assume`, calls, scopes, `array_partition`, `memexec`) |
| [rocq/MultidimGlueCexp.v](./rocq/MultidimGlueCexp.v) | 367 | 18 | 0 | Verified adapter-side offset lowering, pure bit scaling, `cloc` construction, extract/assume/assign/call/init dispatch (`verified_multidim.ml`: `998 -> 451` LoC) |
| [rocq/MultidimGlueApi.v](./rocq/MultidimGlueApi.v) | 530 | 20 | 0 | Extraction facade (base + `*_hc` + `api_glue_cexp_*` glue exports, `pset` builders, core constructors/ops, the `*_fast_hc` lattice shortcuts and their soundness theorems, the valuation fold, assignment and ACSL-extension transfers that decide their identity cases, with case equations, `wf`/`ref_inv` and scope soundness) |
| [rocq/MultidimGlueCompCertBridge.v](./rocq/MultidimGlueCompCertBridge.v) | 288 | 10 | 3 | Upstream CompCert `3.18` Clight/Memory bridge |
| [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | 429 | 18 | 5 | 9 machine-checked defect/fix witness pairs on real `MultidimGlue_core` types |
| [rocq/Extract.v](./rocq/Extract.v) | 422 | 0 | 0 | 194 `Print Assumptions` audits, OCaml extraction directives, extraction of `multidim_glue_rocq` (the 33 values Frama-C names) |
| [rocq/ExtractDiff.v](./rocq/ExtractDiff.v) | 291 | 0 | 0 | The same directives, extraction of `multidim_glue_diff_rocq` (116 roots: the 115 operations of the differential harness and `IvalSpec.top`) |
| **Total** | **7,171** | **194** | **108** | **302 proved statements, 0 `Admitted`** |

## 3. Axiom Audit (`Print Assumptions`)

Every one of the `194` top-level `Theorem` statements is audited via `Print Assumptions` in [rocq/Extract.v](./rocq/Extract.v) and checked automatically by Gate 3 of [rocq/verify.sh](./rocq/verify.sh):

- **Closed under the global context (0 axioms):** `190` theorems (all theorems in `BoundExp.v`, `CellLocation.v`, `CellMemory.v`, `MultidimDomain.v`, `MultidimGlueCexp.v`, `MultidimGlueApi.v`, `NegativeWitnesses.v`, plus `6` theorems in `MultidimGlueCompCertBridge.v`).
- **Stdlib-4 axioms only:** `3` theorems in `MultidimGlueCompCertBridge.v` (`functional_extensionality_dep`, `proof_irrelevance`, `Classical_Prop.classic`, `ClassicalChoice.choice` via CompCert `Memory`/`Ctypes`).
- **Stdlib-4 + CompCert `Events` axioms:** `1` theorem in `MultidimGlueCompCertBridge.v` (Clight big-step execution via CompCert `ClightBigstep` / `Events.external_functions_sem`).
- **Unexpected or custom axioms:** `0`.
- **Forbidden declarations (`Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Abort`, etc.):** `0` across all 10 `.v` files (verified by both Gate 2 of `verify.sh` and [test_multidim_glue_verified.py](./tests/test_multidim_glue_verified.py)).

## 4. Upstream CompCert `3.18` Bridge Scope

[rocq/MultidimGlueCompCertBridge.v](./rocq/MultidimGlueCompCertBridge.v) imports upstream `coq-compcert.3.18` directly:

- `From compcert Require Import AST Maps Integers Floats Values Memdata Memory Globalenvs Events.`
- `From compcert Require Import Ctypes Cop Clight ClightBigstep.`

There are zero manual CompCert mirrors. The bridge covers:

1. Multi-base CompCert `Mem.mem` states linked to `CellMemory` (`cm_gamma`) via an injective base-to-block mapping.
2. Struct copy (`cm_replace`) preserving `ref_inv` and soundness when followed by mutation of a bound variable.
3. Pointer-indexed inner-array writes guarded by `add_index_checked` matching CompCert `Val.add` / `Cop.sem_add` offset arithmetic.
4. Unsigned wraparound guards (`guard_no_wrap`, `guard_incr_no_wrap`) matching CompCert `Int.add` / `Int.unsigned` modular semantics.
5. Call/scope and `memexec` replay preservation across CompCert Clight execution steps.

## 5. Extraction Boundary and `zarith_shim.ml`

- **Extracted artifacts:** [rocq/Extract.v](./rocq/Extract.v) extracts the 33 values that a Frama-C file names (`dropin-integration/eva_plugins/verified_multidim/verified_multidim.ml`: `MultidimApi.api_mk_cfg`, `MultidimApi.api_mv_to_bit`, 30 `MultidimGlueApi` operations and `IvalSpec.top`) to [rocq/extracted/multidim_glue_rocq.ml](./rocq/extracted/multidim_glue_rocq.ml) (`4,796` lines) and [rocq/extracted/multidim_glue_rocq.mli](./rocq/extracted/multidim_glue_rocq.mli) (`1,310` lines): this is the module Frama-C links. [rocq/ExtractDiff.v](./rocq/ExtractDiff.v) states the same directives and extracts 116 roots (`IvalSpec.top`, the 10 `MultidimApi` operations and the 105 `MultidimGlueApi` operations, so every root of `Extract.v`) to [rocq/extracted/multidim_glue_diff_rocq.ml](./rocq/extracted/multidim_glue_diff_rocq.ml) (`5,658` lines) and [rocq/extracted/multidim_glue_diff_rocq.mli](./rocq/extracted/multidim_glue_diff_rocq.mli) (`1,663` lines), which the differential harness links. Gate 4 of `verify.sh` checks that a fresh extraction of both is identical to the committed files, that both files state the same `121` directives and import the same modules, that neither states a theorem, that only `Extract.v` audits assumptions, that every root of `Extract.v` is a root of `ExtractDiff.v`, and that every block of `multidim_glue_rocq.{ml,mli}` appears verbatim in `multidim_glue_diff_rocq.{ml,mli}`, so the code Frama-C links is code the harness runs.
- **Extraction hygiene:** Verified zero occurrences of `Obj.magic`, `assert false`, `==`, `ref`, `:=`, and `Float.` in the `.ml` and `.mli` of both modules (Gate 4 of `verify.sh` and `test_zarith_shim_parity_and_extraction_hygiene`).
- **Arithmetic shim:** [rocq/zarith_shim.ml](./rocq/zarith_shim.ml) (SHA-256 `63301c0e6b33dad6d5ba0b0c0f601241c148974d67da82d17500d6c9a1d18724`) is byte-identical to [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml). No `float_shim.ml` is present.
- **Compile & smoke test (Gate 5):** Both modules compiled with `ocamlopt` (`OCaml 5.5.2` + `zarith.1.14`); the 33 values of `multidim_glue_rocq` are checked against a typed signature, the 115 `api_*` values of `multidim_glue_diff_rocq` against `MultidimGlueApi.v` and the root list of `ExtractDiff.v`; the smoke tests run on `multidim_glue_diff_rocq`, exercising `guard_no_wrap`, `add_index_checked`, `cm_replace`, `cm_set_tracking`, `cm_overwrite_sound_op`, `be_vars`, `be_eval_oracle`, and `cm_narrow`.

## 6. Thin Eva Plugin Marshalling (`diff/diff_probe.ml`)

In [diff/diff_probe.ml](./diff/diff_probe.ml), Part E registers `MultidimGlue_core` as a live Eva domain (`-eva-domains multidim-glue`) using `Eva__Domain_builder.Complete_Simple_Cvalue` with `type t = MG.cm_state`, where `MG` is the harness module `Multidim_glue_diff_rocq`, which holds every definition of `Multidim_glue_rocq` (gate 4).

- **Inside verified extracted OCaml (`Multidim_glue_diff_rocq`):**
  - Unsigned wraparound checks (`guard_no_wrap`, `guard_incr_no_wrap`, `bound_of_exp_checked`).
  - Checked inner-array indexing (`add_index_checked`, `cl_add_offset`).
  - Bound-variable dependency extraction (`be_vars`) and total `AddrOf` oracle (`be_eval_oracle`).
  - Multi-base memory map, `ref_inv` referer tracking, struct copy (`cm_replace`), `eva_domain_scope` (`cm_set_tracking`), `memexec` invalidation (`cm_overwrite_sound_op`), lattice operations (`cm_join`, `cm_widen`, `cm_narrow`, `cm_is_included`), and domain transfers (`md_*`).
- **Remaining unverified TCB in `diff_probe.ml`:**
  - Syntactic CIL-to-AST marshalling (`Cil_types.exp` -> `bound_exp`, `Cil_types.typ` -> `mtyp`, `Cil_types.lval` -> `cl_offset`, `Base.t` -> integer `base_id`).
  - Converting Eva `Cvalue.V.t` / `Ival.t` bounds to `IvalSpec` / `Z.t` intervals and back when answering Eva `extract_expr` / `extract_lval` queries.
  - Extracting concrete values and reachability from Eva's `Db.Value` / `Eva.Results` to compare against the 4-way C99 oracle.

## 7. Differential Validation Summary

[diff/diff_report.json](./diff/diff_report.json) records:

- **Part A (4-way C99 oracle):** `158` programs, `22,814` concrete records, byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0`, and clean under `clang -O1 -fsanitize=address,undefined -fno-sanitize-recover=all`.
- **Part B (upstream Frama-C `34.0~beta` `-eva-domains multidim`):** `0` unexplained failures; reproduces known defects on programs `27`, `28`, `61`, and `155`.
- **Part D (direct extracted API calls):** `9 / 9` glue/guard model checks passed and `600` seeded multi-base state sequences preserved `ref_inv` with `0` failures.
- **Part E (live Eva `-eva-domains multidim-glue`):** `44,320` checks across 4 configurations (`e_d0_l8`, `e_d1_l8`, `e_d0_l3`, `e_slevel20_d1_l4`) with `0` value failures and `0` reachability failures.
- **Live reproducer catalogue:** `10 / 10` defects reproduced live on upstream Frama-C `34.0~beta` and `10 / 10` verified sound (no crashes, no unsound values/reachability) under `multidim-glue`.
