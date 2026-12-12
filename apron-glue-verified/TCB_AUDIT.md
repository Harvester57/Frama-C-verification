# Trusted Computing Base (TCB) Audit: `ApronGlue_core`

This document audits the proof inventory, axiom footprint, CompCert bridge assumptions, OCaml extraction boundary, Eva plugin marshalling layer, and explicit scope and modeling caveats for [apron-glue-verified/](./README.md).

## 1. Proof Stack and Build Environment

- **Stack:** Track B (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`), built from [docker/Dockerfile.rocq](./docker/Dockerfile.rocq), which is byte-identical before `LABEL` to [model-verified/docker/Dockerfile.rocq](../model-verified/docker/Dockerfile.rocq) for full Docker layer-cache sharing.
- **Read-only composition:** Compiles against the five sibling verified theories (`IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`) without modifying any sibling file.
- **Offline verification:** [rocq/verify.sh](./rocq/verify.sh) executes offline (`--network=none`), compiles all `9` `.v` files in `21.104 s`, and passes `6 / 6` gates as recorded in [rocq/rocq_report.json](./rocq/rocq_report.json) with `"notes": []`.

## 2. Per-File Proof Inventory

| File | Lines | Theorems | Lemmas | Role |
| :--- | ---: | ---: | ---: | :--- |
| [rocq/ApronTypes.v](./rocq/ApronTypes.v) | 605 | 5 | 14 | Integer ranges, `c99_wrap`, `c99_div`/`c99_rem`, `apron_itv`, `Texpr1`/`Tcons1` AST, safe `Ival` narrowing |
| [rocq/ApronTranslate.v](./rocq/ApronTranslate.v) | 911 | 9 | 12 | `translate_expr`, `coerce`, `reduce_texpr`, `truncate_interval`, `translate_cond` soundness |
| [rocq/ApronDomain.v](./rocq/ApronDomain.v) | 687 | 13 | 8 | Parameterized `ApronManager` interface, environment alignment, domain transfer soundness |
| [rocq/ApronBoxManager.v](./rocq/ApronBoxManager.v) | 850 | 3 | 21 | Executable verified `BoxManager` satisfying `ApronManager` soundness |
| [rocq/LocationsContextProduct.v](./rocq/LocationsContextProduct.v) | 585 | 13 | 1 | Functorial soundness of `Locations_product` and `Context_product` |
| [rocq/ApronGlueApi.v](./rocq/ApronGlueApi.v) | 157 | 0 | 0 | Unified OCaml extraction facade |
| [rocq/ApronGlueCompCertBridge.v](./rocq/ApronGlueCompCertBridge.v) | 353 | 11 | 1 | Direct upstream CompCert `3.18` `Clight` / `ClightBigstep` bridge |
| [rocq/NegativeWitnesses.v](./rocq/NegativeWitnesses.v) | 548 | 24 | 1 | `12` machine-checked `refute_buggy_*` / `fixed_*` witness pairs |
| [rocq/Extract.v](./rocq/Extract.v) | 288 | 0 | 0 | `78` `Print Assumptions` audits and OCaml extraction directives |
| **Total** | **4,984** | **78** | **58** | **136 proved statements, 0 `Admitted`** |

## 3. Axiom Audit (`Print Assumptions`)

Every one of the `78` top-level `Theorem` statements is audited via `Print Assumptions` in [rocq/Extract.v](./rocq/Extract.v) and verified automatically by Gate 3 of [rocq/verify.sh](./rocq/verify.sh):

- **Closed under the global context (0 axioms):** `72` theorems (all `67` theorems in `ApronTypes.v`, `ApronTranslate.v`, `ApronDomain.v`, `ApronBoxManager.v`, `LocationsContextProduct.v`, and `NegativeWitnesses.v`, plus `5` theorems in `ApronGlueCompCertBridge.v`).
- **Stdlib-4 axioms only:** `3` theorems in `ApronGlueCompCertBridge.v` (`functional_extensionality_dep`, `proof_irrelevance`, `Classical_Prop.classic`, `ClassicalChoice.choice` imported via CompCert `Ctypes`/`Cop`).
- **Stdlib-4 + CompCert `Events` axioms:** `3` theorems in `ApronGlueCompCertBridge.v` (`ClightBigstep.exec_stmt` assignment, branch, and scope/call frame soundness via CompCert `Events.external_functions_sem`).
- **Unexpected or custom axioms:** `0`.
- **Forbidden declarations (`Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context`, `Abort`):** `0` across all `9` `.v` files (checked by Gate 1 of `verify.sh` and [test_apron_glue_verified.py](./tests/test_apron_glue_verified.py)).

## 4. Upstream CompCert `3.18` Bridge Scope

[rocq/ApronGlueCompCertBridge.v](./rocq/ApronGlueCompCertBridge.v) imports upstream `coq-compcert.3.18` directly with zero manual CompCert mirrors:

- `From compcert Require Import Coqlib Maps Errors Integers AST Memdata Memory Values Globalenvs Events.`
- `From compcert Require Import Ctypes Cop Clight ClightBigstep.`

The bridge proves:

1. `c99_wrap` matches CompCert `Int.unsigned (Int.repr v)`, `Int.signed (Int.repr v)`, `Int64.unsigned (Int64.repr v)`, `Int64.signed (Int64.repr v)`, and `Cop.bool_val` for `Tint`/`Tlong`/`I8`/`I16`/`I32`/`IBool`.
2. `c99_div` and `c99_rem` match CompCert `Cop.sem_div` and `Cop.sem_mod` (`Z.quot`/`Z.rem` truncation toward zero).
3. Verified expression lowering (`translate_expr` + `coerce` + `truncate_interval`) and condition lowering (`translate_cond`) are sound with respect to CompCert `Clight.eval_expr`.
4. `apron_assign`, `apron_assume`, and scope/call updates preserve the Clight concretization relation across `ClightBigstep.exec_stmt`.

## 5. Extraction Boundary and `zarith_shim.ml`

- **Extracted artifacts:** [rocq/extracted/apron_glue_core_rocq.ml](./rocq/extracted/apron_glue_core_rocq.ml) (`2,204` lines, `68,515` bytes, SHA-256 `aea645826380b395ac96772a32f53bcf03fcf462ca912581f04158546fdf20b4`) and [rocq/extracted/apron_glue_core_rocq.mli](./rocq/extracted/apron_glue_core_rocq.mli) (`595` lines, `17,690` bytes, SHA-256 `50373648b0cb70326a27cd033fc709049beb80dc75cb2a668ddaf304fdc846a2`).
- **Extraction hygiene:** Verified zero occurrences of `Obj.magic`, `assert false`, `==`, `ref`, `:=`, and `Float.` in both `.ml` and `.mli` (Gate 4 of `verify.sh` and `test_zarith_shim_parity_and_extraction_hygiene`).
- **Arithmetic shim:** [rocq/zarith_shim.ml](./rocq/zarith_shim.ml) (SHA-256 `63301c0e6b33dad6d5ba0b0c0f601241c148974d67da82d17500d6c9a1d18724`) is byte-identical to [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml). No `float_shim.ml` is present.
- **Compile & smoke test (Gate 5):** Compiled with `ocamlopt` (`OCaml 5.5.2` + `zarith.1.14`) and executed against direct smoke tests exercising `api_apron_translate_expr`, `api_apron_coerce`, `api_apron_truncate_interval`, `api_apron_reduce_itv`, `api_apron_assign`, `api_apron_start_call`, `api_apron_enter_scope`, `api_apron_is_included`, `api_loc_prod_size_checked`, `api_loc_prod_is_volatile`, and `api_ctx_prod_narrow`.

## 6. Thin Eva Plugin Marshalling (`diff/diff_probe.ml`)

In [diff/diff_probe.ml](./diff/diff_probe.ml), `ApronGlue_core` is registered live as `-eva-domains apron-glue` via `Eva__Domain_builder.Complete_Simple_Cvalue`, alongside a faithful replay domain `-eva-domains apron-upstream-replay` that replicates upstream `apron_domain.ml`'s exact translation, coercion, `start_call`, and `truncate_interval` logic on the same backend.

- **Inside verified extracted OCaml (`Apron_glue_core_rocq`):**
  - `translate_expr`, `coerce`, `reduce_texpr`, `truncate_interval`, and `translate_cond`.
  - `apron_assign`, `apron_assume`, `apron_join`, `apron_widen`, `apron_narrow`, `apron_is_included`, `apron_enter_scope`, `apron_leave_scope`, `apron_start_call`, `apron_finalize_call`, `apron_logic_assign`, and `apron_memexec_replay`.
  - `BoxManager` interval evaluation, constraint tightening, environment union, deduplicating variable insertion, and antisymmetric comparison.
  - `reduce_apron_itv_verified`, `ival_to_aitv`, `loc_prod_size_checked`, `loc_prod_is_volatile`, and `ctx_prod_*`.
- **Remaining unverified TCB in `diff_probe.ml`:**
  - Syntactic CIL/Eva AST marshalling (`Eva_ast.exp` -> `c_exp`, `Cil_types.typ` -> `int_range`, `Eva_ast.lval` -> `c_lval`, `Main_locations.PLoc.location` -> `loc_bases`).
  - Converting `Cvalue.V.t` / `Ival.t` bounds to `apron_itv` and back for `extract_expr` / `extract_lval` and oracle valuation lookup.
  - Parsing Eva analysis summary logs and writing `diff_report.json`.

## 7. Scope and Modeling Caveats

1. **Optional Apron C libraries are not installed in `framac-analysis:latest` (`apron_opam_available: false`):** Neither `framac-analysis:latest` (`34.0~beta`) nor `framac-master-audit:438c6df4` (`35.0~~dev`) has the optional `apron` opam package (`apron.apron`, `boxMPQ`, `octMPQ`, `polkaMPQ`) compiled into Frama-C. Consequently:
   - The Rocq proofs parameterize `ApronDomain.v` over an abstract `ApronManager` interface so soundness holds for any sound Apron C manager (`Box`, `Oct`, `Polka` loose/strict/equalities), keeping the native Apron C libraries and their OCaml C stubs cleanly outside the proof TCB.
   - Live reproduction of `DEF-APRON-01`..`DEF-APRON-03` inside Frama-C Eva uses `apron-upstream-replay` (verbatim upstream `apron_domain.ml` translation/coercion/`start_call`/`truncate_interval` logic executing inside live Frama-C `34.0~beta` Eva over the verified box backend), while `DEF-APRON-04` (`Ival.min_and_max Ival.bottom` raising `Abstract_interp.Error_Bottom`) and `Locations_product` / `Context_product` (`TRAP-LOCSIZE` `Self.fatal`, `is_volatile`, `narrow`, `assume_no_overlap`) execute directly against the compiled `frama-c-eva.core` library installed in `framac-analysis:latest`.
2. **Integer-only expression scope:** Upstream `apron_domain.ml` only tracks non-volatile integer variables (`Base.is_var`, `Cil.isIntegralType`, non-bitfield) and falls back to `None` (imprecise / oracle interval) on floating-point expressions, pointer arithmetic, bitwise/shift operators, bitfields, volatile lvalues, and imprecise/aliased lvalues. Our Rocq model mirrors this exact scope: non-integer, volatile, and unsupported operations fall back soundly to the Cvalue oracle interval or kill all possibly-aliased bases (`kill_location`), and no floating-point Apron rounding semantics is modeled.
3. **CIL front-end `_Bool` lowering (`TRAP-BOOL`):** Although upstream `Eval_typ.ik_range IBool` reports `{ i_bits = 8; i_signed = false }` (confirmed live in Part D), Frama-C's CIL front-end rewrites C `(_Bool)x` into `(_Bool)(x != 0)` before Eva sees the AST. Therefore `bool_cast_modulo` is classified as a defense-in-depth design trap (`class=trap`) rather than a live C front-end soundness bug, and `ApronTypes.c99_wrap` handles `ir_is_bool = true` explicitly regardless of front-end normalization.
4. **`Locations_product.size` API limitation (`TRAP-LOCSIZE`):** Upstream `Locations_product.size` returns `Int_Base.t` (which has `` `Top `` and `` `Value z ``, but no `` `Bottom ``) and calls `Self.fatal` when the left and right components report distinct concrete sizes. `LocationsContextProduct.loc_prod_size_checked` models the sound fix using `or_bottom`, while `diff_probe.ml` confirms the live `Self.fatal` exception directly on compiled `Eva__Locations_product.Make`.
5. **Non-relational precision of `BoxManager`:** The executable `ApronBoxManager.v` instance extracted into `apron_glue_core_rocq.ml` is an interval (box) domain that proves the `ApronManager` interface is inhabited and enables live differential testing without native C Apron bindings. Relational invariants (`x == y`, octagons, polyhedra) depend on plugging in a relational `ApronManager` (such as `octMPQ` or `polkaMPQ`) satisfying the same `ApronManager` soundness obligations.
6. **CompCert bridge memory model scope:** `ApronGlueCompCertBridge.v` models Clight local/temporary integer environments (`Clight.temp_env`) and scalar `Sassign` / `Sifthenelse` / scope transitions via `ClightBigstep.exec_stmt`. Heap aliasing, volatile memory accesses, and recursive call-stack copy-base renaming (`copy_base`) are abstracted at the `loc_bases` / `ApronDomain` level rather than full CompCert `Mem.mem` pointer aliasing.

## 8. Differential Validation Summary

[diff/diff_report.json](./diff/diff_report.json) records all five parts passing (`"status": "passed"`, `"passed": true`):

- **Part A (4-way C99 oracle):** `36` programs, `71` concrete records, byte-identical across `gcc -O2`, `gcc -O0`, `clang -O2`, `clang -O0`, and clean under `clang -O1 -fsanitize=address,undefined -fno-sanitize-recover=all`.
- **Part B (live Frama-C `34.0~beta` Eva + 5 live reproducers):** `0` invalid statuses on the 36-program oracle under `-eva-domains cvalue,apron-glue`; `5 / 5` reproducers pass concrete 4-way + ASan/UBSan checks and verify sound under `apron-glue`, with `DEF-APRON-01` and `DEF-APRON-02` triggering silent `NON TERMINATING FUNCTION` bottom collapse under `apron-upstream-replay`.
- **Part C (40 seeded C99 snippets, `seed=42`):** `40 / 40` records pass 4-way + ASan/UBSan and live Eva (`0` soundness failures).
- **Part D (direct OCaml checks):** `13 / 13` checks on compiled upstream `Eva__Locations_product.Make`, `Eva__Context_product.Make`, `Eva__Eval_typ.ik_range`, and `Frama_c_kernel.Ival.min_and_max` (confirming live `Locations_product.size` `Self.fatal` and live `DEF-APRON-04` `Error_Bottom`), plus `3,000 / 3,000` randomized checks on extracted `Apron_glue_core_rocq`.
- **Part E (extracted replay):** `5 / 5` defect families (`DEF-APRON-01`..`DEF-APRON-05`) and `2` design traps verified with `0` soundness failures.
