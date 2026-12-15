# Trusted Computing Base Audit: `InoutSign_core`

This audit lists what must be trusted for the results of [`./README.md`](./README.md) to hold.

## 1. Proof Checker and Libraries

- Rocq `9.2.0` (`rocq-core`, `coq-core`) and `rocq-stdlib 9.2.0`.
- `coq-flocq 4.2.2` and `coq-compcert 3.18`, used read-only (`compcert.lib.{Coqlib,Maps,Integers,Floats}`, `compcert.common.{AST,Values,Memdata,Memory,Globalenvs,Events}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`). No CompCert definition is copied.
- The sibling theories `HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified` ([`../hptmap-verified/rocq/`](../hptmap-verified/rocq/HptTree.v), [`../ival-verified/rocq/`](../ival-verified/rocq/IvalSpec.v), [`../model-verified/rocq/`](../model-verified/rocq/MemoryZone.v), ...), built from source by [`./rocq/verify.sh`](./rocq/verify.sh).
- The image [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq), whose layers before `LABEL` are byte-identical to [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq).

## 2. Axioms

Gate 3 of [`./rocq/verify.sh`](./rocq/verify.sh) parses `Print Assumptions` for every `Theorem` (`228`/`228`, including `16` closed theorems in [`./rocq/SignCexp.v`](./rocq/SignCexp.v) backing the shrunk `verified_sign.ml` adapter: `489 -> 248` LoC). The only assumptions are:

- `ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep`, `Classical_Prop.classic` (standard library real numbers, brought by Flocq through CompCert's `Integers` and `Floats`): `31` theorems.
- `Events.external_functions_sem`, `Events.inline_assembly_sem` (CompCert parameters, through `ClightBigstep`): `6` theorems, all in [`./rocq/InoutSignCompCertBridge.v`](./rocq/InoutSignCompCertBridge.v).

Gate 1 rejects `Admitted`, `Axiom`, `Parameter`, `Conjecture`, `Variable`, `Hypothesis`, `Context` and `Abort` in every `.v` file.

## 3. Modelling Assumptions

- **Signs** are concretized on mathematical integers; machine wrapping is modelled by `wrap` on an integer range, and the link with CompCert 32-bit integers is `signed_repr_wrap`.
- **Simple_memory** abstracts `Base` locations by base identifiers with a `var_info` (size, declared type, tracked, volatile) and offsets over `HptmapVerified` canonical Patricia trees (`ptree`) and sets (`pset`) with parametric `fast_eq`/`val_fast_eq` and `intern` hooks; a concrete memory gives the value of each whole variable read at its declared type. `Precise_locs` and `Locations.Addresses` are not modelled bit by bit.
- **Inout** zones are `ModelVerified.MemoryZone` zones (bits); `Memory_zone.meet` is modelled by `z_narrow`, the intersection. The concrete semantics is a trace of bit reads and writes; the zones of `zone_of_exp` and `enumerate_valid_bits` are inputs of the transfer functions, as they are inputs of the upstream ones (computed by Eva from the valuation).
- **Hcexprs** covers constants, variables, `Mem`, `Index`, unary and binary operators, casts, `AddrOf` and `StartOf`; floating-point constants are binary64 bit patterns, and OCaml's float `=` is modelled on bit patterns (zeros equal, NaN unequal).

## 4. Extraction and OCaml

- [`./rocq/Extract.v`](./rocq/Extract.v) extracts the `42` values that a Frama-C file names (`28` `InoutSignApi` operations, `12` `SignValue` functions and constants that the verified-sign adapter calls, and `IntIntervals.insert_itv` and `IntIntervals.itv_of_list`, which the patched `inout_domain.ml` calls) to [`./rocq/extracted/inout_sign_core_rocq.ml`](./rocq/extracted/inout_sign_core_rocq.ml) (`1,958` lines) and its `.mli` (`666` lines): this is the module Frama-C links. [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) states the same directives and extracts the `113` `InoutSignApi` operations and the same `14` functions (`127` roots) to [`./rocq/extracted/inout_sign_diff_rocq.ml`](./rocq/extracted/inout_sign_diff_rocq.ml) (`3,473` lines) and its `.mli` (`1,099` lines), which the differential harness links.
- Both extractions (Gate 4) are checked for `Obj.magic`, `assert false`, `==`, `ref`, `:=` and `mutable`, and compared byte for byte with [`./rocq/extracted/`](./rocq/extracted/inout_sign_core_rocq.ml); Gate 4 also checks that both files state the same directives and that every block of `inout_sign_core_rocq.{ml,mli}` appears verbatim in `inout_sign_diff_rocq.{ml,mli}`, so the code Frama-C links is code the harness runs.
- The extracted code runs on [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (byte-identical to the `FvalVerified` shim) and Zarith `1.14`; integers are extracted to `Zarith_shim.z`, `nat` to `int`.
- Gate 5 compiles both modules with OCaml `5.5.2`, checks the `42` values of `inout_sign_core_rocq` against a typed signature and the `113` `api_*` values of `inout_sign_diff_rocq` against `InoutSignApi.v`, and runs a smoke test on `inout_sign_diff_rocq`; the differential suite links `inout_sign_diff_rocq` with the installed Frama-C libraries.

## 5. Differential Suite

- Ground truth is a real C execution: gcc and clang at `-O2` and `-O0` must agree byte for byte, and an ASan/UBSan build must be clean ([`./diff/run_diff.sh`](./diff/run_diff.sh)).
- The suite trusts Frama-C's own printing of the inout dump and of property statuses, parsed by [`./diff/diff_driver.py`](./diff/diff_driver.py).
- The direct OCaml checks of [`./diff/diff_probe.ml`](./diff/diff_probe.ml) call the installed `Sign_val`, `Eva__Sign_value` and `Eva__Hcexprs` modules of `framac-analysis:latest`.
