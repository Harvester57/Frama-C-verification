# Trusted Computing Base Audit (`bitwise-offsm-verified`)

This document accounts for every axiom, external parameter, extraction primitive, and verification gate relied upon by [BitwiseOffsmApi.v](./rocq/BitwiseOffsmApi.v) and its extracted OCaml modules: [bitwise_offsm_rocq.ml](./rocq/extracted/bitwise_offsm_rocq.ml), which Frama-C links, and [bitwise_offsm_diff_rocq.ml](./rocq/extracted/bitwise_offsm_diff_rocq.ml), which the differential harness links.

## 1. Axiom & Assumption Classification ([Extract.v](./rocq/Extract.v), [verify.sh](./rocq/verify.sh))

Gate 3 of [verify.sh](./rocq/verify.sh) verifies dynamically that the `Print Assumptions` list in [Extract.v](./rocq/Extract.v) equals the exact set of `Theorem` declarations across all seven proof files (`170/170` theorems, including `19` theorems in [BitwiseCexp.v](./rocq/BitwiseCexp.v) backing the shrunk `verified_bitwise.ml` adapter: `1,050 -> 462` LoC), with zero custom axioms (`zero_custom_axioms = true` in [rocq_report.json](./rocq/rocq_report.json)):

| Class | Count | Allowed Assumptions | Scope |
| --- | --- | --- | --- |
| Closed under global context | `156` | None | [BitwiseTypes.v](./rocq/BitwiseTypes.v) (`8/8`), [OffsmDomain.v](./rocq/OffsmDomain.v) (`54/54`, including parametric `HptmapVerified` Patricia-tree `bw_*_hc` soundness/wf theorems), integer/lattice/bitwise core of [OffsmValue.v](./rocq/OffsmValue.v) (`35/38`), [BitwiseCexp.v](./rocq/BitwiseCexp.v) (`13/19`), [BitwiseOffsmApi.v](./rocq/BitwiseOffsmApi.v) (`17/18`), [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (`17/18`), discrete bridge theorems in [BitwiseCompCertBridge.v](./rocq/BitwiseCompCertBridge.v) (`12/15`) |
| `Stdlib.Reals`-only | `13` | `Classical_Prop.classic`, `ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep` | Float32/64 bit-punning and `Cvalue`/`Fval`/`Cop`/`BitwiseCexp` reduced-product theorems |
| `Stdlib.Reals` + CompCert `Events` | `1` | Above `Stdlib.Reals` axioms plus `Events.external_functions_sem` and `Events.inline_assembly_sem` | `BitwiseCompCertBridge.bridge_clight_bitwise_and_assign_sound` (`ClightBigstep.exec_stmt` quantifies over upstream CompCert external call parameters) |
| Unexpected axioms | `0` | None | Enforced hard failure in Gate 3 of [verify.sh](./rocq/verify.sh) |

All proof files contain `0` `Admitted`, `0` `admit`, `0` custom `Axiom`/`Parameter`/`Variable`/`Hypothesis` declarations, ASCII-only bytes, LF line endings, and zero tabs.

## 2. Upstream CompCert `3.18` Bridge ([BitwiseCompCertBridge.v](./rocq/BitwiseCompCertBridge.v))

- Imports upstream `compcert.lib.{Coqlib,Maps,Integers,Floats,Zbits}`, `compcert.common.{AST,Values,Memdata,Memory,Events,Globalenvs}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, and `compcert.x86.Archi` directly.
- Zero manual CompCert semantics mirrors exist anywhere in [bitwise-offsm-verified](./README.md).
- Covers `15` bridge theorems and `5` helper lemmas across both `big_endian` and `little_endian` layouts, `Mem.empty` / `Mem.store` / `Mem.load`, `Float32` / `Float` bit-punning (`+0.0`, `-0.0`, `qNaN`), and `ClightBigstep.exec_stmt`.

## 3. OCaml Extraction TCB

- **Shim**: [zarith_shim.ml](./rocq/zarith_shim.ml) (`121` LoC) is byte-identical to sibling [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml) and maps Rocq `Z`/`positive`/`N` operations onto arbitrary-precision `Zarith.Z`.
- **Extraction split**: [Extract.v](./rocq/Extract.v) extracts the `55` values that the verified fork names (the adapter `verified_bitwise.ml` and the Eva files `offsm_domain.ml` and `offsm_value.ml`) to [bitwise_offsm_rocq.ml](./rocq/extracted/bitwise_offsm_rocq.ml) and [bitwise_offsm_rocq.mli](./rocq/extracted/bitwise_offsm_rocq.mli) (`7,105` and `1,402` lines): this is the module Frama-C links. [ExtractDiff.v](./rocq/ExtractDiff.v) states the same `93` directives and no theorem, and extracts `124` roots, every root of `Extract.v` among them, to [bitwise_offsm_diff_rocq.ml](./rocq/extracted/bitwise_offsm_diff_rocq.ml) and [bitwise_offsm_diff_rocq.mli](./rocq/extracted/bitwise_offsm_diff_rocq.mli) (`7,930` and `1,695` lines), which the differential harness links. Gate 4 checks that both fresh extractions are identical to the committed files, that both files state the same directives, that every root of `Extract.v` is a root of `ExtractDiff.v`, and that every block of `bitwise_offsm_rocq.{ml,mli}` (`995` and `535` blocks) appears verbatim in `bitwise_offsm_diff_rocq.{ml,mli}`, so the code Frama-C links is code the harness runs.
- **Extracted OCaml hygiene**: Gate 4 verifies `0` `Obj.magic`, `0` `assert false`, `0` `==`, and `0` mutable references (`ref`, `:=`, `mutable`) across both modules.
- **Signature & count lock**: Gate 5 compiles [zarith_shim.ml](./rocq/zarith_shim.ml) and both modules, checks the `55` values of `bitwise_offsm_rocq` against the typed module type `BITWISE_OFFSM_CORE` and `bitwise_offsm_diff_rocq` against `BITWISE_OFFSM_DIFF` (`66` `api_*` declarations: the `65` operations counted by `api_exported_ops = 65` plus the count constant), and runs the smoke tests on `bitwise_offsm_diff_rocq`.

## 4. Solver Cache and Container Isolation

- Clean offline Rocq build ran in ephemeral `--network=none` container `bitwise-offsm-rocq:local` over writable `/tmp/work` with zero `-v` bind mounts on OneDrive, leaving zero `.lia.cache`, `.nia.cache`, or `.nra.cache` files in any theory tree.
- Differential suite [run_diff.sh](./diff/run_diff.sh) ran offline inside `--network=none` container `framac-analysis:latest` (`Frama-C 34.0~beta`, `gcc`, `clang` + ASan/UBSan).
