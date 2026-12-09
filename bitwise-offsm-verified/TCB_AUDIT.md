# Trusted Computing Base Audit (`bitwise-offsm-verified`)

This document accounts for every axiom, external parameter, extraction primitive, and verification gate relied upon by [BitwiseOffsmApi.v](./rocq/BitwiseOffsmApi.v) and its extracted OCaml implementation [bitwise_offsm_rocq.ml](./rocq/extracted/bitwise_offsm_rocq.ml).

## 1. Axiom & Assumption Classification ([Extract.v](./rocq/Extract.v), [verify.sh](./rocq/verify.sh))

Gate 3 of [verify.sh](./rocq/verify.sh) verifies dynamically that the `Print Assumptions` list in [Extract.v](./rocq/Extract.v) equals the exact set of `Theorem` declarations across all six Rocq files (`148/148` theorems), with zero custom axioms (`zero_custom_axioms = true` in [rocq_report.json](./rocq/rocq_report.json)):

| Class | Count | Allowed Assumptions | Scope |
| --- | --- | --- | --- |
| Closed under global context | `140` | None | [BitwiseTypes.v](./rocq/BitwiseTypes.v) (`8/8`), [OffsmDomain.v](./rocq/OffsmDomain.v) (`54/54`, including parametric `HptmapVerified` Patricia-tree `bw_*_hc` soundness/wf theorems), integer/lattice/bitwise core of [OffsmValue.v](./rocq/OffsmValue.v) (`35/38`), [BitwiseOffsmApi.v](./rocq/BitwiseOffsmApi.v) (`14/15`), [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) (`17/18`), discrete bridge theorems in [BitwiseCompCertBridge.v](./rocq/BitwiseCompCertBridge.v) (`12/15`) |
| `Stdlib.Reals`-only | `7` | `Classical_Prop.classic`, `ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`, `FunctionalExtensionality.functional_extensionality_dep` | Float32/64 bit-punning and `Cvalue`/`Fval`/`Cop` theorems: `OffsmValue.ov_float32_bits_to_offsm_sound`, `OffsmValue.ov_float64_bits_to_offsm_sound`, `OffsmValue.ov_strengthen_v_sound_int`, `BitwiseOffsmApi.api_ov_strengthen_v_sound_int`, `NegativeWitnesses.fixed_shift_strengthen_satisfies_spec`, `BitwiseCompCertBridge.bridge_sem_cast_i8_i32_unsigned`, `BitwiseCompCertBridge.bridge_float32_qnan_bits_sound` |
| `Stdlib.Reals` + CompCert `Events` | `1` | Above `Stdlib.Reals` axioms plus `Events.external_functions_sem` and `Events.inline_assembly_sem` | `BitwiseCompCertBridge.bridge_clight_bitwise_and_assign_sound` (`ClightBigstep.exec_stmt` quantifies over upstream CompCert external call parameters) |
| Unexpected axioms | `0` | None | Enforced hard failure in Gate 3 of [verify.sh](./rocq/verify.sh) |

All proof files contain `0` `Admitted`, `0` `admit`, `0` custom `Axiom`/`Parameter`/`Variable`/`Hypothesis` declarations, ASCII-only bytes, LF line endings, and zero tabs.

## 2. Upstream CompCert `3.18` Bridge ([BitwiseCompCertBridge.v](./rocq/BitwiseCompCertBridge.v))

- Imports upstream `compcert.lib.{Coqlib,Maps,Integers,Floats,Zbits}`, `compcert.common.{AST,Values,Memdata,Memory,Events,Globalenvs}`, `compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}`, and `compcert.x86.Archi` directly.
- Zero manual CompCert semantics mirrors exist anywhere in [bitwise-offsm-verified](./README.md).
- Covers `15` bridge theorems and `5` helper lemmas across both `big_endian` and `little_endian` layouts, `Mem.empty` / `Mem.store` / `Mem.load`, `Float32` / `Float` bit-punning (`+0.0`, `-0.0`, `qNaN`), and `ClightBigstep.exec_stmt`.

## 3. OCaml Extraction TCB

- **Shim**: [zarith_shim.ml](./rocq/zarith_shim.ml) (`121` LoC) is byte-identical to sibling [fval-verified/rocq/zarith_shim.ml](../fval-verified/rocq/zarith_shim.ml) and maps Rocq `Z`/`positive`/`N` operations onto arbitrary-precision `Zarith.Z`.
- **Extracted OCaml hygiene**: Gate 4 verifies `0` `Obj.magic`, `0` `assert false`, `0` `==`, and `0` mutable references (`ref`, `:=`, `mutable`) across [bitwise_offsm_rocq.ml](./rocq/extracted/bitwise_offsm_rocq.ml) and [bitwise_offsm_rocq.mli](./rocq/extracted/bitwise_offsm_rocq.mli).
- **Signature & count lock**: Gate 5 compiles [zarith_shim.ml](./rocq/zarith_shim.ml) and the extracted code against explicit module type `BITWISE_OFFSM_CORE` (`64` `api_*` declarations matching `api_exported_ops = 63` plus the count constant).

## 4. Solver Cache and Container Isolation

- Clean offline Rocq build ran in ephemeral `--network=none` container `bitwise-offsm-rocq:local` over writable `/tmp/work` with zero `-v` bind mounts on OneDrive, leaving zero `.lia.cache`, `.nia.cache`, or `.nra.cache` files in any theory tree.
- Differential suite [run_diff.sh](./diff/run_diff.sh) ran offline inside `--network=none` container `framac-analysis:latest` (`Frama-C 34.0~beta`, `gcc`, `clang` + ASan/UBSan).
