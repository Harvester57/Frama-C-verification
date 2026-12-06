# Verification Plan: Bitwise Offsetmap Value and Domain (`bitwise-offsm-verified`)

Formal verification of Frama-C `34.0~beta` (`Selenium`) Eva `-eva-domains bitwise` (`plugins/eva/src/values/offsm_value.ml` and `plugins/eva/src/domains/offsm_domain.ml`) on Track B (Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 + OCaml 5.5.2 + Zarith 1.14).

## Architecture and Module Decomposition

- [BitwiseTypes.v](../bitwise-offsm-verified/rocq/BitwiseTypes.v) (`301` LoC, `8` theorems, `12` lemmas): parameterizes `offsm_or_top` (`O offsetmap | Top`) over explicit bit-width and endianness (`le : bool`), with bit-vector and byte-list concretization (`gamma_offsm_val`, `cw_of_Z_endian`, `cw_of_bytes`) and initialization/escaping flags (`Top V_Or_Uninitialized.top`).
- [OffsmValue.v](../bitwise-offsm-verified/rocq/OffsmValue.v) (`2,513` LoC, `38` theorems, `31` lemmas): proves `wf` and soundness for `ov_default`, `ov_inject`, `ov_basic_{copy,paste,find,add}`, `ov_read_bit`, `ov_explode`, `ov_bitwise_{and,or,xor}`, `ov_bnot`, `ov_shift`, `ov_cast` (LE and BE), lattice operations (`is_included`, `join`, `widen`, `narrow`), forward/backward unary/binary/cast operators, reduced-product strengthening (`ov_strengthen_v`, `ov_reduced_{unop,binop,cast}`), IEEE-754 float32/64 bit-pattern conversions, and `_upstream` models.
- [OffsmDomain.v](../bitwise-offsm-verified/rocq/OffsmDomain.v) (`1,328` LoC, `39` theorems, `20` lemmas): proves `wf` and soundness for the `ModelVerified` `Lmap`-backed memory domain with `default_contents = Top V_Or_Uninitialized.top`, including `bw_{bottom,top,empty,join,widen,is_included,narrow,kill,store,assign,find_loc,extract_lval,extract_expr,assume,filter_base,remove_variables,enter_scope,leave_scope,start_call,finalize_call}` and `_upstream` crash/soundness models.
- [BitwiseOffsmApi.v](../bitwise-offsm-verified/rocq/BitwiseOffsmApi.v) (`290` LoC, `15` theorems): non-dependent OCaml extraction facade (`BitwiseOffsm_core`) exporting `63` audited operations (`api_exported_ops = 63`).
- [BitwiseCompCertBridge.v](../bitwise-offsm-verified/rocq/BitwiseCompCertBridge.v) (`535` LoC, `15` theorems, `5` lemmas): direct semantics bridge against upstream `coq-compcert.3.18` (`Integers`, `Floats`, `Values`, `Memdata`, `Memory`, `Ctypes`, `Cop`, `ClightBigstep`) for LE/BE casts, bitwise operations, shifts, IEEE-754 `+0.0`/`-0.0`/`qNaN` bit-punning, `Mem.store`/`Mem.load`, and `ClightBigstep.exec_stmt` (`Sassign`).
- [NegativeWitnesses.v](../bitwise-offsm-verified/rocq/NegativeWitnesses.v) (`309` LoC, `18` theorems, `1` lemma): `9` closed/verified `refute_buggy_*` and `fixed_*_satisfies_spec` theorem pairs covering every confirmed upstream defect (#35-#41, #17) and `_Bool` cast truncation guard.
- [Extract.v](../bitwise-offsm-verified/rocq/Extract.v) (`345` LoC): `Print Assumptions` check for all `133` `Theorem`s plus extraction onto [zarith_shim.ml](../bitwise-offsm-verified/rocq/zarith_shim.ml) producing [bitwise_offsm_rocq.ml](../bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq.ml) and [bitwise_offsm_rocq.mli](../bitwise-offsm-verified/rocq/extracted/bitwise_offsm_rocq.mli).

## Composition and Verification Gates

- Composes read-only on `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, and `ModelVerified`.
- Executed cleanly offline via [verify.sh](../bitwise-offsm-verified/rocq/verify.sh) into [rocq_report.json](../bitwise-offsm-verified/rocq/rocq_report.json) and via [run_diff.sh](../bitwise-offsm-verified/diff/run_diff.sh) into [diff_report.json](../bitwise-offsm-verified/diff/diff_report.json).
- Host checks enforced by [test_bitwise_offsm_verified.py](../bitwise-offsm-verified/tests/test_bitwise_offsm_verified.py), `ruff`, and `mypy`.
