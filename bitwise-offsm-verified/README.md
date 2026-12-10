# bitwise-offsm-verified

Formally verified Rocq 9.2 specification, extracted OCaml core (`BitwiseOffsm_core`), direct upstream CompCert `3.18` bridge, and 5-part differential test suite for Frama-C `34.0~beta` Eva `-eva-domains bitwise` (`offsm_value.ml` + `offsm_domain.ml`).

For the full stage plan see [PLAN_BITWISE_OFFSM_VERIFIED.md](../docs/PLAN_BITWISE_OFFSM_VERIFIED.md), and for the trusted computing base audit see [TCB_AUDIT.md](./TCB_AUDIT.md).

## Proof and Extraction Summary ([rocq_report.json](./rocq/rocq_report.json))

- **Stack**: Track B (`The Rocq Prover, version 9.2`, `OCaml 5.5.2`, `Flocq 4.2.2`, `coq-compcert 3.18`, `Zarith 1.14`), Dockerfile pre-`LABEL` layers identical to sibling [Dockerfile.rocq](../model-verified/docker/Dockerfile.rocq).
- **Sibling composition (read-only)**: `HptmapVerified`, `IvalVerified`, `FvalVerified`, `OffsetmapVerified`, `CvalueVerified`, `ModelVerified`.
- **Proved statements**: `246` (`167` `Theorem`s, `79` `Lemma`s, including `19` theorems in [BitwiseCexp.v](./rocq/BitwiseCexp.v) backing the shrunk `verified_bitwise.ml` adapter: `1,050 -> 462` LoC) across `7,920` Rocq LoC, `0` `Admitted`.
- **Assumptions audit (`167/167` checked)**: `153` strictly `Closed under the global context`, `13` `Stdlib.Reals`-only (float bit-punning and `FvalVerified`/`CvalueVerified`/`Cop.sem_cast`/`BitwiseCexp` interop), `1` `Stdlib.Reals` + CompCert `Events` parameters (`BitwiseCompCertBridge.bridge_clight_bitwise_and_assign_sound`), `0` unexpected axioms.
- **Exported OCaml API**: `63` `api_*` operations plus `BitwiseCexp.bw_cexp_*` / `bw_cmp_*` / `bw_hash_*` and parametric `HptmapVerified` hash-consing combinators (`bw_*_hc`, `pt_*`, `ps_*`) extracted to [bitwise_offsm_rocq.ml](./rocq/extracted/bitwise_offsm_rocq.ml) and [bitwise_offsm_rocq.mli](./rocq/extracted/bitwise_offsm_rocq.mli) with `0` `Obj.magic`, `0` `assert false`, `0` `==`, and `0` mutable refs.

## Differential Verification Summary ([diff_report.json](./diff/diff_report.json))

Executed offline inside `framac-analysis:latest` (`Frama-C 34.0~beta`) via [run_diff.sh](./diff/run_diff.sh):

- **Part A (C99 oracle, [c99_bitwise_offsm_oracle.c](./diff/c99_bitwise_offsm_oracle.c))**: `74` records compiled 4 ways (`gcc`/`clang`, `-O2`/`-O0`, `-std=c99 -Wall -Wextra -Werror`) plus Clang ASan+UBSan byte-identical; `279/279` Rocq replay checks passed (`0` failures).
- **Part B (Live Eva vs control, LE & BE)**: `60/60` checks each (`0` misses) across `-eva-domains bitwise` and `cvalue` control on `x86_64` (LE) and `ppc_32` (BE).
- **Part C (Seeded C99 snippets)**: `160` snippets (`0` UB-dropped under Clang ASan+UBSan), `7,680/7,680` checks each (`0` misses) across LE and BE with and without `-eva-domains bitwise`.
- **Part D (Direct OCaml sweeps + live defects)**: `50` direct sweeps against `Eva__Offsm_value.{cast,Offsm}` and `Eva__Offsm_domain.D` (`0` crashes) plus `8/8` live defect reproducers confirmed (#35-#41 and #17).
- **Part E (Extracted core)**: `63/63` exported `api_*` ops exercised, `1,280/1,280` randomized concrete LE/BE soundness checks passed (`0` failures), and `9/9` [NegativeWitnesses.v](./rocq/NegativeWitnesses.v) defect/fix pairs confirmed.

## Confirmed Defects Refuted and Fixed

| Witness ID | Diff ID | GitHub Issue | Class | Summary |
| --- | --- | --- | --- | --- |
| `bug_offsm_merge_list_negative_rem` | `offsm_merge_list_negative_rem` | #35 | Soundness | Normalize split offsetmap slice remainders modulo `s2` |
| `bug_offsm_read_bit_uninit_to_zero` | `offsm_read_bit_uninit_to_zero` | #36 | Soundness | Preserve uninitialized/escaping flags as `BitZeroOne` in `read_bit` |
| `bug_offsm_cast_signed_uninit_botvalue` | `offsm_cast_signed_uninit_botvalue` | #37 | Soundness | Signed cast over indeterminate sign bit yields initialized `Top`, not `VBot` |
| `bug_offsm_bnot_float_crash` | `offsm_bnot_float_crash` | #38 | Crash | Total bit-level `BNot` without crashing on float slices |
| `bug_offsm_merge_list_size_mismatch_crash` | `offsm_merge_list_size_mismatch_crash` | #39 | Crash | Explicit `None` on width mismatch instead of `assert false` |
| `bug_offsm_domain_store_top_size_crash` | `offsm_domain_store_top_size_crash` | #40 | Crash | Safe `STop` fallback in `bw_store` instead of `assert false` |
| `bug_offsm_shift_cast_no_strengthen` | `offsm_shift_cast_no_strengthen` | #41 | Precision | Call `ov_strengthen_v` after `Shiftlt`/`Shiftrt` and `forward_cast` |
| `bug_offsm_domain_store_size0_garbled_dst` | `offsm_domain_store_size0_garbled_dst` | #17 | Soundness | Zero-bit paste through garbled destination leaves state unchanged |
| `bug_offsm_bool_cast_truncation` | `bug_offsm_bool_cast_truncation` | - | Design guard | `_Bool` conversion tests zero vs nonzero (`c99_bool_val`), distinct from bit truncation |

## Running Verification

```powershell
pytest bitwise-offsm-verified/tests/test_bitwise_offsm_verified.py
```

Offline Docker reproduction uses [verify.sh](./rocq/verify.sh) inside `bitwise-offsm-rocq:local` and [run_diff.sh](./diff/run_diff.sh) inside `framac-analysis:latest` (see [test_bitwise_offsm_verified.py](./tests/test_bitwise_offsm_verified.py) for the staged `--network=none` container protocol).
