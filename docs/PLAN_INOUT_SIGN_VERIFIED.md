# Plan: `InoutSign_core` (inout-sign-verified)

**Status: COMPLETED** (branch `claude/inout-sign-verified`).

## Goal

Close out the remaining sequential built-in Eva domains of Frama-C `34.0~beta` and their shared simple-domain infrastructure with a formally verified stage, as for the other stages of this repository:

- `domains/inout_domain.ml` (`-eva-domains inout`);
- `domains/sign_domain.ml` with `values/sign_value.ml` and `kernel_base/services/abstract_interp/sign_val.ml` (`-eva-domains sign`);
- `domains/simple_memory.ml` and `domains/simpler_domains.ml`;
- `domains/hcexprs.ml`, shared by `Equality`, `Symbolic_locs` and `Octagons`.

## Architecture (Track B)

| Module | Content |
| :--- | :--- |
| [`../inout-sign-verified/rocq/SignValue.v`](../inout-sign-verified/rocq/SignValue.v) | Sign lattice, forward and backward transfer functions, casts and wrapping, reduced product with the Cvalue `Ival` |
| [`../inout-sign-verified/rocq/SimpleMemory.v`](../inout-sign-verified/rocq/SimpleMemory.v) | Generic memory functor over a leaf lattice, instantiated with signs |
| [`../inout-sign-verified/rocq/InoutDomain.v`](../inout-sign-verified/rocq/InoutDomain.v) | Inout states on `ModelVerified.MemoryZone`, concrete access traces |
| [`../inout-sign-verified/rocq/HcexprsSpec.v`](../inout-sign-verified/rocq/HcexprsSpec.v) | Expression equality, hash-consing, dependency frame, replacement |
| [`../inout-sign-verified/rocq/InoutSignApi.v`](../inout-sign-verified/rocq/InoutSignApi.v) | Extracted API |
| [`../inout-sign-verified/rocq/InoutSignCompCertBridge.v`](../inout-sign-verified/rocq/InoutSignCompCertBridge.v) | CompCert `3.18` bridge (`Integers`, `Values`, `Memory`, `Ctypes`, `Cop`, `Clight`, `ClightBigstep`) |
| [`../inout-sign-verified/rocq/NegativeWitnesses.v`](../inout-sign-verified/rocq/NegativeWitnesses.v) | Refutations of the upstream models, proofs of the fixed ones |
| [`../inout-sign-verified/rocq/Extract.v`](../inout-sign-verified/rocq/Extract.v) | Assumption audit and extraction |

The theory `InoutSignVerified` composes read-only over `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified ModelVerified`. Every `.v` file stays below `1,500` lines.

## Steps

1. Read the upstream sources in `framac-analysis:latest` and probe the domains live. Done: four live defects, see below.
2. Signs: lattice and transfer functions with their soundness on `Z`; reduced product with `Ival`. Done (`47` theorems).
3. Simple_memory: generic memory and its sign instance. Done (`32` theorems).
4. Inout: lattice and transfer functions against access traces, fixed calls and entry state. Done (`30` theorems).
5. Hcexprs: equality, hash-consing, frame, replacement. Done (`13` theorems).
6. CompCert bridge. Done (`35` theorems).
7. Negative witnesses, API and extraction. Done (`17` + `5` theorems, `86` API values).
8. Six-gate [`../inout-sign-verified/rocq/verify.sh`](../inout-sign-verified/rocq/verify.sh). Done: passed, `179`/`179` theorems audited, `0` `Admitted`, `0` custom axioms, byte-identical extraction.
9. Five-part differential suite [`../inout-sign-verified/diff/run_diff.sh`](../inout-sign-verified/diff/run_diff.sh). Done: passed.
10. GitHub issues for every confirmed live defect, README, TCB audit, host tests. Done.

## Live Defects

| Witness | Issue |
| :--- | :--- |
| `bug_inout_call_args` | [#114](https://github.com/Harvester57/Frama-C-verification/issues/114) |
| `bug_inout_recursive_copies` | [#115](https://github.com/Harvester57/Frama-C-verification/issues/115) |
| `bug_inout_entry_initializers` | [#116](https://github.com/Harvester57/Frama-C-verification/issues/116) |
| `bug_hcexprs_signed_zero` | [#117](https://github.com/Harvester57/Frama-C-verification/issues/117) |

Probed without a live defect: the sign transfer functions (exhaustively equal to the verified model, Part D), two's-complement wrapping, casts and backward reductions; `Simple_memory` strong and weak updates, type and size mismatches, `memcpy`, `Frama_C_make_unknown`, byte writes, Mem_exec and recursion; `Make_Memory.remove` on a top location (no live location reached it: kept as the design witness `design_sm_remove_top`).

## Exit Gates

- [`../inout-sign-verified/rocq/rocq_report.json`](../inout-sign-verified/rocq/rocq_report.json): `status` `passed`, `6` gates.
- [`../inout-sign-verified/diff/diff_report.json`](../inout-sign-verified/diff/diff_report.json): `status` `passed`.
- [`../inout-sign-verified/tests/test_inout_sign_verified.py`](../inout-sign-verified/tests/test_inout_sign_verified.py): `pytest`, `ruff check`, `ruff format --check`, `mypy`.
