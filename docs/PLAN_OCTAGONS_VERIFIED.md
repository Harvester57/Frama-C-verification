# Architecture & Verification Plan: Formally Verified `Octagons_core` (`octagons-verified/`)

> **Status: COMPLETED (Shipped in [`../octagons-verified/`](../octagons-verified/README.md))**
>
> All milestones below have been implemented, formally proved, audited, and validated offline against live Frama-C `34.0~beta` (`frama-c -eva -eva-domains octagon` + `Frama_c_kernel`) and four-way `gcc`/`clang` C99 relational oracles. See [`../octagons-verified/README.md`](../octagons-verified/README.md) and [`../octagons-verified/TCB_AUDIT.md`](../octagons-verified/TCB_AUDIT.md) for the authoritative shipped report.

---

## 0. Shipped Outcome Summary

`Octagons_core` builds directly on the repository's unified **Track B stack (`rocq-core.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `OCaml 5.5.2`, `zarith.1.14`)** specified in [`../AGENTS.md`](../AGENTS.md), composing `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md)) and `FvalVerified` ([`../fval-verified/README.md`](../fval-verified/README.md)) into a verified relational octagon abstract domain matching Frama-C's `src/plugins/eva/domains/octagons.ml`:

| Dimension | Shipped Result ([`../octagons-verified/rocq/rocq_report.json`](../octagons-verified/rocq/rocq_report.json) & [`../octagons-verified/diff/diff_report.json`](../octagons-verified/diff/diff_report.json)) |
| :--- | :--- |
| **Prover & CompCert Stack** | **Rocq `9.2.0` + Flocq `4.2.2` + direct upstream `coq-compcert.3.18`** (`compcert.lib.{Integers,Floats}`, `compcert.common.Values`), **0 manual mirrors**, Track B Dockerfile layer-cache parity with [`../offsetmap-verified/docker/Dockerfile.rocq`](../offsetmap-verified/docker/Dockerfile.rocq) |
| **Exported `OCTAGONS_CORE` API** | **57 operations** (Canonical pairs & scalar `oct_val`: 15, `diamond`: 11, Octagon state/lattice/invalidation: 19, Forward eval/guards/assignments: 12) |
| **Formal Proofs** | **386 proved statements** (`205` Theorems + `181` Lemmas, `9,498` Rocq LoC across `8` `.v` files), clean offline multi-theory dune build in `82.74s`, **`0` `Admitted`** |
| **`Print Assumptions` Audit** | **`205/205` audited**: `57` `Closed under the global context` (including `8/8` `NegativeWitnesses` theorems) + `148` `Stdlib.Reals`-only (4 standard axioms via Flocq `4.2.2`), **`0` custom axioms** |
| **Extracted OCaml 5.5.2** | `2,576` LoC `.ml` + `655` LoC `.mli`; `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs; byte-identical audited shims (`zarith_shim.ml`, `float_shim.ml`, `float_shim_stubs.c`) matching [`../fval-verified/README.md`](../fval-verified/README.md) |
| **Live Frama-C `34.0~beta` Bugs Refuted** | **3 confirmed live defects** refuted in [`../octagons-verified/rocq/NegativeWitnesses.v`](../octagons-verified/rocq/NegativeWitnesses.v) (`bug_octagon_self_indirect_sub_delta`, `bug_octagon_minuspp_unscaled`, `bug_octagon_eval_ne_missing`) |
| **Live Differential Probe** | **`7,443` cases** across all 57 ops (`0.691s`): `0` verified wf/soundness/crash failures; live Frama-C `34.0~beta` exhibits `2` soundness failures + `1` precision defect (`43/57` ops 100% equal) |
| **4-Way C99 `gcc`/`clang` Oracle** | **`25,254` C99 relational records** across 11 tags bit-identical across `gcc -O2/-O0` and `clang -O2/-O0`; **`34,126` checks**, `0` failures (`0.047s`) |

---

## 1. Architecture (`octagons-verified/`)

### 1.1 Modular Proof Stack

1. **Types & Invariants ([`../octagons-verified/rocq/OctTypes.v`](../octagons-verified/rocq/OctTypes.v)):**
   - Canonical variable pairs (`make_pair`), heterogeneous scalar intervals `oct_val` (`OVInt IvalSpec.t | OVFloat fval64`), two-component `diamond` (`d_add` for `x + y`, `d_sub` for `x - y`), and sparse octagon state `oct_state` tracking pairwise diamonds, per-variable scalar intervals, relation adjacency, and memory-zone dependencies.
2. **Scalar & Diamond Layer ([`../octagons-verified/rocq/OctDiamond.v`](../octagons-verified/rocq/OctDiamond.v)):**
   - Well-formedness and soundness (both integer `gamma_oct_int` and real-valued `gamma_oct`) for all 15 `oct_val` operations and 11 `diamond` operations, including directed-rounding real-sound float addition/subtraction (`fval_add_real`, `fval_sub_real`), real-sound zero-preserving narrowing (`fval_narrow_real`), `diamond_from_intervals`, and `diamond_transitive`.
3. **Sparse Octagon Lattice & Invalidation ([`../octagons-verified/rocq/OctLattice.v`](../octagons-verified/rocq/OctLattice.v)):**
   - Sparse relational insertion with optional transitive saturation (`oct_add_diamond`, `oct_add`), inclusion, join, narrow, widen, and sound dependency-based invalidation (`oct_forget_var`, `oct_kill_zone`, `oct_kill_zones`).
4. **Transfer Functions & Clean API ([`../octagons-verified/rocq/OctTransfer.v`](../octagons-verified/rocq/OctTransfer.v), [`../octagons-verified/rocq/OctApi.v`](../octagons-verified/rocq/OctApi.v)):**
   - Forward arithmetic/comparison evaluation (`oct_eval_add`, `oct_eval_sub`, `oct_eval_cmp` with complete `RLt`/`RLe`/`RGt`/`RGe`/`REq`/`RNe` handling, `oct_infer_var_interval`), backward guards (`oct_assume_rel`, `oct_assume_cmp`, `oct_reduce_from_intervals`), and assignment transfers (`oct_assign_const`, `oct_assign_copy_offset`, `oct_assign_self_shift`, `oct_assign_unknown`, `oct_assign_int_checked`), re-exported over non-dependent types in `OctApi.v`.
5. **Upstream CompCert `3.18` Bridge ([`../octagons-verified/rocq/OctCompCertBridge.v`](../octagons-verified/rocq/OctCompCertBridge.v)):**
   - `50` bridge theorems + `10` lemmas connecting `Octagons_core` directly to upstream `compcert.lib.{Integers,Floats}` and `compcert.common.Values` across 32-bit `Int`, 64-bit `Int64`, IEEE-754 `Float32`/`Float`, and `Values.val` (`Vint`/`Vlong`/`Vsingle`/`Vfloat`) environments.

---

## 2. Phased Execution & Bug-Hunting Outcomes

1. **Phase 1 — C99 Relational Ground-Truth Oracle:** Built [`../octagons-verified/diff/c99_octagons_oracle.c`](../octagons-verified/diff/c99_octagons_oracle.c) (`1,322` LoC, zero-UB pure C99 with custom `i128_t`), producing `25,254` records across 5 categories / 11 tags verified 4-way bit-exact across `gcc` and `clang` (`-O2`/`-O0`).
2. **Phase 2 — Core Formalization & Proofs:** Proved `OctTypes.v`, `OctDiamond.v`, `OctLattice.v`, `OctTransfer.v`, and `OctApi.v` on Track B (`Rocq 9.2.0` + `Flocq 4.2.2`), reusing `IvalVerified` and `FvalVerified` directly.
3. **Phase 3 — Upstream CompCert `3.18` Bridge:** Proved `50` theorems in `OctCompCertBridge.v` with zero manual mirrors and zero custom axioms.
4. **Phase 4 — Live Frama-C `34.0~beta` Differential Bug Hunt:** Built [`../octagons-verified/diff/diff_probe.ml`](../octagons-verified/diff/diff_probe.ml) (`1,945` LoC) testing all 57 operations (`7,443` cases) and all `25,254` C99 oracle records (`34,126` checks, `0` failures), reproducing 3 live Frama-C `34.0~beta` `octagons.ml` defects:
   - `bug_octagon_self_indirect_sub_delta` (`octagons.ml:1745-1755`, soundness): `sub_delta` runs before `Memory_zone.intersects lvalue_deps.data lvalue_deps.indirect`, proving `diff == 1` valid on `a[a[0]] = a[a[0]] + 1` when concrete C99 yields `diff == 2`.
   - `bug_octagon_minuspp_unscaled` (`octagons.ml:446-449`, soundness): `MinusPP` omits scaling by `bytesSizeOf (direct_pointed e1.typ)`, marking reachable `int *` branch `p - q == 1` dead code with `0` alarms.
   - `bug_octagon_eval_ne_missing` (`octagons.ml:520-529`, precision): `evaluate_through_octagons` omits `Ne`, leaving `x != y` unknown when `y = x + 1`.
5. **Phase 5 — Formal Negative Witnesses, Extraction & QA Audit:** Proved all 3 bug refutations and fixed specs axiom-free in [`../octagons-verified/rocq/NegativeWitnesses.v`](../octagons-verified/rocq/NegativeWitnesses.v), automated the 6-step offline audit in [`../octagons-verified/rocq/verify.sh`](../octagons-verified/rocq/verify.sh), and landed the host + offline Docker test suite in [`../octagons-verified/tests/test_octagons_verified.py`](../octagons-verified/tests/test_octagons_verified.py).
