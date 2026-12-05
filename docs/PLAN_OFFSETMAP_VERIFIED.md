# Architecture & Verification Plan: Formally Verified `Offsetmap_core` (`offsetmap-verified/`)

> **Status: COMPLETED (Shipped in [`../offsetmap-verified/`](../offsetmap-verified/README.md))**
>
> All milestones below have been implemented, formally proved, audited, and validated offline against live Frama-C `34.0~beta` and four-way `gcc`/`clang` C99 byte-memory oracles. See [`../offsetmap-verified/README.md`](../offsetmap-verified/README.md) and [`../offsetmap-verified/TCB_AUDIT.md`](../offsetmap-verified/TCB_AUDIT.md) for the authoritative shipped report.
>
> **Next domain in the verification roadmap:** [`./PLAN_CVALUE_VERIFIED.md`](./PLAN_CVALUE_VERIFIED.md) (`Cvalue_core`: unified `Ival` + `Addresses.Bytes` + `Cvalue.V` + `Cvalue_forward`/`Cvalue_backward` + `Offsetmap_core` composition).

---

## 0. Shipped Outcome vs. Original Blueprint

During implementation, the stack was upgraded from the original Rocq `9.3.0` + manual CompCert `3.17` mirror draft to the repository's unified **Track B stack (`rocq-core.9.2.0` + `coq-compcert.3.18` direct upstream imports, zero manual mirrors)** specified in [`../AGENTS.md`](../AGENTS.md), and differential fuzzing uncovered a **4th live Frama-C `34.0~beta` soundness bug** (`bug_update_itv_isotropic`):

| Dimension | Original Blueprint Target | Actual Shipped Result ([`../offsetmap-verified/rocq/rocq_report.json`](../offsetmap-verified/rocq/rocq_report.json) & [`../offsetmap-verified/diff/diff_report.json`](../offsetmap-verified/diff/diff_report.json)) |
| :--- | :--- | :--- |
| **Prover & CompCert Stack** | Rocq `9.3.0` + manual CompCert `3.17` mirror (`CompCertMemSpec.v`) | **Rocq `9.2.0` + direct upstream `coq-compcert.3.18`** (`compcert.common.{Memdata,Memory,Values}`, `compcert.lib.Integers`), **0 manual mirrors** |
| **Exported `OFFSETMAP_CORE` API** | ~40 operations | **66 operations** (`Int_Intervals`: 15, `Tr_offset`: 3, `V_Or_Uninitialized`: 23, `Offsetmap`: 25) across both LE and BE |
| **Formal Proofs** | Zero `Admitted`, zero custom axioms | **471 proved statements** (`181` Theorems + `290` Lemmas, `13,147` Rocq LoC across `13` `.v` files), clean offline dune build in `31.837s` |
| **`Print Assumptions` Audit** | 100% discrete closed | **`174/181` `Closed under the global context`** (`155/155` core + negative witnesses + `19` discrete CompCert bridge theorems) + **`7` `Stdlib.Reals`-only** (upstream CompCert `Mem.load`/`decode_val` float branches), `0` custom axioms |
| **Extracted OCaml 5.5.2** | Pure OCaml + `zarith_shim.ml` | `2,460` LoC `.ml` + `469` LoC `.mli`; `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs; `zarith_shim.ml` (`121` LoC, `23` symbols) |
| **Live Frama-C `34.0~beta` Bugs Refuted** | 3 pre-identified defects | **4 confirmed live defects** refuted in [`../offsetmap-verified/rocq/NegativeWitnesses.v`](../offsetmap-verified/rocq/NegativeWitnesses.v) (`bug_paste_slice_bottom`, `bug_update_under_overlap`, `bug_v_or_uninit_widen`, and newly discovered `bug_update_itv_isotropic`) |
| **Live Differential Probe** | 0 verified failures | **`11,534` cases** across all 66 ops (`0.213s`): `0` verified wf/soundness/crash failures; Frama-C `34.0~beta` exhibits `220` soundness failures and `9` fatal crashes |
| **4-Way C99 `gcc`/`clang` Oracle** | Bit-exact agreement, 0 failures | **`7,671` C99 byte-memory records** bit-identical across `gcc -O2/-O0` and `clang -O2/-O0`; **`37,948` checks**, `0` failures (`0.156s`) |

---

## 1. Strategy Decision: Why Rocq `9.2` + Upstream CompCert `3.18` (No Cameleer Track A)

Followed the **`Fval_core` (Track B only)** strategy rather than the dual-track `Ival_core` (Cameleer + Rocq) strategy:

- **Empirical precedent ([`../ival-verified/COMPARISON.md`](../ival-verified/COMPARISON.md)):** On integer congruence intervals, Cameleer + Why3 was 22x slower (`638.0s` vs. `29.0s`) and required `18` mathematical axioms, while Rocq `9.2.0` proved all `127` top-level theorems (including `59` upstream CompCert `3.18` bridge theorems) with `0` axioms.
- **Structural fit:** `Offsetmap` requires induction over sorted contiguous slice lists, universally quantified bit-address concretization (`forall p, lo <= p <= hi -> ...`), modular periodic alignment (`(p - rem) mod modu`), multi-slice bit extraction/stitching, and functorial abstraction over `OFFSETMAP_VALUE`. First-order SMT (Why3/Alt-Ergo/CVC5) is a poor fit for inductive memory-slice reasoning, whereas Rocq `9.2.0` proves all `155` core and negative-witness theorems constructively with **0 axioms** (`Closed under the global context`).
- **Toolchain reuse:** Uses the unified Track B Docker base (`rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, OCaml `5.5.2`, Zarith `1.14` in [`../offsetmap-verified/docker/Dockerfile.rocq`](../offsetmap-verified/docker/Dockerfile.rocq)) and audited [`../offsetmap-verified/rocq/zarith_shim.ml`](../offsetmap-verified/rocq/zarith_shim.ml).

---

## 2. Shipped Architecture (`offsetmap-verified/`)

### 2.1 Four Cleanly Layered Components

1. **`Int_Intervals` ([`../offsetmap-verified/rocq/IntIntervals.v`](../offsetmap-verified/rocq/IntIntervals.v)):**
   - Canonical coalesced bit-interval sets (`IItvBot | IItvTop | IItvList (list (Z * Z))`) with 15 exported operations (`bottom`, `top`, `is_top`, `is_bottom`, `mem`, `inject_bounds`, `inject_list`, `is_included`, `intersects`, `join`, `narrow`, `diff`, `project_singleton`, `from_ival_size`, `from_ival_size_under`), proved well-formed, sound, and finite-complete.
2. **`Tr_offset` ([`../offsetmap-verified/rocq/TrOffset.v`](../offsetmap-verified/rocq/TrOffset.v)):**
   - `base_validity` (`VInvalid | VEmpty | VKnown | VUnknown | VVariable`), `tr_offset` (`TrInvalid | TrSet | TrInterval | TrOverlap`), and 3 exported operations (`is_weak_validity`, `size_from_validity`, `trim_by_validity`) with exact valid-access coverage and validity-bounds preservation proofs.
3. **Bit Model & `V_Or_Uninitialized` ([`../offsetmap-verified/rocq/BitVal.v`](../offsetmap-verified/rocq/BitVal.v), [`../offsetmap-verified/rocq/VOrUninit.v`](../offsetmap-verified/rocq/VOrUninit.v)):**
   - Concrete bit model (`CB_bit bool | CB_uninit | CB_esc`), endianness-parameterized `Z.testbit` encoding, and 23 exported `V_Or_Uninitialized` operations over `{ v_init; v_esc }` + scalar congruence intervals (`VBot | VZero | VInt | VTop`), including fixed flag-preserving `widen`, `narrow_reinterpret`, and determinateness reductions.
4. **Periodic Bit-Level `Offsetmap` ([`OffsetmapSpec.v`](../offsetmap-verified/rocq/OffsetmapSpec.v), [`OffsetmapLattice.v`](../offsetmap-verified/rocq/OffsetmapLattice.v), [`OffsetmapRead.v`](../offsetmap-verified/rocq/OffsetmapRead.v), [`OffsetmapWrite.v`](../offsetmap-verified/rocq/OffsetmapWrite.v), [`OffsetmapSlice.v`](../offsetmap-verified/rocq/OffsetmapSlice.v), [`OffsetmapApi.v`](../offsetmap-verified/rocq/OffsetmapApi.v)):**
   - Canonical contiguous periodic slice lists parameterized by `little_endian : bool`, exporting 25 `Offsetmap` operations covering constructors/shape, lattice (`is_included`, `join`, `narrow`, `narrow_reinterpret`, `widen`, `map_on_values`), reads (`find`, `find_single`, `find_imprecise`, `find_imprecise_everywhere`), writes (`add`, `update`, `update_under`, `update_imprecise_everywhere`), and slices (`copy_slice`, `paste_slice`).

### 2.2 Direct Upstream CompCert `3.18` `Memdata` & `Memory` Bridge

Implemented directly in [`../offsetmap-verified/rocq/OffsetmapCompCertBridge.v`](../offsetmap-verified/rocq/OffsetmapCompCertBridge.v) (`26` theorems + `41` lemmas, zero manual mirrors) importing `compcert.common.{Memdata,Memory,Values}` and `compcert.lib.Integers`:
- `Mem.alloc`, `Mem.store` -> `om_update` (strong and weak, LE and BE), `Mem.loadbytes` / `Mem.load` -> `om_find`, `Mem.loadbytes` + `Mem.storebytes` -> `om_copy_slice` + `om_paste_slice`, and `Undef`/`Fragment` propagation across all 7 chunks (`Mbool`, `Mint8signed/unsigned`, `Mint16signed/unsigned`, `Mint32`, `Mint64`).

### 2.3 Four Live Frama-C `34.0~beta` Defects Formally Refuted & Fixed

All four live defects are proved in [`../offsetmap-verified/rocq/NegativeWitnesses.v`](../offsetmap-verified/rocq/NegativeWitnesses.v) (zero axioms) and reproduced live in [`../offsetmap-verified/diff/diff_probe.ml`](../offsetmap-verified/diff/diff_probe.ml):
1. **`bug_paste_slice_bottom`** (`offsetmap.ml:2022-2023` & `2019`): unhandled `Error_Bottom` crash on `Ival.bottom` + `Base.Invalid`/`size = 0` inconsistency.
2. **`bug_update_under_overlap`** (`offsetmap.ml:1795, 1878-1889`): over-approximates with `Top_int` on `Tr_offset.Overlap` instead of leaving `dst` unchanged.
3. **`bug_v_or_uninit_widen`** (`cvalue.ml:714-715`): drops `t1`'s `uninitialized`/`escaping` flags in `V_Or_Uninitialized.widen`.
4. **`bug_update_itv_isotropic`** (`offsetmap.ml:1666, 1683`): newly discovered off-by-one + weak isotropic shortcut that drops mixed concrete bit patterns (e.g., `0xF0` in LE / `0x0F` in BE) on partial overwrites.
