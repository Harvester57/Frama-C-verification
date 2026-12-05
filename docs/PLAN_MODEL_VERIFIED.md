# Architecture & Verification Plan: Formally Verified `Model_core` (`model-verified/`)

> **Status: COMPLETED (Shipped in [`../model-verified/`](../model-verified/README.md))**
>
> Every phase below has been implemented, formally proved, audited, and validated offline against live Frama-C `34.0~beta` (`Frama_c_kernel`: `Memory_zone`, `Locations`, `Addresses.Bits`, `Lmap_bitwise`, `Cvalue.Model`) and a four-way `gcc`/`clang` C99 multi-object oracle. See [`../model-verified/README.md`](../model-verified/README.md) and [`../model-verified/TCB_AUDIT.md`](../model-verified/TCB_AUDIT.md) for the authoritative shipped report.

---

## 0. Shipped Outcome Summary

`Model_core` is step 3 of the initiative: Frama-C `34.0~beta`'s whole-program abstract memory layer (`Memory_zone` / `Locations.Zone`, `Locations` + `Addresses.Bits`, `Lmap_bitwise`, generic `Lmap` and `Cvalue.Model`), composed on the verified sibling theories `IvalVerified` ([`../ival-verified/README.md`](../ival-verified/README.md)), `FvalVerified` ([`../fval-verified/README.md`](../fval-verified/README.md)), `OffsetmapVerified` ([`../offsetmap-verified/README.md`](../offsetmap-verified/README.md)) and `CvalueVerified` ([`../cvalue-verified/README.md`](../cvalue-verified/README.md)) on the unified Track B stack of [`../AGENTS.md`](../AGENTS.md), and bridged to upstream CompCert `3.18` multi-block `Mem.mem`.

| Dimension | Shipped Result ([`../model-verified/rocq/rocq_report.json`](../model-verified/rocq/rocq_report.json) & [`../model-verified/diff/diff_report.json`](../model-verified/diff/diff_report.json)) |
| :--- | :--- |
| **Prover & CompCert Stack** | **Rocq `9.2.0` + Flocq `4.2.2` + direct upstream `coq-compcert.3.18`** (`compcert.common.{Memory,Memdata,Values}`, `compcert.lib.Integers`), **0 manual mirrors**, Dockerfile layers before `LABEL` byte-identical to [`../cvalue-verified/docker/Dockerfile.rocq`](../cvalue-verified/docker/Dockerfile.rocq) |
| **Exported `MODEL_CORE` API** | **116 operations** (`Memory_zone`: 23, `Addresses.Bits` / `Locations`: 29, `Lmap_bitwise`: 35, `Lmap` / `Cvalue.Model`: 29) |
| **Formal Proofs** | **695 proved statements** (`327` Theorems + `368` Lemmas, `11,766` Rocq LoC across `9` `.v` files), clean offline multi-theory dune build in `47.974s`, **`0` `Admitted`** |
| **`Print Assumptions` Audit** | **`327/327` audited**: `320` `Closed under the global context` (including `31/31` `NegativeWitnesses` theorems) + `7` `Stdlib.Reals`-only `Mem.load` corollaries (4 standard axioms), **`0` custom axioms**, `unexpected_axioms: []` |
| **CompCert `3.18` Bridge** | `28` theorems + `26` lemmas over `Mem.alloc`, `Mem.free`, `Mem.load`, `Mem.loadbytes`, `Mem.perm`, `Mem.range_perm`, `Mem.store`, `Mem.storebytes`, `Mem.valid_access` (big- and little-endian) |
| **Extracted OCaml 5.5.2** | `5,373` LoC `.ml` + `1,374` LoC `.mli`; `0` `Obj.magic`, `0` `assert false`, `0` `==`, `0` mutable refs; only shim is the byte-identical `zarith_shim.ml` (`121` LoC, `23` referenced symbols, no float shim) |
| **Live Frama-C `34.0~beta` Defects Refuted** | **11 confirmed defects** (6 soundness, 1 crash, 4 precision) refuted in [`../model-verified/rocq/NegativeWitnesses.v`](../model-verified/rocq/NegativeWitnesses.v); 3 design assumptions and 4 precondition assertions catalogued separately; 2 rejected candidates |
| **Live Differential Probe** | **`20,632` `Model_core` cases** across all 116 ops (`9.217s`): `0` verified wf/soundness/crash failures; on its `20,148` comparable cases live Frama-C has `60` soundness failures, `4` crashes and `43` design-assumption divergences, all attributed |
| **4-Way C99 `gcc`/`clang` Oracle** | **`55,230` C99 multi-object records** across 10 tags, byte-identical across `gcc -O2/-O0` and `clang -O2/-O0`; **`220,920` checks**, `0` `Model_core` failures (`0.822s`); Frama-C `489` `alias_check` failures |

---

## 1. Architecture (`model-verified/`)

### 1.1 Frozen design decisions (Phase 0)

1. **Stack and staging.** [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) differs from the `CvalueVerified` image only in its `LABEL`. The theory `ModelVerified` declares `(theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified)` and is built in an isolated staging workspace with unmodified copies of the four sibling theories.
2. **Stored values.** `OffsetmapVerified.offsetmap` is fixed over the scalar `V_Or_Uninitialized` lattice, so `Model_core` stores those offsetmaps directly: `Cvalue.Model` is verified over pointer-free contents (documented deviation from full `Cvalue.V`). This keeps the extraction float-free.
3. **Concrete semantics.** `cstate = { cs_live; cs_mem }` and one concretization `gamma_model` through `find_or_default`: invalid bases carry no memory, static bases are always live, a live base is described by its bound or default offsetmap (`Cvalue.Default_offsetmap`), a dead allocated base is unconstrained.
4. **Shared library in `ModelTypes.v`.** Strictly sorted association maps with specification lemmas, `wf`/`gamma` for zones, bit addresses and locations, and the `Lmap_bitwise` lattice records `lat_ops` / `lat_laws`.
5. **Genericity without `Variable`/`Parameter`.** `Lmap_bitwise` takes its semilattice as an explicit record, so extraction yields plain polymorphic OCaml.

### 1.2 Modular proof stack

1. [`../model-verified/rocq/MemoryZone.v`](../model-verified/rocq/MemoryZone.v): base sets and zones (`46` Theorems, `55` Lemmas).
2. [`../model-verified/rocq/LocationsSpec.v`](../model-verified/rocq/LocationsSpec.v): bit/byte addresses, validity offsets, locations (`51` Theorems, `77` Lemmas).
3. [`../model-verified/rocq/LmapBitwise.v`](../model-verified/rocq/LmapBitwise.v): bitwise offsetmaps and `Lmap_bitwise` over `lat_ops` (`65` Theorems, `48` Lemmas).
4. [`../model-verified/rocq/LmapModel.v`](../model-verified/rocq/LmapModel.v): `Lmap` / `Cvalue.Model` (`67` Theorems, `92` Lemmas).
5. [`../model-verified/rocq/ModelApi.v`](../model-verified/rocq/ModelApi.v) (`39` Theorems), [`../model-verified/rocq/ModelCompCertBridge.v`](../model-verified/rocq/ModelCompCertBridge.v) (`28` Theorems, `26` Lemmas), [`../model-verified/rocq/NegativeWitnesses.v`](../model-verified/rocq/NegativeWitnesses.v) (`31` Theorems, `27` Lemmas), [`../model-verified/rocq/Extract.v`](../model-verified/rocq/Extract.v).

### 1.3 Defect classification rule

A Frama-C `34.0~beta` finding is a live defect only if it reproduces through the public API on inputs that satisfy the documented preconditions and violates a property that does not depend on the `gamma` choice (a crash, a lattice law, a written value missing from a later `find`, or a lost reachable state). Divergences that stem from documented design assumptions and documented precondition assertions are reported in separate classes, and candidates that turn out to follow the documented semantics are kept as rejected candidates.

---

## 2. Phased Execution (Swarm Topology Actually Used)

| Phase | Worker | Files |
| :--- | :--- | :--- |
| 0 | coordinator | `docker/Dockerfile.rocq`, `rocq/dune`, `rocq/dune-project`, `rocq/ModelTypes.v`, `rocq/zarith_shim.ml` |
| 1 | `zone-loc-prover` | `rocq/MemoryZone.v`, `rocq/LocationsSpec.v` |
| 1 | `lmap-model-prover` | `rocq/LmapModel.v` |
| 1 | `lmap-bitwise-prover` | `rocq/LmapBitwise.v` |
| 1 | `oracle-builder` | `diff/c99_model_oracle.c` |
| 2 | `compcert-prover` | `rocq/ModelCompCertBridge.v`, `rocq/ModelApi.v`, `rocq/Extract.v` |
| 2 | `diff-hunter` | `diff/diff_probe.ml`, `diff/run_diff.sh` |
| 3 | `witness-prover` | `rocq/NegativeWitnesses.v`, `rocq/verify.sh`, `rocq/rocq_report.json` |
| 3 | `qa-auditor` | `tests/test_model_verified.py`, `README.md`, `TCB_AUDIT.md`, this plan, root `README.md`, `pyproject.toml` |

1. **Phase 0 (coordinator):** froze the stack, the types and concretizations in `ModelTypes.v`, and the shim.
2. **Phase 1 (four parallel workers, disjoint files):** zones and locations; `Lmap` / `Cvalue.Model`; `Lmap_bitwise`; the C99 multi-object oracle (`1,262` LoC, `55,230` records, four-way bit-exact). **Gate 1:** offline Rocq build of Phase 1 plus four-way oracle agreement.
3. **Phase 2 (two parallel workers):** the CompCert `3.18` bridge, the 116-operation API and the extraction driver; the live differential probe (`3,246` LoC) and its runner. **Gate 2:** full offline build and extraction, live differential probe, defect catalog.
4. **Phase 3 (two parallel workers):** negative witnesses for the 11 confirmed defects, the six-gate [`../model-verified/rocq/verify.sh`](../model-verified/rocq/verify.sh) and its report; the host and offline Docker test suite [`../model-verified/tests/test_model_verified.py`](../model-verified/tests/test_model_verified.py), domain documentation, this plan and the root integration. **Final gate:** all host gates across the six domains and the offline Docker integration suite.

### 2.1 Confirmed Frama-C `34.0~beta` defects (refuted in `NegativeWitnesses.v`)

- **Soundness (6):** `bug_lmap_add_binding_exact_multibase` (`lmap.ml:131-166`), `bug_locations_overlaps_partial_prefix` (`addresses.ml:292`), `bug_lmap_merge_into_top` (`lmap.ml:703-705`), `bug_lmap_paste_size0_garbled_dst` (`lmap.ml:496-506`), `bug_lmap_bitwise_is_included_fast_path` (`lmap_bitwise.ml:323-331`), `bug_lmap_bitwise_add_binding_loc_exact_imprecise` (`lmap_bitwise.ml:269-277`).
- **Crash (1):** `bug_base_offset_for_validity_bitfield_false` (`base.ml:358` -> `int_val.ml:77`).
- **Precision (4):** `bug_memory_zone_of_bases_extra_bit` (`memory_zone.ml:72`), `bug_lmap_bitwise_bottom_top_zone` (`lmap_bitwise.ml:289`, `:265`), `bug_lmap_paste_all_invalid_unchanged` (`lmap.ml:468-494`), `bug_lmap_write_empty_base` (`lmap.ml:131-166`).
- **Not counted as defects:** design assumptions `design_cvalue_missing_var_is_bottom`, `design_lmap_narrow_allocated_bottom`, `design_bits_to_bytes_under_unaligned` (plus the rejected `design_lmap_bitwise_map_unbound`); preconditions `precond_lmap_widen_not_included`, `precond_cvalue_reduce_imprecise_loc`, `precond_lmap_bitwise_invalid_base`, `precond_lmap_replace_base_size_mismatch`; rejected candidate `cand_lmap_bitwise_exact_weak_base`. Details: [`../model-verified/README.md`](../model-verified/README.md).

---

## 3. Deviations from the Original Plan

1. **Split `lmap` role.** The plan named a single `lmap-prover` owning `LmapBitwise.v` and `LmapModel.v`; it ran as two parallel workers, `lmap-bitwise-prover` (`LmapBitwise.v`) and `lmap-model-prover` (`LmapModel.v`), with disjoint files and no cross-dependency (both build on `ModelTypes.v` only).
2. **Commit trailer.** Commits carry an Opus `Co-Authored-By` trailer instead of the trailer named in the swarm brief.
3. **Pointer-free contents.** As frozen in Phase 0, `Cvalue.Model` is verified over the scalar `V_Or_Uninitialized` offsetmaps of `OffsetmapVerified`, not over full `Cvalue.V` contents.
4. **Not modelled:** `Bits.convert_absolute_addresses` / `remove_absolute_addresses`, alignment, and `Base.final_empty_struct` (see the limitations in [`../model-verified/README.md`](../model-verified/README.md)).
