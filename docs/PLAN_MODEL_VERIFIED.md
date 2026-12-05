# Architecture & Verification Plan: Formally Verified `Model_core` (`model-verified/`)

> **Status: IN PROGRESS (Phase 0 frozen).**

Step 3 of the initiative: Frama-C `34.0~beta`'s whole-program abstract memory layer (`Memory_zone` / `Locations.Zone`, `Locations` + `Addresses.Bits`, `Lmap_bitwise`, generic `Lmap`, and `Cvalue.Model`), composed on top of the verified sibling theories `IvalVerified`, `FvalVerified`, `OffsetmapVerified` and `CvalueVerified` and bridged to upstream CompCert `3.18` multi-block `Mem.mem`.

---

## 1. Frozen design decisions (Phase 0)

1. **Stack and staging.** Unified Track B stack from [`../AGENTS.md`](../AGENTS.md). [`../model-verified/docker/Dockerfile.rocq`](../model-verified/docker/Dockerfile.rocq) is byte-identical to [`../cvalue-verified/docker/Dockerfile.rocq`](../cvalue-verified/docker/Dockerfile.rocq) except for the `LABEL` (all `RUN` layers are cache hits). The theory `ModelVerified` declares `(theories Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified)` and is built in an isolated staging workspace together with unmodified copies of the four sibling theories (no proof duplication, no edits to sibling `.v` files).
2. **Stored values.** `OffsetmapVerified.offsetmap` is fixed over the scalar `V_Or_Uninitialized` lattice (`VBot | VZero | VInt | VTop` plus `init`/`esc` flags). `Model_core` therefore stores those offsetmaps directly: `Cvalue.Model` is verified over pointer-free contents. `CvalueVerified` contributes the base identifiers, base sets, origins and the sorted-key invariant (`CvalTypes`). This keeps the extracted code float-free, so the only extraction shim is the byte-identical `zarith_shim.ml` from [`../fval-verified/rocq/`](../fval-verified/README.md). This is a documented deviation from "full `Cvalue.V` contents".
3. **Concrete semantics.** A concrete state is `cstate = { cs_live : base_id -> bool; cs_mem : base_id -> BitVal.mem }`. One concretization (`gamma_model`) is used everywhere and goes through `find_or_default`: invalid bases carry no memory; static bases (every valid base that is not dynamically allocated) are always live; a live base is described by its bound or default offsetmap (`Cvalue.Default_offsetmap`: variables uninitialized, allocated/`NULL`/absolute bases bottom); a dead allocated base is unconstrained.
4. **Shared library in `ModelTypes.v`.** Polymorphic strictly sorted association maps (`am_find`, `am_add`, `am_remove`, `am_filter_map`, `am_merge` with left/right/both decisions, `am_forall2`) with their specification lemmas; `wf`/`gamma` for zones, bit addresses and locations; the `Lmap_bitwise` lattice record (`lat_ops`) with its law record (`lat_laws`).
5. **Genericity without `Variable`/`Parameter`.** `Lmap_bitwise` takes its semilattice as an explicit `lat_ops V` record, so extraction yields plain polymorphic OCaml.

## 2. File ownership and phases

| Phase | Owner | Files |
| :--- | :--- | :--- |
| 0 | coordinator | `docker/Dockerfile.rocq`, `rocq/dune`, `rocq/dune-project`, `rocq/ModelTypes.v`, `rocq/zarith_shim.ml` |
| 1 | `zone-loc-prover` | `rocq/MemoryZone.v`, `rocq/LocationsSpec.v` |
| 1 | `lmap-prover` | `rocq/LmapBitwise.v`, `rocq/LmapModel.v` |
| 1 | `oracle-builder` | `diff/c99_model_oracle.c` |
| 2 | `compcert-prover` | `rocq/ModelCompCertBridge.v`, `rocq/ModelApi.v`, `rocq/Extract.v` |
| 2 | `diff-hunter` | `diff/diff_probe.ml`, `diff/run_diff.sh` |
| 3 | `witness-prover` | `rocq/NegativeWitnesses.v`, `rocq/verify.sh`, `rocq/rocq_report.json` |
| 3 | `qa-auditor` | `tests/test_model_verified.py`, `README.md`, `TCB_AUDIT.md`, this plan, root `README.md`, `pyproject.toml` |

Merge gates (coordinator): Gate 1 = offline Rocq build of Phase 1 + four-way C99 oracle agreement; Gate 2 = full offline build and extraction + live differential probe + defect catalog; final = all host gates across the six domains and the offline Docker integration suite.

## 3. Defect classification rule

A Frama-C `34.0~beta` finding is reported as a live defect only if it reproduces through the public API on inputs that satisfy the documented preconditions, and it violates a property that does not depend on the `gamma` choice above (a crash, a lattice law such as `is_included a (join a b) = false`, or a written value missing from a later `find`). Divergences that stem from documented design assumptions (for example the treatment of unbound bases) and documented precondition assertions are reported in separate classes.
