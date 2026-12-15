# Formally Verified `Model_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 Multi-Block `Mem.mem` Bridge + C99 Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** A memory state is bottom, top, or a sorted association list from a base identifier to an offsetmap. A zone maps bases to sets of bit intervals, a location pairs a set of bit addresses with a size, and a second map type, parameterized by a value lattice, maps bases to interval-indexed lists of values.
>
> **Central types:** `model` (inductive type, `3` constructors, [`ModelTypes.v`](./rocq/ModelTypes.v)); `zone` (inductive type, `2` constructors, [`ModelTypes.v`](./rocq/ModelTypes.v)); `location` (record, `2` fields, [`ModelTypes.v`](./rocq/ModelTypes.v)); `lmap_bitwise` (inductive type, `3` constructors, [`ModelTypes.v`](./rocq/ModelTypes.v)).
>
> **Limits of the model:**
>
> - The memory state binds a base to an offsetmap of the offsetmap stage, whose cells hold integer scalars with initialization and escaping flags; pointer and float contents have no constructor. (`model` in [`ModelTypes.v`](./rocq/ModelTypes.v))
> - A base is an integer identifier described by a kind, a validity and a read-only flag taken from an environment function; C types and variable declarations are not part of the description. (`base_info` in [`ModelTypes.v`](./rocq/ModelTypes.v))
> - In the parametric part the map type and the offsetmap type are type parameters, not defined by the model. (`lmap_state` in [`LmapParam.v`](./rocq/LmapParam.v))
> - Concrete memory is one bit-indexed block per base identifier plus a liveness flag per base. (`cstate` in [`ModelTypes.v`](./rocq/ModelTypes.v))
>
> **Operations:** `167` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `28` class A1, `20` class B, `105` class C; `14` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*). Analyses also call `1` function of the extracted module that the `Extraction` command does not name.
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype of Frama-C `34.0~beta`'s whole-program abstract memory layer: `Memory_zone` (`Locations.Zone`), `Addresses.Bits` + `Locations` (including `IExtSet` small sets and dynamic `plevel`), `Lmap_bitwise` (including O(log N) per-base combinators and `Offsetmap.Make_bitwise`), parametric `Lmap.Make_LOffset` and its `Cvalue.Model` instance (**166 exported operations**). It is proved in **Rocq 9.2.0** with **zero `Admitted`** and **zero custom axioms**, composed directly on the sibling theories [`Ival_core`](../ival-verified/README.md), [`Fval_core`](../fval-verified/README.md), [`Offsetmap_core`](../offsetmap-verified/README.md) and [`Cvalue_core`](../cvalue-verified/README.md) (no proof duplication, no edits to sibling `.v` files), bridged to upstream **CompCert `3.18`** multi-block `Mem.mem` (`compcert.common.Memory`, `compcert.common.Memdata`, `compcert.common.Values`, `compcert.lib.Integers`) with zero manual CompCert mirrors, extracted to native **OCaml 5.5.2** with a single audited Zarith shim (byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml)), and validated against live **Frama-C** (the version is `frama_c_version` in [`./diff/diff_report.json`](./diff/diff_report.json)) plus a 4-way C99 `gcc`/`clang` multi-object ground-truth oracle, with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + Flocq 4.2.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`model-rocq:local`; byte-identical `ARG`/`FROM`/`RUN`/`ENV` layers before `LABEL` to [`../cvalue-verified/docker/Dockerfile.rocq`](../cvalue-verified/docker/Dockerfile.rocq), so every layer is a Docker cache hit)
- **Rocq Formalization & Proofs (`14,874` LoC, `12` `.v` files, `808` proved statements = `405` Theorems + `403` Lemmas):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project): theory `ModelVerified` depending on `Stdlib Flocq compcert IvalVerified FvalVerified OffsetmapVerified CvalueVerified`
  - [`./rocq/ModelTypes.v`](./rocq/ModelTypes.v): frozen Phase 0 foundation: base environment (`model_env`, `base_info`, default offsetmaps), concrete state `cstate`, `model`, `zone`, `addr_bits`, `location`, `gamma_model` / `gamma_zone` / `gamma_addr` / `gamma_loc`, sorted association-map combinators (`am_find`, `am_add`, `am_remove`, `am_filter_map`, `am_merge`, `am_forall2`) and the `Lmap_bitwise` lattice records `lat_ops` / `lat_laws` (`930` LoC, `0` Theorems, `43` Lemmas)
  - [`./rocq/MemoryZone.v`](./rocq/MemoryZone.v): `Memory_zone` / `Locations.Zone` and base sets (`1,344` LoC, `46` Theorems, `55` Lemmas)
  - [`./rocq/LocationsSpec.v`](./rocq/LocationsSpec.v): `Addresses.Bits`, `Base` validity offsets and `Locations` (`1,777` LoC, `51` Theorems, `77` Lemmas)
  - [`./rocq/LocationsExt.v`](./rocq/LocationsExt.v): extended `Locations` over `ival_in_ext` (`IExtSet`) and dynamic `plevel` bit-enumeration (`1,015` LoC, `24` Theorems, `30` Lemmas)
  - [`./rocq/LmapBitwise.v`](./rocq/LmapBitwise.v): `Lmap_bitwise.Make_bitwise` and bitwise offsetmaps, generic over `lat_ops`, plus the boolean instance (`1,916` LoC, `65` Theorems, `48` Lemmas)
  - [`./rocq/LmapModel.v`](./rocq/LmapModel.v): generic `Lmap` instantiated as `Cvalue.Model` over `OffsetmapVerified` offsetmaps (`2,447` LoC, `67` Theorems, `92` Lemmas)
  - [`./rocq/LmapParam.v`](./rocq/LmapParam.v): parametric `Lmap.Make_LOffset` O(log N) per-base combinators and `Bottom | Top | Map` wrappers preserving Layer 6 `Hptmap_core_rocq` sharing (`912` LoC, `23` Theorems, `0` Lemmas)
  - [`./rocq/LmapBitwiseExt.v`](./rocq/LmapBitwiseExt.v): O(log N) per-base `Lmap_bitwise` combinators (restoring canonicality when `not default_is_bottom`) and `Offsetmap.Make_bitwise` extensions (`bo_add_binding_ival`, `bo_is_single_interval`, `bo_single_interval_value`, `bo_is_same_value`) (`597` LoC, `16` Theorems, `4` Lemmas)
  - [`./rocq/ModelApi.v`](./rocq/ModelApi.v): the 166-operation non-dependent extraction API, `api_exported_ops := 166`, and `api_*_sound` re-exports (`717` LoC, `44` Theorems, `0` Lemmas)
  - [`./rocq/ModelCompCertBridge.v`](./rocq/ModelCompCertBridge.v): direct upstream CompCert `3.18` multi-block memory bridge (`1,326` LoC, `35` Theorems, `26` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v): formal refutations of confirmed Frama-C `34.0~beta` defects (including parametric `Lmap.paste_offsetmap` `lmap.ml:491`) and fixed-spec theorems (`1,164` LoC, `34` Theorems, `28` Lemmas; all `34` theorems `Closed under the global context`)
  - [`./rocq/Extract.v`](./rocq/Extract.v): `Print Assumptions` on every top-level theorem (`405/405`) and OCaml/Zarith extraction directives (`729` LoC)
- **Audited Shim, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC, byte-identical to [`../fval-verified/rocq/zarith_shim.ml`](../fval-verified/rocq/zarith_shim.ml); no float shim, no C stubs)
  - [`./rocq/extracted/model_core_rocq.ml`](./rocq/extracted/model_core_rocq.ml) (`6,910` LoC), [`./rocq/extracted/model_core_rocq.mli`](./rocq/extracted/model_core_rocq.mli) (`1,787` LoC)
  - [`./rocq/verify.sh`](./rocq/verify.sh) (6 gates), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & C99 Multi-Object Oracle:**
  - [`./diff/c99_model_oracle.c`](./diff/c99_model_oracle.c) (`1,262` LoC), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`3,246` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`81` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_model_verified.py`](./tests/test_model_verified.py)
- **Plan and swarm topology:** [`../docs/PLAN_MODEL_VERIFIED.md`](../docs/PLAN_MODEL_VERIFIED.md)
- **Reference Frama-C Container:** `framac-analysis:latest` for the Docker tests (override via `FRAMAC_IMAGE`); the committed differential report comes from the image recorded in [`../ledger/replay.json`](../ledger/replay.json)

---

## Scope (166 Exported `MODEL_CORE` Operations)

The extracted [`./rocq/extracted/model_core_rocq.ml`](./rocq/extracted/model_core_rocq.ml) exposes 166 `api_*` operations (counted by `api_exported_ops` in [`./rocq/ModelApi.v`](./rocq/ModelApi.v); zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references):

- **`Memory_zone` / `Locations.Zone` (23):** `api_bs_union`, `api_bs_inter`, `api_bs_included`, `api_bs_intersects`, `api_z_bottom`, `api_z_top`, `api_z_is_bottom`, `api_z_is_top`, `api_z_inject`, `api_z_add`, `api_z_find`, `api_z_mem_base`, `api_z_get_bases`, `api_z_of_bases`, `api_z_is_included`, `api_z_join`, `api_z_narrow`, `api_z_diff`, `api_z_intersects`, `api_valid_itvs`, `api_z_valid_intersects`, `api_z_filter_base`, `api_z_link`
- **`Addresses.Bits` / `Base` validity / `Locations` (29):** `api_ab_bottom`, `api_ab_top`, `api_ab_inject`, `api_ab_add`, `api_ab_filter_base`, `api_ab_cardinal_zero_or_one`, `api_ab_map_ival`, `api_ab_of_bytes`, `api_ab_to_bytes`, `api_ab_to_bytes_under`, `api_ab_intersects`, `api_offset_for_validity`, `api_valid_offset`, `api_offset_is_in_validity`, `api_is_valid_offset`, `api_loc_bottom`, `api_loc_top`, `api_loc_make`, `api_loc_addr_bytes`, `api_loc_is_valid`, `api_loc_valid_part`, `api_loc_cardinal_zero_or_one`, `api_loc_valid_cardinal_zero_or_one`, `api_loc_filter_base`, `api_loc_overlaps`, `api_loc_enumerate_bits`, `api_loc_enumerate_bits_under`, `api_loc_enumerate_valid_bits`, `api_loc_enumerate_valid_bits_under`
- **`Lmap_bitwise` (35, polymorphic in the lattice plus the boolean instance):** `api_bo_create`, `api_bo_get`, `api_bo_map`, `api_bo_add`, `api_bo_find_itv`, `api_bo_join_all`, `api_bo_find_iset`, `api_bo_add_iset`, `api_bo_join`, `api_bo_is_included`, `api_bo_is_default`, `api_bo_canon`, `api_lmb_bottom`, `api_lmb_top`, `api_lmb_empty`, `api_lmb_is_bottom`, `api_lmb_is_empty`, `api_lmb_default_bo`, `api_lmb_find_bo`, `api_lmb_get`, `api_zone_memb`, `api_lmb_add_binding`, `api_lmb_find`, `api_lmb_join`, `api_lmb_is_included`, `api_lmb_add_base`, `api_lmb_remove_base`, `api_lmb_filter_base`, `api_lmb_map`, `api_loc_memb`, `api_loc_zone`, `api_loc_is_single`, `api_lmb_loc_exact`, `api_lmb_add_binding_loc`, `api_bool_lat_ops`
- **`Lmap` / `Cvalue.Model` (29):** `api_model_plevel`, `api_vou_make_initialized`, `api_m_bottom`, `api_m_top`, `api_m_empty`, `api_m_is_reachable`, `api_m_is_top`, `api_m_is_empty`, `api_m_find_base`, `api_m_find_base_or_default`, `api_m_join`, `api_m_widen`, `api_m_is_included`, `api_m_narrow`, `api_m_merge`, `api_m_add_base`, `api_m_add_base_value`, `api_m_remove_base`, `api_m_filter_base`, `api_m_remove_variables`, `api_m_replace_base`, `api_m_find_indeterminate`, `api_m_find`, `api_m_add_indeterminate_binding`, `api_m_add_binding`, `api_m_reduce_indeterminate_binding`, `api_m_reduce_previous_binding`, `api_m_copy_offsetmap`, `api_m_paste_offsetmap`
- **Wave 2 `LocationsExt` (`IExtSet` + dynamic `plevel`, 12):** `api_addr_to_ext`, `api_loc_to_ext`, `api_loc_is_valid_ext`, `api_loc_valid_part_ext`, `api_loc_cardinal_zero_or_one_ext`, `api_loc_valid_cardinal_zero_or_one_ext`, `api_loc_filter_base_ext`, `api_loc_overlaps_ext`, `api_loc_enumerate_bits_ext`, `api_loc_enumerate_bits_under_ext`, `api_loc_enumerate_valid_bits_ext`, `api_loc_enumerate_valid_bits_under_ext`
- **Wave 2 Parametric `Lmap.Make_LOffset` O(log N) combinators (22):** `api_lm_is_top`, `api_lm_is_bottom`, `api_lm_is_reachable`, `api_lm_is_empty_map`, `api_lm_join_top_bot`, `api_lm_is_included_top_bot`, `api_lm_narrow_top_bot`, `api_lm_widen_top_bot`, `api_lm_merge_top_bot`, `api_lm_find_base_or_default`, `api_lm_decide_join_base`, `api_lm_decide_is_included_base`, `api_lm_decide_narrow_base`, `api_lm_decide_widen_base`, `api_lm_add_base_step`, `api_lm_remove_base_step`, `api_lm_filter_base_step`, `api_lm_find_step`, `api_lm_copy_offsetmap_step`, `api_lm_add_binding_step`, `api_lm_paste_offsetmap_step`, `api_lm_finalize_binding`
- **Wave 2 `Lmap_bitwise` O(log N) & `Offsetmap.Make_bitwise` extensions (16):** `api_bo_add_binding_ival`, `api_bo_is_single_interval`, `api_bo_single_interval_value`, `api_bo_is_same_value`, `api_lmb_join_base_step`, `api_lmb_is_included_base_step`, `api_lmb_add_binding_base_step`, `api_lmb_find_base_step`, `api_lmb_top_bot_is_bottom`, `api_lmb_top_bot_is_empty`, `api_lmb_top_bot_join`, `api_lmb_top_bot_is_included`, `api_lmb_top_bot_add_base`, `api_lmb_top_bot_remove_base`, `api_lmb_top_bot_filter_base`, `api_lmb_top_bot_map`

Every exported operation has a `wf`-preservation theorem and a soundness theorem stated against the frozen concretizations of [`./rocq/ModelTypes.v`](./rocq/ModelTypes.v) (`gamma_zone`, `gamma_addr`, `gamma_loc`, `gamma_lmb`, `gamma_model`).

---

## Semantics and Design Decisions

1. **Stored values are scalar, pointer-free offsetmaps (deviation).** `OffsetmapVerified.offsetmap` is fixed over the scalar `V_Or_Uninitialized` lattice (`VBot | VZero | VInt | VTop` with `init`/`esc` flags). `Model_core` stores those offsetmaps directly, so `Cvalue.Model` is verified over pointer-free contents, not over full `Cvalue.V` (no garbled mixes or addresses stored in memory). `CvalueVerified` contributes base identifiers, base sets, origins and the sorted-key invariant (`CvalTypes`). The extracted code stays float-free, which is why the only shim is `zarith_shim.ml`.
2. **Concrete state with liveness.** A concrete state is `cstate = { cs_live : base_id -> bool; cs_mem : base_id -> BitVal.mem }`. One concretization, `gamma_model`, is used everywhere: invalid bases carry no memory; static bases (every valid base that is not dynamically allocated) are always live; a live base is described by its bound offsetmap or its default; a dead allocated base is unconstrained. This is what makes `Mem.free` and allocated (possibly dead) bases expressible.
3. **Unbound bases use `Cvalue`'s default offsetmaps.** `find_or_default` reads a missing base as `Cvalue.Default_offsetmap` does: variables are uninitialized, allocated / `NULL` / absolute bases are bottom. Every map operation of [`./rocq/LmapModel.v`](./rocq/LmapModel.v) combines a missing key with this real default (Frama-C's `Cvalue.Model` instead declares `default_contents = Lmap.Bottom` for `join`/`widen`/`narrow`/`is_included`; see `design_cvalue_missing_var_is_bottom` below).
4. **Effective exactness.** `m_add_binding` / `m_add_indeterminate_binding` pass `exact && single_key keys` to the offsetmap update (strong update only when the location targets a single base, see [`./rocq/LmapModel.v`](./rocq/LmapModel.v)), and within that base the sibling `OffsetmapVerified.om_update` (proved sound by `om_update_sound`) is responsible for non-singleton offset sets; `lmb_add_binding_loc` uses `exact && lmb_loc_exact env loc` (single base, single offset, non-weak base). A zero-size write is a no-op. Frama-C's `paste_offsetmap` intersects `exact` with `Locations.cardinal_zero_or_one`, but its `add_binding` and `Lmap_bitwise.add_binding_loc` do not (two confirmed soundness defects below).
5. **`Lmap_bitwise` is generic over `lat_ops`.** The semilattice is an explicit record `lat_ops V` with a law record `lat_laws ops vle` (no `Variable`/`Parameter`/`Context`), so extraction produces plain polymorphic OCaml; `api_bool_lat_ops` provides the boolean instance (with a `default_is_bottom` flag) used by the differential probe. The concretization `gamma_lmb` assigns one lattice value per bit.
6. **Origins** are not part of any concretization; binary zone operations keep the left origin, as `CvalueVerified` does for `Origin.join`.
7. **Total operations.** Where Frama-C asserts a precondition (`Lmap.widen` on non-included arguments, `reduce_*_binding` on imprecise locations, `replace_base` across sizes), the model is total and sound (returns the left state, the unchanged state, or `Top`).

---

## Summary of Verified Results

All metrics below are copied from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`): the proof report inside `model-rocq:local`, the differential report inside the stock Frama-C image recorded for this stage in [`../ledger/replay.json`](../ledger/replay.json):

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `808` proved statements (`405` Theorems + `403` Lemmas) across `14,874` Rocq LoC (`12` `.v` files); isolated multi-theory dune build (`IvalVerified` + `FvalVerified` + `OffsetmapVerified` + `CvalueVerified` + `ModelVerified`) in `61.409s`; **`0` `Admitted`**, **`0` custom axioms** (`405/405` audited: `398` `Closed under the global context` + `7` `Stdlib.Reals`-only `Mem.load` corollaries, `unexpected_axioms: []`) |
| **Upstream CompCert `3.18` Multi-Block Memory Bridge** | PASS | `35` bridge theorems + `26` bridge lemmas in [`./rocq/ModelCompCertBridge.v`](./rocq/ModelCompCertBridge.v) covering `Mem.alloc`, `Mem.free`, `Mem.load`, `Mem.loadbytes`, `Mem.perm`, `Mem.range_perm`, `Mem.store`, `Mem.storebytes`, `Mem.valid_access`, big- and little-endian, `0` manual mirrors, `0` custom axioms |
| **Negative Witnesses** | PASS | `12/12` negative witnesses `refuted` in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`34` Theorems + `28` Lemmas; all `34` theorems `Closed under the global context`) |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/model_core_rocq.ml` (`6,910` LoC) + `.mli` (`1,787` LoC); **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; compiles against the byte-identical `zarith_shim.ml` (`ocaml_compile_ok: true`, `signature_check_ok: true`) |
| **Differential Probe vs. Live Frama-C** | PASS | Frama-C `35.0~~dev`; `166` ops, `36,640` `Model_core` cases (`seed=42`, `random_cases=150`): **`Model_core` has `0` wf, `0` soundness, `0` crashes, `0` design-assumption divergences**; Frama-C runs `31,447` cases and every one of its failures is attributed to a catalogued entry (`framac_unexplained_samples: []`) |
| **C99 `gcc`/`clang` Multi-Object Oracle** | PASS | `55,230` concrete records agree bit-for-bit across `gcc -O2/-O0` and `clang -O2/-O0`; **`220,920` checks** with **`0` `Model_core` failures** (Frama-C: `489` failures, all `alias_check` overlap answers on the same base and offset) |

---

## Frama-C Findings

[`./diff/diff_report.json`](./diff/diff_report.json) catalogs 18 `known_bugs` entries and 2 `rejected_candidates`. Only the 11 `bug_*` entries (categories `soundness`, `crash`, `precision_defect`) count as defects; each is reproduced live through the public `Frama_c_kernel` API, handled soundly by `Model_core` (`model_core_sound: true`, `reproduced_and_fixed: true`), and refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`negative_witnesses` in [`./rocq/rocq_report.json`](./rocq/rocq_report.json)). Source paths are relative to the Frama-C tree (`src/kernel/services/abstract_interp/`). Upstream packaging of these findings follows the routing rule in [`../AGENTS.md`](../AGENTS.md).

The random sweep of the differential probe attributes each Frama-C failure it meets to one of these entries; the count per entry is `framac_failure_attribution` in [`./diff/diff_report.json`](./diff/diff_report.json). A count is per operation case, so one stock call can be counted under several operation names: a write is checked as `api_m_add_indeterminate_binding`, `api_lm_add_binding_step` and `api_lm_finalize_binding`. Writes of `Offsetmap_bitwise` through several offsets with `~exact:true` (`api_bo_add_binding_ival`) are attributed to `bug_lmap_bitwise_add_binding_loc_exact_imprecise`, the caller defect that passes `~exact` unchanged.

### Confirmed defects: soundness (6)

1. **`bug_lmap_add_binding_exact_multibase`** (`lmap.ml:131-166`, `Offsetmap.update` at `:146`; contract `lmap_sig.ml:107-115`). `Cvalue.Model.add_binding ~exact:true` keeps the strong update on an imprecise location (it never intersects `exact` with `Locations.cardinal_zero_or_one`). Witness: state `{g32 = bytes 1,0,0,0; l32 = bytes 1,0,0,0}`; write value 5 at `{g32+0, l32+0}` (8 bits) and read `l32`; write 5 at `g32 + {0, 8}` and read `g32[1]`. Frama-C: `two-base: read l32 = {5} ; two-offset: read g32[1] = {5}`. Model_core: `two-base: read l32 = [1..5],0%1 ; two-offset: read g32[1] = Top`. Theorems: `refute_buggy_lmap_add_binding_exact_multibase`, `fixed_lmap_add_binding_exact_multibase_satisfies_spec`.
2. **`bug_locations_overlaps_partial_prefix`** (`addresses.ml:292` via `locations.ml:275`). `Locations.overlaps ~partial:true` uses a minimal distance of 1 and ignores sizes, so bits `0..7` vs bits `0..15` of the same base (overlapping, not equal) answer `false`. Frama-C: `overlaps ~partial:true (g32,0,8) (g32,0,16) = false`. Model_core: `loc_overlaps true = true`. Theorems: `refute_buggy_locations_overlaps_partial_prefix`, `fixed_locations_overlaps_partial_prefix_satisfies_spec`. The C99 oracle's `alias_check` tag finds `489` Frama-C failures of the same kind.
3. **`bug_lmap_merge_into_top`** (`lmap.ml:703-705`). `Lmap.merge ~into:Top t` returns `t`, dropping every state `Top` described. Witness: `Cvalue.Model.merge ~into:Cvalue.Model.top Cvalue.Model.empty_map`. Frama-C: `merge ~into:Top empty_map is_top=false is_empty_map=true`. Model_core: `merge ~into:MTop (MMap []) = Top`. Theorems: `refute_buggy_lmap_merge_into_top`, `fixed_lmap_merge_into_top_satisfies_spec`.
4. **`bug_lmap_paste_size0_garbled_dst`** (`lmap.ml:496-506`, `find_imprecise` on `validity_from_size 0`). Pasting a 0-bit offsetmap (a `memcpy` of 0 bytes) through a garbled destination `Top({g32, g64})` makes the whole state unreachable. Frama-C: `reachable after paste = false`. Model_core: `unchanged = true`. Theorems: `refute_buggy_lmap_paste_size0_garbled_dst`, `fixed_lmap_paste_size0_garbled_dst_satisfies_spec`.
5. **`bug_lmap_bitwise_is_included_fast_path`** (`lmap_bitwise.ml:323-331`, `decide_fast_inclusion`). With `default_is_bottom = false` the Hptmap fast path answers `true` whenever the left subtree is empty, so bases bound only on the right are never compared with the default. Witness: `Make_bitwise(bool, default true)`: `is_included empty {g32 bits 0..31 = false}` and `is_included {l32 = true} {g32 = false}`. Frama-C: `is_included empty m2 = true ; is_included {l32} m2 = true`. Model_core: `lmb_is_included = false ; false`. Theorems: `refute_buggy_lmap_bitwise_is_included_fast_path`, `fixed_lmap_bitwise_is_included_fast_path_satisfies_spec`.
6. **`bug_lmap_bitwise_add_binding_loc_exact_imprecise`** (`lmap_bitwise.ml:269-277`). `Lmap_bitwise.add_binding_loc ~exact:true` writes strongly through imprecise locations. Witness: from `{g64 bits 0..63 = true; g32 bits 0..31 = true}`, write `false` at (a) `g64` offsets `[0..32]` size 32, (b) `{g32+0, g64+0}` size 8, (c) `g64` offsets `{0, 32}` size 8. Frama-C: `range [0..32]/32: g64 bit0=false ; two-base {g32+0,g64+0}/8: g32 bit0=false g64 bit0=false ; sparse {0,32}/8: g64 bit0=false bit32=false`. Model_core: every listed bit stays `true`. Theorems: `refute_buggy_lmap_bitwise_add_binding_loc_exact_imprecise`, `fixed_lmap_bitwise_add_binding_loc_exact_imprecise_satisfies_spec`.

### Confirmed defects: crash (1)

7. **`bug_base_offset_for_validity_bitfield_false`** (`base.ml:358` -> `int_val.ml:77`). `Locations.valid_part ~bitfield:false` on a base of validity `Known(1,6)` with a 1-bit read: the byte-aligned valid offset set is empty and reducing `[1..6]` to a multiple of 8 trips an assertion. Frama-C: `exception File "src/kernel/services/abstract_interp/int_val.ml", line 77, characters 4-10: Assertion failed` (`Base.valid_offset ~bitfield:false (Read 1)` raises the same). Model_core: `valid_part = ABBot/1`. Theorems: `refute_buggy_base_offset_for_validity_bitfield_false`, `fixed_base_offset_for_validity_bitfield_false_satisfies_spec`.

### Confirmed defects: precision (4)

Frama-C stays sound on these (`framac_sound: true`) but loses information that `Model_core` keeps.

8. **`bug_memory_zone_of_bases_extra_bit`** (`memory_zone.ml:72`). `Memory_zone.of_bases` binds `Int_Intervals.inject_bounds 0 size` (inclusive), one bit past the end of every base. Witness: `of_bases {g32}`. Frama-C: `{b2:[0..32]}`. Model_core: `{b2:[0..31]}`. Theorems: `refute_buggy_memory_zone_of_bases_extra_bit`, `fixed_memory_zone_of_bases_extra_bit_satisfies_spec`. All `162` `api_z_of_bases` cases are `model_core_tighter`.
9. **`bug_lmap_bitwise_bottom_top_zone`** (`lmap_bitwise.ml:289` `find` and `:265` `add_binding`). On the Bottom state, `find` with a Top zone returns `V.top` and `add_binding` returns Top: an unreachable state becomes reachable. Frama-C: `find Bottom Top = true ; add_binding Bottom Top = Top`. Model_core: `find = Bottom ; add_binding = Bottom`. Theorems: `refute_buggy_lmap_bitwise_bottom_top_zone_find`, `refute_buggy_lmap_bitwise_bottom_top_zone_add`, `fixed_lmap_bitwise_bottom_top_zone_find_satisfies_spec`, `fixed_lmap_bitwise_bottom_top_zone_add_satisfies_spec`.
10. **`bug_lmap_paste_all_invalid_unchanged`** (`lmap.ml:468-494`, `had_non_bottom := true` at `:484`). Pasting only at invalid offsets (`g32 + 800` bits) returns the state unchanged, while `add_binding` on the same location returns Bottom. Frama-C: `paste reachable=true equal_input=true ; add_binding reachable=false`. Model_core: `paste = Bottom`. Theorems: `refute_buggy_lmap_paste_all_invalid_unchanged`, `fixed_lmap_paste_all_invalid_unchanged_satisfies_spec`.
11. **`bug_lmap_write_empty_base`** (`lmap.ml:131-166` on an `Empty` base). Writing 8 bits into a base of validity `Empty` has no valid target, so the result must be Bottom. Frama-C: `reachable=true`. Model_core: `result = Bottom`. Theorems: `refute_buggy_lmap_write_empty_base`, `fixed_lmap_write_empty_base_satisfies_spec`.

### Design assumptions (not defects)

- **`design_cvalue_missing_var_is_bottom`** (`cvalue.ml:987`, `Default_offsetmap.default_contents = Lmap.Bottom`). `Cvalue.Model` treats a missing `Var` base as Bottom in `join`/`is_included` although `find_or_default` reads it as uninitialized: joining `{g32=1}` with the empty map reads `g32` as initialized. Frama-C: `read g32 after join = {1} ; is_included empty st0 = true`. Model_core: `read g32 after join = {1}|UNINIT`. Documented in a `cvalue.ml` comment; sound under Eva's usage.
- **`design_lmap_narrow_allocated_bottom`** (`lmap.ml:692-699`, `cvalue.ml:944-947` `NarrowReturnsBottom`). Narrowing two states whose allocated base `heap_strong64` holds `{1}` vs `{2}` returns Bottom although an allocated base may be dead; Eva relies on this to cut paths. Frama-C: `narrow reachable=false`. Model_core: `narrow = {}`. `api_m_narrow` is the only operation with design-assumption divergences (`36`).
- **`design_bits_to_bytes_under_unaligned`** (`addresses.ml:443-445`, `Ival.scale_div_under`). `Bits.to_bytes_under {bit 1}` returns byte `{0}`, which meets Frama-C's own under-approximation contract (`ival.mli:236-241`); the model's contract is stronger (byte `ob` only if bit `8*ob` is in the input). Frama-C: `to_bytes_under {1} = {b2:{0}}`. Model_core: `ab_to_bytes_under {1} = ABBot`.
- **`design_lmap_bitwise_map_unbound`** (rejected candidate, `lmap_bitwise.ml:226`). `Lmap_bitwise.map g` does not apply `g` to unbound bases; this is sound only when `g default <= default`. `Model_core` behaves the same and states the hypothesis in `lmb_map_sound` (both print `find after map = false`).

### Precondition assertions (not defects)

- **`precond_lmap_widen_not_included`** (`lmap.ml:729`): `Lmap.widen` asserts `m1 <= m2`. Frama-C: `exception File "src/kernel/services/abstract_interp/lmap.ml", line 729, characters 31-37: Assertion failed`. Model_core (total): `widen st Bottom = st`.
- **`precond_cvalue_reduce_imprecise_loc`** (`cvalue.ml:1024` and `:1029`): `reduce_{indeterminate,previous}_binding` assert `Locations.cardinal_zero_or_one`. Frama-C: `exception File "src/kernel/services/abstract_interp/cvalue.ml", line 1029, characters 4-10: Assertion failed`. Model_core: `unchanged = true`.
- **`precond_lmap_bitwise_invalid_base`** (`lmap_bitwise.ml:101`, `raise Invalid_base`): once `NULL` is bound explicitly with `add_base`, `join` / `is_included` raise `Invalid_base`. Binding an invalid base is outside the model's contract too (`wf_lmb` requires a valid size). Frama-C: `add_base(NULL) -> exception Frama_c_kernel_base.Lmap_bitwise.Make_bitwise(V).Invalid_base; join(m_null, empty) empty; is_included(empty, m_null) true; find(m_null, NULL zone) Bottom; add_binding(NULL zone) ok, join=empty, is_included=true`. Model_core: `add_binding(NULL zone) = {} ; join = {} ; add_base NULL wf=false`.
- **`precond_lmap_replace_base_size_mismatch`** (`offsetmap.ml:936` via `lmap.ml:645-650`): `replace_base g32 -> g64` (different sizes) trips an assertion in `Offsetmap.merge`; the same-size substitution works. Undocumented precondition. Frama-C: `g32->l32: ok ; g32->g64: exception File "src/kernel/services/abstract_interp/offsetmap.ml", line 936, characters 23-29: Assertion failed`. Model_core: `g32->g64 = Top`.

### Rejected candidate

- **`cand_lmap_bitwise_exact_weak_base`** (`lmap_bitwise.ml:261-266`): an exact `add_binding` of a zone over the weak base `heap_weak32_64` performs a strong update in both implementations, which is the zone semantics (every bit of the zone is written). Both print `{b7=[0..7:false;8..63:true]}`; not a defect.

---

## Precision Comparison vs. Live Frama-C

Measured by [`./diff/run_diff.sh`](./diff/run_diff.sh) (`DIFF_SEED=42`, `DIFF_RANDOM_CASES=150`) against Frama-C `35.0~~dev`. The probe decides soundness from independent concrete semantics (sampled base/bit point sets, concrete multi-base memories, documented contracts) and never calls the extracted code to do so. Frama-C values are converted to congruence intervals (small sets are hulled), and whole states are compared with `Model_core`'s `m_is_included` on the converted Frama-C state.

| Implementation | Ops | Cases | WF Failures | Soundness Failures | Crashes | Design-Assumption Divergences |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Verified `Model_core`** | 166 | 36,640 | **0** | **0** | **0** | **0** |
| **Frama-C `35.0~~dev`** | 162 | 31,447 | 0 | **195** | **4** | 36 |

The Frama-C counts are per operation case: one stock call can be counted under several operation names (see the findings above). Frama-C runs `5,193` fewer cases: 4 operations have no stock counterpart in the probe (`api_addr_to_ext`, `api_loc_to_ext`, `api_lmb_find_bo`, `api_model_plevel`), and others run some cases on `Model_core` only, outside Frama-C's preconditions (for example `api_m_replace_base` across sizes, `api_m_reduce_*_binding` on imprecise locations) or where the probe has no stock call to compare with (for example the per-base decisions of `Lmap` under a default content other than Bottom).

| Comparison on the 31,447 Frama-C cases | Count |
| :--- | ---: |
| Exact equality (`equal`) | 29,946 |
| `Model_core` strictly tighter (`model_core_tighter`) | 402 |
| Frama-C strictly tighter (`framac_tighter`) | 834 |
| Incomparable | 30 |
| Skipped (Frama-C unsound or crashed) | 235 |

- **`116` of the `162` operations with a stock track are equal on every case they run on both sides** (criterion: `equal == framac.total` in `per_op`, counted from [`./diff/diff_report.json`](./diff/diff_report.json)).
- **Where `Model_core` is tighter (`402`):** `api_z_of_bases` (`162`), `api_m_paste_offsetmap` (`44`), `api_lm_paste_offsetmap_step` (`40`), `api_ab_to_bytes_under` (`23`), `api_lm_merge_top_bot` (`22`), `api_lmb_find` (`20`), `api_m_copy_offsetmap` (`15`), `api_z_valid_intersects` (`13`), `api_lmb_top_bot_map` (`13`), `api_lmb_map` (`13`), `api_z_diff` (`9`), `api_loc_is_single` (`7`), `api_m_find_indeterminate` (`3`), `api_m_find` (`3`), `api_loc_zone` (`3`), `api_lmb_add_binding` (`3`), `api_m_replace_base` (`2`), `api_loc_enumerate_bits_ext` (`2`), `api_m_add_indeterminate_binding` (`1`), `api_m_add_binding` (`1`), `api_loc_memb` (`1`), `api_lmb_add_binding_loc` (`1`), `api_lm_finalize_binding` (`1`). The `api_z_of_bases` cases are the extra bit of `bug_memory_zone_of_bases_extra_bit`.
- **Where `Model_core` is LESS precise (`834`):** `api_m_join` (`151`), `api_m_widen` (`138`), `api_m_narrow` (`115`), `api_lm_join_top_bot` (`50`), `api_m_replace_base` (`45`), `api_lm_widen_top_bot` (`45`), `api_ab_to_bytes_under` (`44`), `api_lmb_top_bot_is_empty` (`31`), `api_lmb_is_empty` (`31`), `api_m_add_indeterminate_binding` (`26`), `api_m_add_binding` (`26`), `api_lm_finalize_binding` (`26`), `api_m_paste_offsetmap` (`19`), `api_lmb_add_binding_loc` (`12`), `api_m_copy_offsetmap` (`11`), `api_ab_add` (`11`), `api_ab_intersects` (`10`), `api_m_find_indeterminate` (`9`), `api_m_find` (`9`), `api_loc_valid_part` (`9`), `api_loc_valid_part_ext` (`5`), `api_lm_add_binding_step` (`4`), `api_loc_overlaps_ext` (`2`), `api_loc_overlaps` (`2`), `api_lm_copy_offsetmap_step` (`2`), `api_lmb_add_binding_base_step` (`1`).
- **Incomparable (`30`):** `api_m_widen` (`13`), `api_lm_decide_narrow_base` (`8`), `api_lm_widen_top_bot` (`5`), `api_ab_to_bytes_under` (`2`), `api_m_replace_base` (`1`), `api_m_paste_offsetmap` (`1`).
- Two causes are catalogued: `Model_core` combines a base bound on one side with its real default (an uninitialized variable) where Frama-C uses Bottom (`design_cvalue_missing_var_is_bottom`), which shows on the joins, widenings and narrowings of `Cvalue.Model` and on the wrappers that call them; and `api_ab_to_bytes_under` follows the stronger byte-boundary contract (`design_bits_to_bytes_under_unaligned`). Stored values are congruence intervals without small sets (recorded observation: `join {g32[0]=29} {g32[0]=247}, read g32[0]: model_core=[29..247],0%1 framac={29; 247}`). Up to two samples per operation are in `precision_samples`; no other cause is claimed.

---

## What Frama-C Links and What the Harness Links

The verified fork links `model_core_rocq.ml`, extracted by [`./rocq/Extract.v`](./rocq/Extract.v) from the Frama-C-facing operations called by `base.ml`, `cvalue.ml`, `locations.ml`, `offsetmap.ml`, `lmap.ml`, and `lmap_bitwise.ml`. The differential harness links `model_diff_rocq.ml`, extracted by [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) under the same directives. [`./rocq/verify.sh`](./rocq/verify.sh) verifies that both drivers use identical extraction directives and that every definition block of `model_core_rocq.{ml,mli}` appears in `model_diff_rocq.{ml,mli}` (verbatim or with local binders renamed).

The remaining native paths in the fork's `Model_core` adapters are named limitations dictated by Frama-C's `Hptmap` persistent tree data structures and caching combinators:
- `lmap.ml` (`M.add_binding`, `M.find`, `M.join_widen`, `M.narrow_internal`, `M.is_included`, `M.paste_offsetmap`, `M.copy_offsetmap`, plus the outer `Top`/`Bottom`/`Result_is_top` wrappers in `add_binding` and `paste_offsetmap`): `Hptmap` tree traversals, folds, and persistent-cache combinators surrounding the verified per-base step and decision calls.
- `lmap_bitwise.ml` (`add_binding`, `add_binding_loc`, `find`, `join_on_map`, `is_included_map`): `Hptmap` (`LBase`) and `Memory_zone` folds surrounding the verified per-base `api_lmb_*_base_step` and `api_lmb_loc_exact` calls.
- `offsetmap.ml` (`Make_bitwise.join`, `Make_bitwise.add_binding_intervals`): the equal-argument shortcut in `join` and the `Invalid_range` / `Valid_range None` validity guards before `api_bo_add_iset`.

---

## Reproducible Commands (Windows PowerShell)

All offline Docker runs use `docker create --network=none` + `docker cp` + `docker start -a` + `docker cp` + `docker rm -f` (no `-v` bind mounts under Docker VMM on OneDrive). `verify.sh` needs the four sibling `rocq/` directories next to `model-verified/`.

### 1. Build the Verification Image (One-Time)

```powershell
docker build -f model-verified/docker/Dockerfile.rocq -t model-rocq:local model-verified
```

### 2. Replay the Proofs Offline (multi-theory staging)

```powershell
$stage = Join-Path $env:TEMP "model-stage"
Remove-Item -Recurse -Force $stage -ErrorAction SilentlyContinue
New-Item -ItemType Directory $stage | Out-Null
Copy-Item -Recurse model-verified "$stage/model-verified"
foreach ($d in "ival", "fval", "offsetmap", "cvalue") {
  New-Item -ItemType Directory -Force "$stage/$d-verified" | Out-Null
  Copy-Item -Recurse "$d-verified/rocq" "$stage/$d-verified/rocq"
}
$cid = docker create --network=none --entrypoint bash model-rocq:local -lc `
  "cp -r /tmp/src /tmp/work && cd /tmp/work/model-verified/rocq && bash verify.sh"
try {
  docker cp "$stage/." "${cid}:/tmp/src"
  docker start -a $cid
  # Optional: inspect the regenerated report outside the repository tree.
  # docker cp "${cid}:/tmp/work/model-verified/rocq/rocq_report.json" "$stage/rocq_report.json"
} finally {
  docker rm -f $cid | Out-Null
}
```

### 3. Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest model-verified/tests -n auto
python -m ruff check model-verified/tests
python -m ruff format --check model-verified/tests
python -m mypy model-verified/tests

# Replays rocq/verify.sh in model-rocq:local and diff/run_diff.sh in framac-analysis:latest via docker cp:
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest model-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

---

## Limitations

1. **No pointer contents.** Memory holds scalar `V_Or_Uninitialized` values only; addresses and garbled mixes stored in memory (full `Cvalue.V`) are not modelled.
2. **No absolute-address conversion.** `Bits.convert_absolute_addresses` and `Bits.remove_absolute_addresses` are not modelled; absolute bases are ordinary bases.
3. **No alignment.** Accesses are characterized by bit offsets and sizes; alignment constraints of the C front-end are not part of the model.
4. **`Base.final_empty_struct` is not modelled** (no C types). For zero-size accesses, possibly-valid offsets use `max + 1` and surely-valid offsets use `max`, which over-approximates both Frama-C cases.
5. **Probe sampling limits.** Soundness is checked on sampled point sets over a fixed window of bases and offsets; Frama-C values are hulled into congruence intervals before comparison; a weak base is modelled by one concrete block; writes to read-only bases have no concrete counterpart.
6. **Not integrated into Frama-C.** As for the other domains, the extracted module is exercised in isolation and through the differential plugin, not wired into `Frama_c_kernel`.

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the axiom audit, the symbol-by-symbol Zarith shim review, extraction hygiene, and the C99 oracle audit.
