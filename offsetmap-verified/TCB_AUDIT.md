# Trusted Computing Base (TCB) Audit & Precision Report (`Offsetmap_core`)

Independent TCB, extraction, precision, and C99 oracle audit for the formally verified `Offsetmap_core` bit-level periodic memory-slice abstract domain in [`./README.md`](./README.md) (66 exported operations across `Int_Intervals`, `Tr_offset`, `V_Or_Uninitialized`, and `Offsetmap` / `Cvalue.V_Offsetmap`, parameterized over both little-endian and big-endian layouts).

All figures below were independently verified offline (`--network=none`) from clean container executions recorded in [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json).

---

## 1. Rocq 9.2.0 + Upstream CompCert 3.18 Proof & Axiom Boundary

### Toolchain & Proof Inventory

- **Container image:** `offsetmap-rocq:local` ([`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq)) pinning `rocq-core.9.2.0`, `coq-core.9.2.0`, `rocq-stdlib.9.2.0`, `coq-flocq.4.2.2`, `coq-compcert.3.18`, `zarith.1.14`, `OCaml 5.5.2`, `dune`, and `ocamlfind`.
- **Clean build time:** `31.837s` in an isolated temporary dune workspace via [`./rocq/verify.sh`](./rocq/verify.sh) (zero `.lia.cache` / `.nia.cache` / `.nra.cache` files written to the repository tree).
- **Proof holes & custom declarations:** **`0` `Admitted`**, **`0` `Axiom` / `Axioms`**, **`0` `Parameter` / `Parameters`**, **`0` `Conjecture`**, **`0` `Variable`** across all 13 `.v` source files (mechanically enforced in step `[1/6]` of [`./rocq/verify.sh`](./rocq/verify.sh) and in [`./tests/test_offsetmap_verified.py`](./tests/test_offsetmap_verified.py)).

| Rocq Source File | LoC | Theorems | Lemmas | `Print Assumptions` Checked | `Closed under the global context` | `Stdlib.Reals`-Only |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`./rocq/BitVal.v`](./rocq/BitVal.v) | 529 | 0 | 40 | *(bit/word library)* | — | — |
| [`./rocq/IntIntervals.v`](./rocq/IntIntervals.v) | 995 | 23 | 34 | 23 | 23 | 0 |
| [`./rocq/TrOffset.v`](./rocq/TrOffset.v) | 317 | 9 | 2 | 9 | 9 | 0 |
| [`./rocq/VOrUninit.v`](./rocq/VOrUninit.v) | 2,603 | 48 | 47 | 48 | 48 | 0 |
| [`./rocq/OffsetmapSpec.v`](./rocq/OffsetmapSpec.v) | 866 | 13 | 32 | 13 | 13 | 0 |
| [`./rocq/OffsetmapLattice.v`](./rocq/OffsetmapLattice.v) | 2,562 | 20 | 40 | 20 | 20 | 0 |
| [`./rocq/OffsetmapRead.v`](./rocq/OffsetmapRead.v) | 918 | 10 | 25 | 10 | 10 | 0 |
| [`./rocq/OffsetmapWrite.v`](./rocq/OffsetmapWrite.v) | 1,274 | 14 | 18 | 14 | 14 | 0 |
| [`./rocq/OffsetmapSlice.v`](./rocq/OffsetmapSlice.v) | 636 | 6 | 11 | 6 | 6 | 0 |
| [`./rocq/OffsetmapApi.v`](./rocq/OffsetmapApi.v) | 200 | 3 | 0 | 3 | 3 | 0 |
| [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) | 475 | 9 | 0 | 9 | 9 | 0 |
| [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v) | 1,373 | 26 | 41 | 26 | 19 | 7 |
| [`./rocq/Extract.v`](./rocq/Extract.v) | 399 | 0 | 0 | *(driver)* | — | — |
| **Total** | **13,147** | **181** | **290** | **181** | **174** | **7** |

### Exact `Print Assumptions` Audit (181 Top-Level Theorems — 0 Custom Axioms)

[`./rocq/Extract.v`](./rocq/Extract.v) executes `Print Assumptions` on all `181` top-level theorems across all `11` theorem-bearing modules, and step `[3/6]` of [`./rocq/verify.sh`](./rocq/verify.sh) mechanically verifies a strict partition (`zero_custom_axioms: true`, `zero_axioms_core: true`, `unexpected_axioms: []`):

1. **174 Completely Axiom-Free Theorems (`Closed under the global context`):**
   - **100% (`155/155`) of core and negative-witness theorems:**
     - [`./rocq/IntIntervals.v`](./rocq/IntIntervals.v) (`23` closed): wf, soundness, and finite completeness (`_iff` / `_finite_iff`) across all 15 interval-set operations.
     - [`./rocq/TrOffset.v`](./rocq/TrOffset.v) (`9` closed): `size_from_validity` and `trim_by_validity` wf, soundness, bounds preservation, and non-overlap completeness.
     - [`./rocq/VOrUninit.v`](./rocq/VOrUninit.v) (`48` closed): wf and bit/word/conflated soundness across constructors, `vou_topify`, `vou_anisotropic_cast`, `vou_extract_bits`, `vou_shift_bits`, `vou_merge_distinct_bits`, lattice ops, `vou_narrow_reinterpret`, fixed `vou_widen` (`vou_join_incl_widen`), and determinateness reductions.
     - [`./rocq/OffsetmapSpec.v`](./rocq/OffsetmapSpec.v) (`13` closed): wf, size, and concrete memory soundness for constructors and shape predicates.
     - [`./rocq/OffsetmapLattice.v`](./rocq/OffsetmapLattice.v) (`20` closed): `om_is_included`, `om_join`, `om_widen` (`om_join_incl_widen`), `om_narrow`, `om_narrow_reinterpret`, and `om_map_on_values`.
     - [`./rocq/OffsetmapRead.v`](./rocq/OffsetmapRead.v) (`10` closed): `om_find_imprecise_everywhere`, `om_find_imprecise`, `om_find_single`, and `om_find` (`conflate_bottom` true/false).
     - [`./rocq/OffsetmapWrite.v`](./rocq/OffsetmapWrite.v) (`14` closed): `om_add` (exact, weak aligned, weak isotropic topifying), `om_update`, `om_update_under` (`om_update_under_overlap_unchanged`, `om_update_under_sound_exact`), and `om_update_imprecise_everywhere`.
     - [`./rocq/OffsetmapSlice.v`](./rocq/OffsetmapSlice.v) (`6` closed): `om_copy_slice` and `om_paste_slice` (`om_paste_slice_bottom`, `om_paste_slice_invalid`, wf, soundness).
     - [`./rocq/OffsetmapApi.v`](./rocq/OffsetmapApi.v) (`3` closed): end-to-end API wrappers `api_om_find_sound`, `api_om_update_sound`, and `api_om_copy_paste_sound`.
     - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (`9` closed): formal refutations of all 4 live Frama-C `34.0~beta` bugs plus 4 matching fixed-implementation spec theorems.
   - **19 discrete upstream CompCert `3.18` bridge theorems** in [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v): `compcert_empty_contents_sound`, `compcert_alloc_block_sound`, `compcert_storebytes_endian_sound` (LE & BE), `compcert_mem_store_int_sound`, `compcert_mem_store_int64_sound`, `compcert_mem_store_other_block_sound`, `c99_store_{bool,int8,int16,int32,int64}_sound`, `compcert_loadbytes_endian_sound` (LE & BE), `compcert_mem_loadbytes_decode_int_sound`, `compcert_memcpy_endian_sound` (LE & BE), `compcert_mem_memcpy_sound`, `compcert_undef_loadbytes_sound`, `compcert_fragment_loadbytes_sound`, `compcert_undef_preserved_memcpy_sound`, and `compcert_undef_preserved_join_sound`.
2. **7 Upstream CompCert `Mem.load` Theorems (`Stdlib.Reals`-Only, `unexpected_axioms: []`):**
   - `c99_load_bool_sound`, `c99_load_int8unsigned_sound`, `c99_load_int8signed_sound`, `c99_load_int16unsigned_sound`, `c99_load_int16signed_sound`, `c99_load_int32_sound`, and `c99_load_int64_sound` in [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v).
   - These 7 theorems invoke upstream CompCert `3.18`'s `Mem.load` -> `Memdata.decode_val`, whose `Mfloat32`/`Mfloat64` match arms reference Flocq's `Float32.of_bits`/`Float.of_bits` and therefore pull in only the 4 standard `Stdlib.Reals` axioms (`sig_forall_dec`, `sig_not_dec`, `classic`, `functional_extensionality_dep`). The integer `Mem.loadbytes` + `Memdata.decode_int` counterpart (`compcert_mem_loadbytes_decode_int_sound`) is completely axiom-free (`Closed under the global context`).

### Direct Upstream CompCert 3.18 `Memdata` & `Memory` C99 Semantics Bridge

- **Zero manual CompCert mirrors:** [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v) (`1,373` LoC, `26` Theorems, `41` Lemmas) imports upstream `coq-compcert.3.18` directly (`compcert.common.Memdata`, `compcert.common.Memory`, `compcert.common.Values`, `compcert.common.AST`, `compcert.lib.Integers`, `compcert.lib.Maps`, `compcert.x86_64.Archi`).
- **Bit-to-byte abstraction homomorphism (`mem_of_contents` / `gamma_om_mem`):** Maps a real CompCert block contents map `ZMap.t memval` (and `PMap.get b (Mem.mem_contents M)` on a live `Mem.mem`) bit-by-bit to `BitVal.mem`: `Byte b` -> `CB_bit (Z.testbit (Byte.unsigned b) bit)`, `Undef` -> `CB_uninit`, `Fragment _ _ _` -> `CB_esc`, parameterized over both little-endian (`le = true`) and big-endian (`le = false`) layouts.
- **Concrete bridge coverage (`26` Theorems, `41` Lemmas, `0` custom axioms):**
  - Block allocation: `compcert_alloc_block_sound` (`Mem.alloc`) and `compcert_empty_contents_sound` (LE & BE).
  - Typed stores (`Mem.store` & `Mem.setN` -> `om_update`, strong and weak, LE and BE, plus frame preservation across other blocks): `compcert_storebytes_endian_sound`, `compcert_mem_store_int_sound`, `compcert_mem_store_int64_sound`, `compcert_mem_store_other_block_sound`, and per-type corollaries `c99_store_{bool,int8,int16,int32,int64}_sound`.
  - Typed loads (`Mem.loadbytes` & `Mem.load` -> `om_find`, aligned, unaligned/cross-slice, periodic, LE and BE): `compcert_loadbytes_endian_sound`, `compcert_mem_loadbytes_decode_int_sound`, and real `Mem.load` corollaries `c99_load_{bool,int8unsigned,int8signed,int16unsigned,int16signed,int32,int64}_sound` (`c99_load_int64_sound` carries the explicit `no_fragments` precondition ruling out CompCert `Many64` opaque spill fragments on 64-bit targets).
  - Block copies & indeterminateness propagation: `compcert_memcpy_endian_sound` (LE & BE), `compcert_mem_memcpy_sound` (`Mem.loadbytes` + `Mem.storebytes` -> `om_copy_slice` + `om_paste_slice`), `compcert_undef_loadbytes_sound`, `compcert_fragment_loadbytes_sound`, `compcert_undef_preserved_memcpy_sound`, and `compcert_undef_preserved_join_sound`.

---

## 2. OCaml Extraction & Shim Audit

### Extracted Code Hygiene ([`./rocq/extracted/offsetmap_core_rocq.ml`](./rocq/extracted/offsetmap_core_rocq.ml))

- **Size:** `2,460` LoC `.ml` + `469` LoC `.mli`.
- **Zero unsafe constructs:** **`0` `Obj.magic`** (`zero_obj_magic: true`), **`0` `assert false`** (`zero_assert_false: true`), **`0` physical equality (`==`)** (`zero_physical_equality: true`), **`0` mutable references (`ref`, `:=`, `mutable`)** (`zero_mutable_refs: true`) — achieved by exporting clean non-dependent types and pruning unreachable Stdlib helpers in [`./rocq/Extract.v`](./rocq/Extract.v).
- **Compile-time signature check:** Compiles cleanly with `ocamlfind ocamlopt -package zarith` on OCaml `5.5.2` and passes the full 66-op `OFFSETMAP_CORE` signature & runtime smoke check in [`./rocq/verify.sh`](./rocq/verify.sh) (`ocaml_compile_ok: true`, `signature_check_ok: true`).

### Symbol-by-Symbol Audit of [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (121 LoC)

Exactly **`23` `Zarith_shim.*` symbols** are referenced in the extracted [`./rocq/extracted/offsetmap_core_rocq.ml`](./rocq/extracted/offsetmap_core_rocq.ml). Unlike `Fval_core`, `Offsetmap_core` requires **no C stubs and no float shim** — `zarith_shim.ml` is the entire hand-written shim layer (all pure, total over `Z.t`, matching Rocq `Stdlib.ZArith.BinInt.Z`):

| Extracted Symbol(s) | Shim Implementation | Rocq Semantics & Edge-Case Audit |
| :--- | :--- | :--- |
| `Zarith_shim.z` | `type z = Z.t` | Unbounded arbitrary-precision Zarith integer (no machine-word overflow). |
| `Zarith_shim.z_zero`, `z_one` | `Z.zero`, `Z.one` | Exact constants `0`, `1`. |
| `Zarith_shim.z_2p`, `z_2p1` | `Z.shift_left p 1`, `Z.add (Z.shift_left p 1) Z.one` | Binary positive constructors `xO` / `xI` for compile-time integer literals. |
| `Zarith_shim.z_pos_case` | `if Z.leq p Z.one then f1 () else let q = Z.shift_right p 1 in if Z.is_odd p then f2p1 q else f2p q` | Exact eliminator for Rocq `positive` (`xI`, `xO`, `xH`); terminates strictly on `p >= 1`. |
| `Zarith_shim.z_case` | `let s = Z.sign x in if s = 0 then f0 () else if s > 0 then fp x else fn (Z.neg x)` | Exact eliminator for Rocq `Z` (`Z0`, `Zpos`, `Zneg`), passing positive magnitude to `fn`. |
| `Zarith_shim.z_add`, `z_sub`, `z_mul` | `Z.add`, `Z.sub`, `Z.mul` | Exact arbitrary-precision addition, subtraction, and multiplication. |
| `Zarith_shim.z_opp`, `z_abs` | `Z.neg`, `Z.abs` | Exact unary negation and absolute value. |
| `Zarith_shim.z_min`, `z_max` | `Z.min`, `Z.max` | Exact total minimum and maximum. |
| `Zarith_shim.z_eqb`, `z_leb`, `z_ltb` | `Z.equal`, `Z.leq`, `Z.lt` | Exact total equality and ordering predicates (`=`, `<=`, `<`). |
| `Zarith_shim.z_pred_double` | `Z.pred (Z.shift_left a 1)` | Matches Rocq `Z.pred_double a = 2*a - 1` (`Pos.pred_double`). |
| `Zarith_shim.z_fdiv` | `if Z.equal b Z.zero then Z.zero else Z.fdiv a b` | Matches Rocq `Z.div` (floor division toward `-infinity`, total with `a / 0 = 0`). |
| `Zarith_shim.z_fmod` | `if Z.equal b Z.zero then a else Z.sub a (Z.mul b (Z.fdiv a b))` | Matches Rocq `Z.modulo` (`a - b * floor(a / b)`, total with `a mod 0 = a`). |
| `Zarith_shim.z_gcd` | `if Z.equal a Z.zero && Z.equal b Z.zero then Z.zero else Z.abs (Z.gcd a b)` | Non-negative `gcd`, total on `(0, 0) -> 0` and negative inputs, matching Rocq `Z.gcd`. |
| `Zarith_shim.z_pow` | `if Z.lt b Z.zero then Z.zero else Z.pow a (Z.to_int b)` | Matches Rocq `Z.pow` (`0` for `b < 0`, `a^b` for `b >= 0`). Only invoked on bounded bit widths in bit-extraction / scalar reinterpretation. |
| `Zarith_shim.z_shiftr` | `Z.shift_right a (Z.to_int b)` for `b > 0` fitting in `int`, `0`/`-1` for huge `b > 0`, `Z.shift_left a (Z.to_int (-b))` for `b < 0` | Matches Rocq `Z.shiftr` (floor arithmetic right shift `floor(a / 2^b)`) without `Z.Overflow` on huge shift counts. |

### TCB Summary & Caveats

The remaining Trusted Computing Base is unusually small:
1. The **Rocq `9.2.0` kernel** + OCaml extraction mechanism + upstream `coq-compcert.3.18` `Memdata`/`Memory` definitions (`0` custom axioms: `174/181` theorems `Closed under the global context`, and `7` `Mem.load` theorems using only the 4 standard `Stdlib.Reals` axioms pulled in by `Memdata.decode_val`'s float branches).
2. The **OCaml `5.5.2` compiler**, **Zarith `1.14` / GMP**, and the audited `121`-LoC [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`23` symbols referenced, zero C stubs, zero unsafe primitives).
3. The independent compiled C99 oracle (Section 4) executes concrete C99 byte-buffer loads, stores, `memset`, `memcpy`, bitfield extraction, and union/struct type punning directly under both `gcc` and `clang` (`-O2` and `-O0`), validating that `Offsetmap_core` matches real x86-64 compiled C99 memory semantics end-to-end.

### Frama-C-Facing Surface and Native Paths

The fork links `offsetmap_core_rocq.ml`, extracted by [`./rocq/Extract.v`](./rocq/Extract.v) from the operations `offsetmap.ml` and `cvalue.ml` call; the differential harness links `offsetmap_diff_rocq.ml`, extracted by [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) under the same directives, and [`./rocq/verify.sh`](./rocq/verify.sh) checks that every definition of the first appears in the second, verbatim or with local binders renamed. The native paths that remain in the fork are named in [`./README.md`](./README.md#what-frama-c-links-and-what-the-harness-links): Frama-C's own tree traversal around the per-node core calls and the plans, the shortcuts taken before calling the core (equal or physically equal arguments, a zero or unknown size), the three cases `trim_plan` answers itself, and the value part of the `V_Or_Uninitialized` operations of `cvalue.ml`. The conversions of `offsetmap.ml` (`Int_Intervals`, `Base.validity`, `Ival`) are property-tested by [`./diff/diff_probe.ml`](./diff/diff_probe.ml).

---

## 3. Precision Comparison vs. Live Frama-C 34.0~beta (66 Operations)

Measured live by [`./diff/run_diff.sh`](./diff/run_diff.sh) running [`./diff/diff_probe.ml`](./diff/diff_probe.ml) inside `framac-analysis:latest` (`Frama-C 34.0~beta`, `OCaml 5.5.2`, `DIFF_SEED=42`, `DIFF_RANDOM_CASES=150`, elapsed `0.213s`, recorded in [`./diff/diff_report.json`](./diff/diff_report.json)):

### Overall Reliability Summary

| Implementation | Ops Tested | Total Cases | WF Failures | Soundness Failures | Crashes |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **Verified `Offsetmap_core` (Rocq)** | 66 | 11,534 | **0** | **0** | **0** |
| **Frama-C `34.0~beta` (live `Frama_c_kernel`)** | 66 | 11,534 | 0 | **220** | **9** |

Every single one of Frama-C `34.0~beta`'s `229` failures (`220` soundness failures + `9` crashes) maps 1-to-1 to the 4 formally refuted bugs (`vou_widen`: `212`, `om_paste_slice`: `9` crashes, `om_add`: `5`, `om_update_under`: `3`).

### Overall Precision Comparison (`Offsetmap_core` vs. Frama-C `34.0~beta`)

| Metric | Count | Share of 11,534 Cases |
| :--- | ---: | ---: |
| **Exact equality (`equal`)** | 10,267 | 89.01% |
| **`Offsetmap_core` strictly tighter (`offsetmap_core_tighter`)** | 356 | 3.09% |
| **Frama-C strictly tighter (`framac_tighter`)** | 545 | 4.73% |
| **Incomparable (`incomparable`)** | 137 | 1.19% |
| **Skipped (Frama-C unsound or crashed)** | 229 | 1.99% |

### Per-Operation Breakdown

- **44 of 66 operations achieve 100.00% exact equality** with live Frama-C `34.0~beta` (`0` wf failures, `0` soundness failures, `0` crashes, `0` precision differences):
  - `Int_Intervals` (`14/15` ops): `itv_bottom` (1), `itv_top` (1), `itv_is_top` (160), `itv_is_bottom` (160), `itv_mem` (160), `itv_project_singleton` (160), `itv_inject_bounds` (151), `itv_inject_list` (151), `itv_is_included` (250), `itv_intersects` (250), `itv_join` (250), `itv_narrow` (250), `itv_from_ival_size` (150), `itv_from_ival_size_under` (150)
  - `Tr_offset` (`1/3` ops): `is_weak_validity` (12)
  - `V_Or_Uninitialized` (`15/23` ops): `vou_bottom` (1), `vou_uninitialized` (1), `vou_zero` (1), `vou_top` (1), `vou_merge_neutral_element` (1), `vou_singleton` (8), `vou_of_ival` (60), `vou_is_bottom` (171), `vou_is_isotropic` (171), `vou_topify` (171), `vou_cardinal_zero_or_one` (171), `vou_reduce_by_initializedness` (342), `vou_reduce_by_danglingness` (342), `vou_remove_indeterminateness` (171), `vou_is_included` (441)
  - `Offsetmap` (`14/25` ops): `om_empty` (1), `om_create` (8), `om_create_isotropic` (5), `om_size` (124), `om_bounds` (124), `om_is_single_interval` (124), `om_single_interval_value` (124), `om_is_same_value` (124), `om_cardinal_zero_or_one` (124), `om_map_on_values` (124), `om_find_imprecise_everywhere` (124), `om_find_imprecise` (123), `om_is_included` (190), `om_copy_slice` (190)
- **22 operations with precision differences or Frama-C failures (all sound on `Offsetmap_core`):**

| Operation | Cases | Equal | `Offsetmap_core` Tighter | Frama-C Tighter | Incomparable | Frama-C Failures (Skipped) | Reason for Difference |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `itv_diff` | 250 | 247 | 3 | 0 | 0 | 0 | `Offsetmap_core` performs exact finite interval subtraction in all cases (`itv_diff_finite_iff`), whereas Frama-C returns `Top` on certain `Top - finite` / boundary cases. |
| `size_from_validity` | 12 | 8 | 4 | 0 | 0 | 0 | On `VUnknown` / `VVariable` validities with non-zero lower offset or zero max allocation, `Offsetmap_core` returns exact `max_hi + 1` / `Bottom` cleanly. |
| `trim_by_validity` | 200 | 183 | 0 | 17 | 0 | 0 | Both are 100% sound; Frama-C retains exact `TrSet` / `TrInterval` on a few larger strided ranges where `Offsetmap_core` conservatively falls back to `TrOverlap`. |
| `vou_anisotropic_cast` | 171 | 162 | 9 | 0 | 0 | 0 | `Offsetmap_core` preserves tight scalar congruence bounds under `anisotropic_cast` where Frama-C widens to `Top_int` on non-standard bit widths. |
| `vou_extract_bits` | 171 | 141 | 0 | 30 | 0 | 0 | Frama-C's `Ival.extract_bits` handles small finite sets element-wise (`Set`), whereas `Offsetmap_core` uses a single congruence interval `VInt` and topifies multi-element bit-slices conservatively. |
| `vou_shift_bits` | 171 | 153 | 0 | 18 | 0 | 0 | Same representation delta (`Ival` finite `Set` vs single congruence interval `VInt`). |
| `vou_join` | 441 | 385 | 0 | 56 | 0 | 0 | Frama-C `Ival` retains small discrete sets (`{a; b}`) without hulling, whereas `VInt` forms the sound congruence-interval hull `[min..max] r%m`. |
| `vou_narrow` | 441 | 437 | 0 | 4 | 0 | 0 | Same finite `Set` vs single congruence-interval representation difference on sparse modular intersections. |
| `vou_narrow_reinterpret` | 441 | 230 | 121 | 90 | 0 | 0 | `Offsetmap_core` tracks exact `w`-bit wrap-around congruence equivalence (`121` tighter on cross-sign/isotropic cases), while Frama-C `Set` representation is tighter on `90` small discrete sets. |
| `vou_widen` | 441 | 186 | 23 | 12 | 8 | **212 unsound** | Frama-C drops `t1`'s `uninit`/`esc` flags on `212` cases (`bug_v_or_uninit_widen`); on sound cases, threshold widening heuristics differ slightly (`23`/`12`/`8`). |
| `vou_merge_distinct_bits` | 882 | 693 | 165 | 24 | 0 | 0 | `Offsetmap_core` preserves exact bit-disjoint scalar sums on `165` cases (especially zero/singleton/conflated combinations), while Frama-C's `Set` merges `24` small discrete sets more tightly. |
| `om_join` | 190 | 113 | 6 | 66 | 5 | 0 | Inherited from `vou_join` (`Set` vs `VInt` hull) and periodic slice alignment coalescing; both are 100% sound. |
| `om_narrow` | 190 | 118 | 9 | 2 | 61 | 0 | When two offsetmaps have misaligned periods on a slice, `Offsetmap_core` and Frama-C pick different valid period alignments (`61` incomparable, both sound). |
| `om_narrow_reinterpret` | 190 | 27 | 0 | 105 | 58 | 0 | Frama-C applies bit-level slice re-alignment and finite `Set` narrowing (`105` tighter), while differing alignment choices yield `58` incomparable sound results. |
| `om_widen` | 190 | 146 | 8 | 31 | 5 | 0 | Driven by `vou_widen` threshold choices and sound flag preservation (`om_join_incl_widen`). |
| `om_find_single` | 190 | 142 | 0 | 48 | 0 | 0 | Inherited from `vou_extract_bits` / `vou_merge_distinct_bits` (`Set` vs congruence interval on cross-slice reads). |
| `om_find` | 190 | 153 | 0 | 37 | 0 | 0 | Inherited from `om_find_single` and `vou_join` over multi-offset reads. |
| `om_add` | 195 | 188 | 0 | 2 | 0 | **5 unsound** | Frama-C fails soundness on `5` weak isotropic partial-overwrite cases (`bug_update_itv_isotropic`), whereas `Offsetmap_core` soundly topifies; `2` sound cases reflect `Set` vs `VInt` hull. |
| `om_update` | 190 | 188 | 0 | 2 | 0 | 0 | `188/190` exact match; `2` cases reflect `Set` vs `VInt` hull on weak multi-offset writes. |
| `om_update_under` | 190 | 186 | 0 | 1 | 0 | **3 unsound** | Frama-C overwrites `dst` with `Top_int` on `3` `TrOverlap` cases (`bug_update_under_overlap`), whereas `Offsetmap_core` leaves `dst` unchanged; `1` case reflects `trim_by_validity` precision. |
| `om_update_imprecise_everywhere` | 190 | 182 | 8 | 0 | 0 | 0 | `Offsetmap_core` returns `Bottom` directly on `VInvalid`/`VEmpty` and preserves tight isotropic values cleanly (`8` tighter). |
| `om_paste_slice` | 190 | 181 | 0 | 0 | 0 | **9 crashes** | **100% identical on all `181` non-crashing cases**; Frama-C crashes with `Error_Bottom` on all `9` `offsets = Ival.bottom` cases (`bug_paste_slice_bottom`), while `Offsetmap_core` returns `Bottom`. |

---

## 4. Real C99 `gcc`/`clang` Byte-Memory Ground-Truth Oracle Audit

[`./diff/c99_mem_oracle.c`](./diff/c99_mem_oracle.c) (`638` LoC) validates `Offsetmap_core` against real compiled C99 byte-level memory execution inside `framac-analysis:latest` (`GCC 14.2.0` and `Clang 19.1.7`):

- **Four-way compiler/optimization cross-check ([`./diff/run_diff.sh`](./diff/run_diff.sh)):**
  - `gcc -std=c99 -O2 -Wall -Wextra -Werror`
  - `gcc -std=c99 -O0 -Wall -Wextra -Werror`
  - `clang -std=c99 -O2 -Wall -Wextra -Werror`
  - `clang -std=c99 -O0 -Wall -Wextra -Werror`
  - All 4 compiled binaries agree **bit-for-bit** (`cmp` exit 0) on **`7,671` concrete C99 byte-memory execution records**.
- **Undefined-behavior hygiene (strictly UB-free by construction):**
  - Every typed load and store across `uint8_t`, `int8_t`, `uint16_t`, `int16_t`, `uint32_t`, `int32_t`, `uint64_t`, and `int64_t` executes via `memcpy` into/out of initialized `uint8_t` byte buffers — avoiding both strict-aliasing violations and misaligned-pointer undefined behavior.
  - All `memcpy` slice operations enforce strictly non-overlapping source and destination ranges (`left half <-> right half` in multi-step sequences; separate `src`/`dst` buffers in `sweep_memcpy`).
  - `touch_buf` reads and writes each byte through `volatile uint8_t` to defeat compile-time constant folding without introducing UB.
- **Concrete coverage (`7,671` records):**
  - `1` `ENDIAN` platform probe record (`le`).
  - `3,480` `STORE_LOAD` records: aligned and unaligned mixed-width stores and overlapping loads across all 8 C99 fixed-width integer types (`u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64`, `i64`).
  - `355` `MEMSET` records: byte-range fills (`0x00`, `0xFF`, patterned bytes) followed by multi-width typed reads.
  - `450` `MEMCPY` records: non-overlapping byte-slice copies between buffers with exact final byte verification.
  - `825` `BITFIELD` records: sub-byte and cross-byte bitfield extractions at arbitrary bit offsets and widths.
  - `400` `PUN` records: C99 union/struct type-punning writes and cross-type reads.
  - `2,160` multi-step sequence records (`120` sequences × `18` lines: `SEQ_BEGIN`, `8` mixed `SEQ_STORE`/`SEQ_MEMSET`/`SEQ_MEMCPY` mutations interleaved with `8` `SEQ_CHECK` typed reads, and `SEQ_END` full buffer hex dump).
- **Verification result ([`./diff/diff_report.json`](./diff/diff_report.json)):**
  - [`./diff/diff_probe.ml`](./diff/diff_probe.ml) replays every concrete C99 record against `Offsetmap_core` on both exact singleton offsetmaps and enclosing abstract offsetmaps (weak-updated / joined intervals): **`37,948` checks in `0.156s`, `0` failures** (`c99_oracle.enabled: true`, `c99_oracle.offsetmap_core_failures: 0`).
