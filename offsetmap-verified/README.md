# Formally Verified `Offsetmap_core` Prototype (Rocq 9.2 + Upstream CompCert 3.18 Bridge + C99 Byte-Memory Oracle)

<!-- BEGIN GENERATED: scope (python tools/ledger/render_docs.py) -->
> **Scope of the Rocq model.** An offsetmap is a list of contiguous slices over the bit positions of one memory block; a slice has a start bit, an end bit, a period with an alignment, and a stored value made of an integer scalar with an initialized flag and an escaping flag. The stage also models finite unions of bit intervals, base validity with offset trimming, and slice operations parameterized by the stored value type.
>
> **Central types:** `slice` (record, `5` fields, [`OffsetmapSpec.v`](./rocq/OffsetmapSpec.v)); `offsetmap` (definition, [`OffsetmapSpec.v`](./rocq/OffsetmapSpec.v)); `v_or_uninit` (record, `2` fields, [`VOrUninit.v`](./rocq/VOrUninit.v)); `v_scalar` (inductive type, `4` constructors, [`VOrUninit.v`](./rocq/VOrUninit.v)).
>
> **Limits of the model:**
>
> - The stored scalar of the monomorphic map is bottom, zero, an integer interval with congruence, or top; pointer and floating-point contents have no constructor. (`v_scalar` in [`VOrUninit.v`](./rocq/VOrUninit.v))
> - The monomorphic offsetmap is a list of slices, not a tree. (`offsetmap` in [`OffsetmapSpec.v`](./rocq/OffsetmapSpec.v))
> - Concrete memory is one block: a function from a bit position to a bit, an uninitialized marker or an escaping marker. (`mem` in [`BitVal.v`](./rocq/BitVal.v))
> - In the parametric part the stored value is a type parameter accessed through a record of operations supplied by the caller. (`v_ops` in [`OffsetmapParam.v`](./rocq/OffsetmapParam.v))
>
> **Operations:** `117` identifiers are named in the `Extraction` command of [`Extract.v`](./rocq/Extract.v). In the verified fork, of these operations: `31` class A1, `13` class B, `62` class C; `11` not classified (constants, which a call counter cannot see) (method and limits: [`../docs/TCB_AND_BRIDGES.md`](../docs/TCB_AND_BRIDGES.md), section *Use of the extracted code inside the verified fork*).
>
> **Last offline replay:** The proof script passed on `2026-12-12`. The differential script passed on `2026-12-14` against stock Frama-C `35.0~~dev (Bromine)`. The text below this box was written when the stage was built: its figures, and the Frama-C version it names, are not recomputed and may describe an earlier run.
>
> The counts are computed from this directory by `tools/ledger/build_ledger.py`. The sentences are a description written by hand in [`scope.toml`](../ledger/scope.toml); the ledger checks that each declaration they name exists, not that they describe it fairly.
<!-- END GENERATED: scope -->

Isolated formal verification prototype implementing and proving Frama-C's bit-level periodic memory-slice abstract domain (`Int_Intervals`, `Tr_offset`, `V_Or_Uninitialized` including zero-allocation flag-only API, monomorphic `Offsetmap` / `Cvalue.V_Offsetmap`, and Option B parametric `Offsetmap.Make` slice/node algebra — **117 exported operations** across both little-endian and big-endian layouts) in **Rocq 9.2.0** with **zero custom axioms** (`262/269` audited top-level theorems `Closed under the global context`, including 100% of all `238` core, flag-only, parametric, and negative-witness theorems plus `24` discrete CompCert bridge theorems, and `7` upstream `Mem.load` theorems `Stdlib.Reals`-only), linking directly to upstream **CompCert `3.18`** (`compcert.common.Memdata`, `compcert.common.Memory`, `compcert.common.Values`, `compcert.lib.Integers`) with zero manual CompCert mirrors, extracting directly to native **OCaml 5.5.2** with an audited Zarith shim, and validating against live **Frama-C 34.0~beta** plus a real C99 `gcc`/`clang` byte-memory ground-truth oracle — with zero modifications to Frama-C itself.

---

## File Index

- **Rocq 9.2 + CompCert 3.18 Verification Image:** [`./docker/Dockerfile.rocq`](./docker/Dockerfile.rocq) (`offsetmap-rocq:local`: Rocq `9.2.0`, `rocq-stdlib 9.2.0`, Flocq `4.2.2`, `coq-compcert 3.18`, OCaml `5.5.2`, Zarith `1.14`, `dune`, `ocamlfind`)
- **Rocq Formalization & Proofs (17,201 LoC, 18 `.v` files):**
  - [`./rocq/dune`](./rocq/dune), [`./rocq/dune-project`](./rocq/dune-project) — isolated dune Rocq theory configuration (`OffsetmapVerified`)
  - [`./rocq/BitVal.v`](./rocq/BitVal.v) — concrete bit/word/memory model (`cbit`, `cword`, `mem`), congruence-interval input `ival_in`, endianness-parameterized `Z.testbit` encoding (`bit_pos`, `cword_of_Z`), bit-slice reads/writes, shifting, and disjoint-bit merging (`529` LoC, `40` Lemmas)
  - [`./rocq/IntIntervals.v`](./rocq/IntIntervals.v) — canonical coalesced bit-interval sets (`IItvBot | IItvTop | IItvList`) with wf, soundness, and finite completeness across all 15 operations (`995` LoC, `23` Theorems, `34` Lemmas)
  - [`./rocq/TrOffset.v`](./rocq/TrOffset.v) — `base_validity` and `tr_offset` (`TrInvalid | TrSet | TrInterval | TrOverlap`), `is_weak_validity`, `size_from_validity`, and `trim_by_validity` (`317` LoC, `9` Theorems, `2` Lemmas)
  - [`./rocq/VOrUninit.v`](./rocq/VOrUninit.v) — bit-level `V_Or_Uninitialized` lattice with explicit `{ v_init; v_esc }` flags, isotropic/non-isotropic concretization, bit extraction/shift/merge, `narrow_reinterpret`, fixed flag-preserving `widen`, and determinateness reductions (`2,603` LoC, `48` Theorems, `47` Lemmas)
  - [`./rocq/VOrUninitFlags.v`](./rocq/VOrUninitFlags.v) — zero-allocation flag-only `v_flags` lattice and transfer functions (`vou_flags_*`, including strong/weak `vou_flags_unspecify_escaping_locals`) with exact flag-projection correspondence proofs (`415` LoC, `31` Theorems, `2` Lemmas)
  - [`./rocq/IntIntervalsExt.v`](./rocq/IntIntervalsExt.v) — `ival_in_ext` (`IExtBot | IExtSet | IExtItv`) with dynamic `plevel`, exact small-set `itv_from_ival_size{,_under}_ext`, `itv_{inject_itv,link,meet}`, `trim_by_validity_ext`, and `om_trim_by_validity_ext` (`512` LoC, `19` Theorems, `3` Lemmas)
  - [`./rocq/OffsetmapSpec.v`](./rocq/OffsetmapSpec.v) — canonical contiguous periodic slice list representation (`slice`, `offsetmap`), `wf_offsetmap`, `gamma_offsetmap`, constructors, and shape predicates (`866` LoC, `13` Theorems, `32` Lemmas)
  - [`./rocq/OffsetmapLattice.v`](./rocq/OffsetmapLattice.v) — `om_is_included`, `om_join`, `om_narrow`, `om_narrow_reinterpret`, `om_widen`, and `om_map_on_values` (`2,562` LoC, `20` Theorems, `40` Lemmas)
  - [`./rocq/OffsetmapRead.v`](./rocq/OffsetmapRead.v) — `om_find` (`conflate_bottom` true/false), `om_find_single`, `om_find_imprecise`, and `om_find_imprecise_everywhere` (`918` LoC, `10` Theorems, `25` Lemmas)
  - [`./rocq/OffsetmapWrite.v`](./rocq/OffsetmapWrite.v) — `om_add` (fixing weak isotropic partial-overwrite unsoundness), `om_update`, `om_update_under` (fixing `TrOverlap` over-approximation), and `om_update_imprecise_everywhere` (`1,274` LoC, `14` Theorems, `18` Lemmas)
  - [`./rocq/OffsetmapSlice.v`](./rocq/OffsetmapSlice.v) — `om_copy_slice` and `om_paste_slice` (fixing `Ival.bottom` crash and `VInvalid`/`size = 0` inconsistency) (`636` LoC, `6` Theorems, `11` Lemmas)
  - [`./rocq/OffsetmapApi.v`](./rocq/OffsetmapApi.v) — unified 66-operation monomorphic extraction API over clean non-dependent types (`200` LoC, `3` Theorems)
  - [`./rocq/OffsetmapParam.v`](./rocq/OffsetmapParam.v) — Option B parametric `v_ops`/`v_sem` slice/node algebra (`om_realign`, `om_is_above`, `om_are_mergeable_nodes`, `om_is_included_node_step`, `om_extract_and_stitch`, `om_find_slice_fold`) preserving O(log N) hash-consed tree sharing (`1,297` LoC, `16` Theorems, `11` Lemmas)
  - [`./rocq/OffsetmapParamOps.v`](./rocq/OffsetmapParamOps.v) — Option B parametric node merge/join/narrow/widen (`om_merge_node_decision`, `om_widen_node_step`), verified `om_weak_update_node_step` (fixing both `#7` off-by-one and boundary-straddling isotropic writes), and dispatch plans (`om_update_under_approx`, `om_copy_slice_plan`, `om_paste_slice_plan`) (`1,008` LoC, `14` Theorems, `4` Lemmas)
  - [`./rocq/OffsetmapParamInst.v`](./rocq/OffsetmapParamInst.v) — concrete `vou_v_ops` / `vou_v_sem_canon` instantiation of `v_sem_laws` plus formal refutation `refute_buggy_straddling_weak_isotropic_shortcut` and fixed soundness theorem (`522` LoC, `3` Theorems, `13` Lemmas)
  - [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) — formal refutations of all 4 confirmed live Frama-C `34.0~beta` bugs paired with fixed-spec proofs (`475` LoC, `9` Theorems)
  - [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v) — direct end-to-end upstream CompCert `3.18` (`compcert.common.Memdata`, `compcert.common.Memory`, `compcert.common.Values`, `compcert.lib.Integers`) C99 byte-memory soundness bridge (`Mem.alloc`, `Mem.store -> om_update`, `Mem.loadbytes`/`Mem.load -> om_find`, `Mem.loadbytes`+`Mem.storebytes -> om_copy_slice`+`om_paste_slice`, `Undef`/`Fragment` propagation, and Wave 1 `VOrUninitFlags` + parametric Option B bridges; zero manual CompCert mirrors) (`1,527` LoC, `31` Theorems, `41` Lemmas)
  - [`./rocq/Extract.v`](./rocq/Extract.v) — `Print Assumptions` audit on all `269` top-level theorems + native OCaml/Zarith extraction directives; extracts the module Frama-C links
  - [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) — the same directives; extracts the module the differential harness links (no theorem)
- **Audited Shim, Extracted OCaml & Verification Driver:**
  - [`./rocq/zarith_shim.ml`](./rocq/zarith_shim.ml) (`121` LoC)
  - [`./rocq/extracted/offsetmap_core_rocq.ml`](./rocq/extracted/offsetmap_core_rocq.ml), [`./rocq/extracted/offsetmap_core_rocq.mli`](./rocq/extracted/offsetmap_core_rocq.mli) (what Frama-C links)
  - [`./rocq/extracted/offsetmap_diff_rocq.ml`](./rocq/extracted/offsetmap_diff_rocq.ml), [`./rocq/extracted/offsetmap_diff_rocq.mli`](./rocq/extracted/offsetmap_diff_rocq.mli) (what the differential harness links)
  - [`./rocq/verify.sh`](./rocq/verify.sh), [`./rocq/rocq_report.json`](./rocq/rocq_report.json)
- **Differential Harness & Real C99 Byte-Memory Oracle:**
  - [`./diff/c99_mem_oracle.c`](./diff/c99_mem_oracle.c) (`638` LoC), [`./diff/diff_probe.ml`](./diff/diff_probe.ml) (`2,820` LoC), [`./diff/run_diff.sh`](./diff/run_diff.sh) (`103` LoC), [`./diff/diff_report.json`](./diff/diff_report.json)
- **Trusted Computing Base Audit & Precision Report:** [`./TCB_AUDIT.md`](./TCB_AUDIT.md)
- **Host & Docker Test Suite:** [`./tests/test_offsetmap_verified.py`](./tests/test_offsetmap_verified.py)
- **Reference Frama-C Container:** `framac-analysis:latest` (override via `FRAMAC_IMAGE`; Frama-C `34.0~beta`, OCaml `5.5.2`, Zarith `1.14`, GCC `14.2.0`, Clang `19.1.7`)

---

## Scope (117 Exported `OFFSETMAP_CORE` Operations)

The extracted [`./rocq/extracted/offsetmap_diff_rocq.ml`](./rocq/extracted/offsetmap_diff_rocq.ml) implements the pure 117-operation `OFFSETMAP_CORE` OCaml signature (zero `Obj.magic`, zero `assert false`, zero physical equality `==`, zero mutable references; 100% backward compatible with all 66 prior exports):

- **`Int_Intervals` (15 + 5 extended):** `itv_bottom`, `itv_top`, `itv_is_top`, `itv_is_bottom`, `itv_mem`, `itv_inject_bounds`, `itv_inject_itv`, `itv_inject_list`, `itv_is_included`, `itv_intersects`, `itv_join`, `itv_link`, `itv_narrow`, `itv_meet`, `itv_diff`, `itv_project_singleton`, `itv_from_ival_size`, `itv_from_ival_size_under`, `itv_from_ival_size_ext`, `itv_from_ival_size_under_ext` (plus `ival_in_to_ext`)
- **`Tr_offset` (3 + 2 extended):** `is_weak_validity`, `size_from_validity`, `trim_by_validity`, `trim_by_validity_ext`, `om_trim_by_validity_ext`
- **`V_Or_Uninitialized` (23 + 23 flag-only):** `vou_*` (23) + zero-allocation `vou_flags_{make,bottom,uninitialized,top,is_initialized,is_noesc,is_indeterminate,is_bottom,cardinal_zero_or_one,is_included,join,narrow,link,meet,widen,reduce_by_initializedness,reduce_by_danglingness,remove_indeterminateness,extract_bits,shift_bits,merge_distinct_bits,anisotropic_cast,unspecify_escaping_locals}`
- **`Offsetmap` monomorphic (25) + Option B parametric slice/node algebra (20):** `om_*` (25) + `om_extract_bits_bounds`, `om_merge_bits_offset`, `om_realign`, `om_is_above`, `om_normalize_rem_modu`, `om_copy_node_params`, `om_subspan_params`, `om_are_mergeable_nodes`, `om_is_included_node_step`, `om_extract_and_stitch_step`, `om_extract_and_stitch`, `om_find_slice_fold`, `om_merge_node_generic`, `om_merge_node_decision`, `om_widen_node_step`, `om_weak_update_node_step`, `om_tr_offset_approximates`, `om_update_under_approx`, `om_copy_slice_plan`, `om_paste_slice_plan`

---

## What Frama-C Links and What the Harness Links

Two extraction commands share one set of directives:

- [`./rocq/Extract.v`](./rocq/Extract.v) extracts `offsetmap_core_rocq.ml{,i}`, the module the fork links: the 55 operations that `offsetmap.ml` and `cvalue.ml` call (`dropin-integration/kernel_v11_patch`). `offsetmap.ml` keeps Frama-C's hash-consed offsetmap tree and calls the core for each node (`om_extract_and_stitch`, `om_merge_node_decision`, `om_widen_node_step`, `om_weak_update_node_step`, the slice and update plans), for `Int_Intervals` and for `Tr_offset`; `cvalue.ml` calls the 23 flag-only `vou_flags_*` operations. It holds the axiom audit (`Print Assumptions`).
- [`./rocq/ExtractDiff.v`](./rocq/ExtractDiff.v) extracts `offsetmap_diff_rocq.ml{,i}`, the module the differential harness links: those 55 and the 62 operations no Frama-C file calls (the 25 whole-map `om_*` operations, the 23 value-carrying `vou_*` operations, `itv_bottom`, `itv_top`, `itv_is_bottom`, `itv_mem`, `itv_from_ival_size`, `itv_from_ival_size_under`, `is_weak_validity`, `trim_by_validity`, `ival_in_to_ext`, `trim_by_validity_ext`, `om_subspan_params`, `om_extract_and_stitch_step`, `om_find_slice_fold`, `om_merge_node_generic`). It states no theorem.

[`./rocq/verify.sh`](./rocq/verify.sh) checks that both files state the same extraction directives and that every definition of `offsetmap_core_rocq.{ml,mli}` appears in `offsetmap_diff_rocq.{ml,mli}`, verbatim or alpha-equivalent: the harness module defines a global `abs_rem` (a slice accessor of the whole-map model), so extraction renames the local binder `abs_rem` of `om_extract_and_stitch_step`, `om_extract_and_stitch_loop` and `om_extract_and_stitch` to `abs_rem0` there. The check accepts a consistent one-to-one renaming of names that are local in both modules and nothing else (`core_blocks_alpha_renamed` in [`./rocq/rocq_report.json`](./rocq/rocq_report.json)).

**Conversions.** `offsetmap.ml` keeps Frama-C's representations (their `Datatype`, hash-consing and `-save`/`-load` descriptions) and converts by field and constructor copies: `Int_Intervals.t` to `int_intervals` (`to_om_itvs` lists the intervals of the tree, `of_om_itvs` rebuilds it), `Base.validity` to `base_validity` (`validity_to_om`; an unknown upper part, `None`, becomes `-1`) and `Ival.t` to `ival_in_ext` (`ival_to_om_ext`). [`./diff/diff_probe.ml`](./diff/diff_probe.ml) checks the round trips of the first two in both directions, including on the results of Frama-C's `join`, `narrow` and `diff`, and that an `Ival` denotes the same points as the `ival_in_ext` built from it (`conversion_round_trips` in [`./diff/diff_report.json`](./diff/diff_report.json)). No Rocq statement relates Frama-C's types to the core's: Frama-C's types are outside the model, and the round trips are the evidence for the conversions.

**Native paths that remain (named limitations).**

- The whole-map operations: Frama-C traverses and rebuilds its own tree (`Make` in `offsetmap.ml`); the core decides per node. The whole-map model is checked against Frama-C by the differential harness only.
- The functions that carry out a core plan on Frama-C's tree (`copy_slice`, `paste_slice`, `update_under`, `update_itv_with_rem`, `widen`) build their result with Frama-C's tree code. They return their input for the plans that change nothing (`PasteNoop`, an empty copy), and `widen` returns its argument when both are equal and `update_itv_with_rem` its input when the size is zero, without calling the core. `from_ival_size_over_cached` keeps the core's results in a `Binary_cache`; for an unknown size (`` `Top ``), `from_ival_size` answers the top set and `from_ival_size_under` the empty set without calling the core; and `size_from_validity` and the plan functions rewrap the core's `Bottom` and `Value` as Frama-C's `` `Bottom `` and `` `Value ``.
- `trim_plan` in `offsetmap.ml` answers three cases itself: an `Empty` base and a zero size get the empty exact plan (no location), where the core's plan is the invalid one; an `Invalid` base gets the invalid plan, which is the core's plan for it at every size and offset (`validity_bounds VInvalid = None` in [`./rocq/TrOffset.v`](./rocq/TrOffset.v)).
- When both arguments are the same physical tree, `Int_Intervals.is_included` answers `true` and `join`, `link`, `narrow` and `meet` return their argument, without converting; this keeps the sharing of hash-consed values. On well-formed arguments the core also answers `true` (`itv_is_included_iff` in [`./rocq/IntIntervals.v`](./rocq/IntIntervals.v)), and its `join`, `link`, `narrow` and `meet` of a set with itself denote that set (`itv_join_iff`, `itv_narrow_iff`, and `itv_link_iff`, `itv_meet_iff` in [`./rocq/IntIntervalsExt.v`](./rocq/IntIntervalsExt.v)); that they return the same list is not proven.
- In `cvalue.ml` (outside this stage's patch), the `V_Or_Uninitialized` operations compute their flags with the flag-only API and their value with `Cvalue.V` (for example `make`, `meet`, `unspecify_escaping_locals`, `remove_indeterminateness`); the core decides the flags, not the value.

---

## Summary of Verified Results

All metrics below are taken verbatim from [`./rocq/rocq_report.json`](./rocq/rocq_report.json) and [`./diff/diff_report.json`](./diff/diff_report.json), produced offline (`--network=none`) inside `offsetmap-rocq:local` and `framac-analysis:latest`:

| Verification Layer | Result | Key Metric |
| :--- | :--- | :--- |
| **Rocq 9.2.0 Proof Suite** | PASS | `592` proved statements (`269` Theorems + `323` Lemmas) across `17,201` Rocq LoC (`18` `.v` files); clean isolated dune build + extraction in `43.197s`; **`0` `Admitted`**, **`0` custom axioms** (`zero_custom_axioms: true`, `zero_axioms_core: true`) |
| **Upstream CompCert `3.18` `Memdata` & `Memory` Bridge** | PASS | `31` bridge theorems + `41` bridge lemmas in [`./rocq/OffsetmapCompCertBridge.v`](./rocq/OffsetmapCompCertBridge.v) importing upstream `compcert.common.{Memdata,Memory,Values}` & `compcert.lib.Integers` directly across all 7 chunks (`Mbool`, `Mint8signed/unsigned`, `Mint16signed/unsigned`, `Mint32`, `Mint64`), both endiannesses (`little_endian`, `big_endian`), and Wave 1 flag-only + Option B parametric helpers, `0` manual mirrors, `0` custom axioms |
| **`Print Assumptions` Axiom Audit** | PASS | `269` top-level theorems audited: **`262` `Closed under the global context`** (`238/238` core + Wave 1 + negative-witness theorems + `24` discrete CompCert `Mem.alloc`/`Mem.store`/`Mem.loadbytes`/`Mem.storebytes`/`Undef`/`Fragment`/parametric bridge theorems) + **`7` `Stdlib.Reals`-only** (upstream CompCert `Mem.load`/`decode_val` float branches; 4 standard axioms only), `unexpected_axioms: []` |
| **Extraction & Native OCaml 5.5.2 Build** | PASS | `extracted/offsetmap_core_rocq.ml` (`3,611` LoC) + `.mli` (`690` LoC); **`0` `Obj.magic`**, **`0` `assert false`**, **`0` `==`**, **`0` mutable refs**; compiles cleanly against `zarith_shim.ml` (`121` LoC) and passes full 117-op `OFFSETMAP_CORE` signature & smoke check (`ocaml_compile_ok: true`, `signature_check_ok: true`) |
| **Differential Probe vs. Live Frama-C 34.0~beta** | PASS | `66` ops, `11,534` cases (`0.213s`, `seed=42`, `random_cases=150`): **`Offsetmap_core` has `0` wf, `0` soundness, `0` crashes**; Frama-C `34.0~beta` has **`220` soundness failures** (`vou_widen`: `212`, `om_add`: `5`, `om_update_under`: `3`) and **`9` fatal crashes** (`om_paste_slice`: `9`); `44/66` ops 100% equal (`10,267` equal, `356` `Offsetmap_core` tighter, `545` Frama-C tighter, `137` incomparable, `229` skipped unsound) |
| **Real C99 `gcc`/`clang` Byte-Memory Oracle** | PASS | `7,671` concrete C99 byte-memory records agree bit-for-bit (`cmp`) across `gcc -O2/-O0` and `clang -O2/-O0` (`-std=c99 -Wall -Wextra -Werror`); **`37,948` checks** against `Offsetmap_core` in `0.156s` with **`0` failures** |

---

## Four Frama-C 34.0~beta Offsetmap Bugs Formally Refuted & Fixed

All four live defects in Frama-C `34.0~beta` (`offsetmap.ml` and `cvalue.ml`) — including a **newly discovered 4th live soundness bug** (`bug_update_itv_isotropic`) surfaced by our differential probe — are formally refuted in [`./rocq/NegativeWitnesses.v`](./rocq/NegativeWitnesses.v) (every refutation and fixed-spec theorem prints `Closed under the global context` with zero axioms) and reproduced live against `Frama_c_kernel` while fixed in `Offsetmap_core` inside [`./diff/diff_probe.ml`](./diff/diff_probe.ml):

1. **`bug_paste_slice_bottom` (`offsetmap.ml:2022-2023` & `2019`, fatal crash + `Base.Invalid` inconsistency):**
   - **Defect:** `V_Offsetmap.paste_slice` evaluates `Ival.min_max_r_mod offsets` unconditionally before checking emptiness, crashing with unhandled `Frama_c_kernel_base.Abstract_interp.Error_Bottom` when `offsets = Ival.bottom`. In addition, line `2019` checks `size = 0` before `validity = Base.Invalid`, returning `` `Value dst `` instead of `` `Bottom `` (disagreeing with `V_Offsetmap.update`).
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_paste_slice_bottom`, `NegativeWitnesses.refute_buggy_paste_slice_invalid_zero`, and `fixed_paste_slice_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** Frama-C `34.0~beta` crashes on `9` `om_paste_slice` cases (`CRASH(Frama_c_kernel_base.Abstract_interp.Error_Bottom)`); `Offsetmap_core` returns `Bottom` cleanly (`0` crashes).
2. **`bug_update_under_overlap` (`offsetmap.ml:1795, 1878-1889`, under-approximation unsoundness):**
   - **Defect:** `update_aux_tr_offsets_approximates` returns `false` for `Tr_offset.Overlap`, so `V_Offsetmap.update_under` calls `V.topify_with_origin` and overwrites `dst` with `[--..--]` (`Top_int`), violating `update_under`'s contract to leave `m` unchanged whenever over-approximation would occur.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_update_under_overlap` and `fixed_update_under_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** On `update_under` with `validity = Known (0, 71)`, `offsets = [0..64]0%4`, `size = 8`, Frama-C `34.0~beta` overwrites `[0..71]` with `init_noesc(Top)` (`3` soundness failures across the sweep), whereas `Offsetmap_core` preserves `[[0..71]:(0,1,init_noesc({0}))]`.
3. **`bug_v_or_uninit_widen` (`cvalue.ml:714-715`, widening flag-dropping unsoundness):**
   - **Defect:** `V_Or_Uninitialized.widen t1 t2` copies `get_flags t2` verbatim instead of joining `t1` and `t2`'s `uninitialized`/`escaping` flags, dropping `t1`'s indeterminateness whenever `t1` is not included in `t2` and violating `join v1 v2 <= widen v1 v2`.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_v_or_uninit_widen` and `fixed_v_or_uninit_widen_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** On `widen (C_uninit_noesc {0}) (C_init_noesc {1})`, Frama-C `34.0~beta` returns `init_noesc([1..1]0%1)` (`212` soundness failures across the sweep), whereas `Offsetmap_core` returns `uninit_noesc([0..--]0%1)`.
4. **`bug_update_itv_isotropic` (`offsetmap.ml:1666, 1683`, newly discovered weak isotropic partial-overwrite unsoundness):**
   - **Defect:** In `update_itv_with_rem` (weak updates, `exact = false`, `once = false`), Frama-C computes `new_node_size = write_max - new_offset` (off-by-one: `length - 1`) and skips topification whenever `v_is_isotropic && size > new_node_size`, keeping the existing non-isotropic slice `(r_node, m_node)` with `V.join old_v new_v`. A multi-offset weak write of an isotropic value (e.g., 8-bit `{0}`) can partially overwrite bits of an adjacent non-isotropic slice (`[4..11] -> {255}`), producing mixed concrete bit patterns (`240 = 0xF0` in LE / `15 = 0x0F` in BE) not in `{0; 255}`.
   - **Formal refutation:** `NegativeWitnesses.refute_buggy_update_itv_isotropic` and `fixed_update_itv_isotropic_satisfies_spec`.
   - **Live reproduction (`diff_report.json`):** On a 16-bit map `[0..3]->{0}, [4..11]->{255}, [12..15]->{0}` weakly updated over `[0..15]` with 8-bit `{0}`, Frama-C `34.0~beta` returns `init_noesc([0..255]0%255)` at offset `4` (unsoundly dropping `240 = 0xF0`; `5` soundness failures across the sweep), whereas `Offsetmap_core` soundly topifies to `init_noesc(Top)`.

---

## Reproducible Commands (Windows PowerShell)

### 1. Build the Rocq 9.2 + CompCert 3.18 Verification Image (One-Time)

```powershell
docker build -f offsetmap-verified/docker/Dockerfile.rocq -t offsetmap-rocq:local offsetmap-verified
```

### 2. Re-Run Rocq Proofs, `Print Assumptions` Audit & OCaml Extraction (Offline)

```powershell
docker run --rm --network=none `
  -v "${PWD}/offsetmap-verified/rocq:/work" `
  --entrypoint bash offsetmap-rocq:local -lc "cd /work && bash verify.sh"
```

### 3. Re-Run 66-Op Differential Harness + Real C99 `gcc`/`clang` Oracle vs. Live Frama-C (Offline)

```powershell
docker run --rm --network=none `
  -v "${PWD}/offsetmap-verified:/workspace" `
  framac-analysis:latest "bash /workspace/diff/run_diff.sh"
```

### 4. Run Host Unit Tests, Linters & Offline Docker Integration Tests

```powershell
$env:PYTHONIOENCODING="utf-8"
python -m pytest offsetmap-verified/tests -n auto
python -m ruff check offsetmap-verified/tests
python -m ruff format --check offsetmap-verified/tests
python -m mypy offsetmap-verified/tests

# Full Docker integration suite (re-runs offline Rocq verify.sh and live Frama-C diff/run_diff.sh):
$env:FRAMAC_DOCKER_TESTS="1"
python -m pytest offsetmap-verified/tests -n 2
Remove-Item Env:FRAMAC_DOCKER_TESTS
```

See [`./TCB_AUDIT.md`](./TCB_AUDIT.md) for the complete Trusted Computing Base audit, symbol-by-symbol `zarith_shim.ml` review, 66-op precision comparison against live Frama-C `34.0~beta`, and real C99 `gcc`/`clang` byte-memory oracle audit.
