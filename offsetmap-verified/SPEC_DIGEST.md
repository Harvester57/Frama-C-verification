# Specification digest: `offsetmap-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/offsetmap-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `offsetmap-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] `Extract.v` extracts `offsetmap_core_rocq.ml` from 55 Frama-C-called identifiers, grouped by
  comments as Int_Intervals (9), Tr_offset (1), the flag-only V_Or_Uninitialized API (23), extended
  Int_Intervals/Tr_offset (6) and the parametric node algebra (16). `ExtractDiff.v` extracts
  `offsetmap_diff_rocq.ml` for the differential harness under the same directives from all 117
  identifiers, adding the 62 operations no Frama-C file calls (grouped as Int_Intervals (15),
  Tr_offset (3), V_Or_Uninitialized (23), Offsetmap (25), the flag-only V_Or_Uninitialized API (23),
  extended Int_Intervals/Tr_offset (8) and the parametric node algebra (20)).
  `offsetmap-verified/rocq/Extract.v:442-502` `offsetmap-verified/rocq/ExtractDiff.v:122-246`
- [C2] The modelled upstream code is the Offsetmap functor of offsetmap.ml (find, update, update_under,
  paste_slice, join, narrow, widen), the Int_Intervals code of the same file (diff, from_ival_size),
  Tr_offset.trim_by_validity and Cvalue.V_Or_Uninitialized; for example om_find corresponds to find,
  om_update to update and trim_by_validity to reduce_offset_by_validity.
  `offsetmap-verified/rocq/OffsetmapRead.v:766-779` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1520-1533`
  `offsetmap-verified/rocq/OffsetmapWrite.v:949-968` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1867-1873`
  `offsetmap-verified/rocq/TrOffset.v:85-108` `upstream:src/kernel/services/abstract_interp/tr_offset.ml:26-53`
- [C3] An abstract value is `v_or_uninit`, a record of `v_flags {v_init; v_esc}` and a `v_scalar`;
  upstream is a four-constructor sum `C_uninit_esc | C_uninit_noesc | C_init_esc | C_init_noesc`, each
  carrying a `V.t`, so the four boolean flag pairs map one to one to the four constructors.
  `offsetmap-verified/rocq/VOrUninit.v:9-23` `upstream:src/kernel/services/abstract_interp/cvalue.ml:672-676`
- [C4] `v_scalar` is `VBot | VZero | VInt lo hi rem modu | VTop`: an integer-only value. There is no
  constructor for addresses (base plus offset) or for garbled values with an origin, which upstream `V.t`
  carries (upstream extract_bits has a separate branch for values not based on null and keeps a pointer
  read over all its bits).
  `offsetmap-verified/rocq/VOrUninit.v:14-18` `upstream:src/kernel/services/abstract_interp/cvalue.ml:585-601`
- [C5] `VInt` bounds are `option Z` (None means unbounded) with a congruence `rem`/`modu`; the smart
  constructor mk_v_int turns `[0,0]` into `VZero` and an unbounded range of modulus 1 into `VTop`.
  `offsetmap-verified/rocq/VOrUninit.v:153-158`
- [C6] An offsetmap is a `list slice`, each slice holding absolute bounds `sl_lo`/`sl_hi`, `sl_rem`
  (relative to `sl_lo`), `sl_modu` and `sl_val`; upstream is a binary tree of nodes with relative
  offsets and a tag computed from a global counter and `V.cardinal_zero_or_one`.
  `offsetmap-verified/rocq/OffsetmapSpec.v:9-17` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:283-297`
- [C7] Offsets are `ival_in = IBot | IRange lo hi rem modu`, with no explicit small-set constructor.
  IntIntervalsExt adds `ival_in_ext = IExtBot | IExtSet l | IExtItv ...`, whose gamma for `IExtSet l` is
  list membership. It is used by the `*_ext` functions and by the parametric plans (`om_copy_slice_plan`,
  `ival_ext_size_ok`), not by the list-based `om_*` functions, which take `ival_in`.
  `offsetmap-verified/rocq/BitVal.v:46-48` `offsetmap-verified/rocq/IntIntervalsExt.v:17-34`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:845` `offsetmap-verified/rocq/OffsetmapParamOps.v:891`
  `offsetmap-verified/rocq/OffsetmapWrite.v:949-950`
- [C8] `base_validity` has `VInvalid`, `VEmpty`, `VKnown lo hi`, `VUnknown lo known_hi max_hi` and
  `VVariable weak min_alloc max_alloc`; `tr_offset` has `TrInvalid | TrSet | TrInterval | TrOverlap`,
  where upstream `Overlap` also carries an `Origin.t option`.
  `offsetmap-verified/rocq/TrOffset.v:8-19` `upstream:src/kernel/services/abstract_interp/tr_offset.ml:9-13`
- [C9] `int_intervals` is `IItvBot | IItvTop | IItvList l` over a list of pairs; upstream intervals are
  `Bottom | Top | Intervals (co, i, min, max)`, built for from_ival_size by an offsetmap update
  (`update_aux`) rather than by enumeration.
  `offsetmap-verified/rocq/IntIntervals.v:8-11` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2595-2601`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2699-2721`
- [C10] Concrete bits are `cbit = CB_bit b | CB_uninit | CB_esc`, and a memory is `mem = cword = Z -> cbit`,
  a single bit-addressed base with no block dimension.
  `offsetmap-verified/rocq/BitVal.v:15-18` `offsetmap-verified/rocq/BitVal.v:41-42`
- [C11] Endianness is a boolean `le`, and `bit_pos le w k` is `k` when `le` holds and `w-1-k` otherwise.
  `offsetmap-verified/rocq/BitVal.v:229-230`
- [C12] A second, parametric layer abstracts the value domain as a record `v_ops` of 11 operations and a
  Prop-only record `v_sem`. Its laws are the record `v_sem_laws`, and OffsetmapParamInst instantiates
  `v_ops` for `v_or_uninit` as `vou_v_ops`.
  `offsetmap-verified/rocq/OffsetmapParam.v:17-29` `offsetmap-verified/rocq/OffsetmapParam.v:73-79`
  `offsetmap-verified/rocq/OffsetmapParam.v:91-93` `offsetmap-verified/rocq/OffsetmapParamInst.v:17-29`
- [C13] Left out of the model:
  - hash-consing tags and the global node counter, and the binary caches such as JoinCache;
  - origins in the offsets (TrOverlap has no origin);
  - plevel as global state (upstream reads `!plevel`; `om_update` takes `plevel` as an argument).
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:281-297` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1204-1205`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1798`
  `offsetmap-verified/rocq/TrOffset.v:15-19` `offsetmap-verified/rocq/OffsetmapWrite.v:949-951`
- [C14] Widening has no hint argument: `v_int_widen` widens the bounds without thresholds, while upstream
  `widen` takes `?size ?hint`.
  `offsetmap-verified/rocq/VOrUninit.v:2285-2296` `upstream:src/kernel/services/abstract_interp/cvalue.ml:714-715`
- [C15] OffsetmapCompCertBridge maps a CompCert memval to cbits: `Undef` to `CB_uninit`, `Byte` to its
  bits, and every `Fragment` (pointer or other value fragment) to `CB_esc`.
  `offsetmap-verified/rocq/OffsetmapCompCertBridge.v:50-55`

## 2. Concretisation

- [C16] `gamma_bit v b` (cases on the concrete bit):
  - `CB_uninit` is admitted iff `v_init` is false;
  - `CB_esc` is admitted iff `v_esc` is true;
  - `CB_bit bit` is not admitted by `VBot`, is admitted by `VZero` only when `bit = false`, and is
    always admitted by `VInt` and by `VTop`.
  `offsetmap-verified/rocq/VOrUninit.v:93-104`
- [C17] `gamma_v le w v cw`:
  - for `VBot`, `VZero` and `VTop` it is `gamma_bit` on each `k` in `[0,w)`;
  - for `VInt` it requires one integer `n` in the interval such that each bit `k` in `[0,w)` is either
    `CB_bit (Z.testbit n (bit_pos le w k))` or an uninit/esc bit admitted by the flags.
  `offsetmap-verified/rocq/VOrUninit.v:106-119`
- [C18] In the `VInt` branch, `n` is not required to fit in `w` bits: only bits `0..w-1` of `n` are
  compared. For example, `VInt [256,256]` at `w = 8` admits the all-zero word.
  `offsetmap-verified/rocq/VOrUninit.v:110-118`
- [C19] Branches that hold of every concrete value:
  - the `CB_bit` case of `gamma_bit` is `True` for `VInt` and for `VTop`;
  - `vou_top` has flags `(false, true)`, so its uninit and esc cases also hold.
  Together, `gamma_v le w vou_top cw` holds for every `cw`.
  `offsetmap-verified/rocq/VOrUninit.v:101-102` `offsetmap-verified/rocq/VOrUninit.v:165`
- [C20] `gamma_v_conflated` is a three-way disjunction:
  - the word has an uninit bit and `v_init` is false;
  - the word has an esc bit and `v_esc` is true;
  - plain `gamma_v`.
  Reads with `conflate_bottom = true` are stated against it.
  `offsetmap-verified/rocq/VOrUninit.v:124-129`
- [C21] `gamma_vou_val` is a value-level concretisation over `cval = CV_int n | CV_uninit | CV_esc`, used
  by `vou_narrow_sound_val`. `offsetmap-verified/rocq/VOrUninit.v:133-149` `offsetmap-verified/rocq/VOrUninit.v:2029-2032`
- [C22] Bottom is `vou_bottom = (v_init true, v_esc false, VBot)`, and `vou_is_bottom` holds exactly for
  `VBot` with `v_init = true` and `v_esc = false`. `vou_is_bottom_empty` states that gamma is empty only
  under `0 < w`.
  `offsetmap-verified/rocq/VOrUninit.v:162` `offsetmap-verified/rocq/VOrUninit.v:177-181` `offsetmap-verified/rocq/VOrUninit.v:341-342`
- [C23] At width 0, the per-bit quantifier of the `VBot`/`VZero`/`VTop` branch of `gamma_v` is vacuous,
  so `gamma_v le 0 vou_bottom cw` holds for every `cw`.
  `offsetmap-verified/rocq/VOrUninit.v:108-109`
- [C24] `vou_uninitialized = (false, false, VBot)` is not bottom: its gamma at `w > 0` is the words whose
  bits in `[0,w)` are all `CB_uninit`.
  `offsetmap-verified/rocq/VOrUninit.v:163` `offsetmap-verified/rocq/VOrUninit.v:93-104`
- [C25] Upstream and Rocq give `bottom`, `uninitialized` and `top` the same flags:
  - bottom: Rocq `(true, false)`, upstream `C_init_noesc V.bottom`;
  - uninitialized: Rocq `(false, false)`, upstream `C_uninit_noesc V.bottom`;
  - top: Rocq `(false, true)`, upstream `C_uninit_esc V.top`.
  `offsetmap-verified/rocq/VOrUninit.v:162-165` `upstream:src/kernel/services/abstract_interp/cvalue.ml:745-751`
- [C26] `gamma_slice le s M` quantifies over every window start `w0` with:
  - `w0 mod sl_modu = abs_rem s`;
  - `w0 <= sl_hi`;
  - `sl_lo < w0 + sl_modu`.
  For each such window it asks for a word in `gamma_v le sl_modu sl_val` that agrees with `M` on the
  window's intersection with the slice. A window that straddles a slice boundary therefore constrains
  only its in-slice bits, and each window picks its word independently.
  `offsetmap-verified/rocq/OffsetmapSpec.v:73-82`
- [C27] `gamma_offsetmap` is `Forall gamma_slice`, so bits outside every slice (negative positions and
  positions at or beyond `om_size`) are unconstrained; `om_empty_sound` states that every memory is in
  the gamma of the empty map.
  `offsetmap-verified/rocq/OffsetmapSpec.v:84-85` `offsetmap-verified/rocq/OffsetmapSpec.v:691`
- [C28] Offset and interval concretisations:
  - `gamma_ival_in IBot` is `False`, and `gamma_ival_in (IRange lo hi rem modu) z` is
    `bound_le lo z /\ bound_ge hi z /\ z mod modu = rem`;
  - `gamma_itvs`: `IItvBot` holds of no integer, and `IItvTop` holds of every integer;
  - `tr_offset_covers` says which offsets a `tr_offset` stands for (`TrInvalid` none, `TrSet` list
    membership, `TrInterval` an aligned range, `TrOverlap` any `o` with `[o, o+size-1]` inside).
  `offsetmap-verified/rocq/BitVal.v:73-78` `offsetmap-verified/rocq/IntIntervals.v:38-43`
  `offsetmap-verified/rocq/TrOffset.v:77-83`
- [C29] The flag-only layer has its own concretisation: `gamma_flags_bit` admits every `CB_bit`,
  admits `CB_uninit` iff `v_init` is false, and admits `CB_esc` iff `v_esc` is true; `gamma_flags_word`
  quantifies it over `[0,w)`.
  `offsetmap-verified/rocq/VOrUninitFlags.v:21-29`
- [C30] The parametric instance has two semantics records, `vou_v_sem` (with `wf_vou`) and
  `vou_v_sem_canon` (with `wf_vou_canon`). Only the canonical one has an audited `v_sem_laws` proof,
  `vou_v_sem_canon_laws`.
  `offsetmap-verified/rocq/OffsetmapParamInst.v:38-44` `offsetmap-verified/rocq/OffsetmapParamInst.v:282-290`
  `offsetmap-verified/rocq/Extract.v:323`
- [C31] The CompCert bridge concretises CompCert block contents through `mem_of_contents`, in
  `gamma_om_contents` and `gamma_om_mem`.
  `offsetmap-verified/rocq/OffsetmapCompCertBridge.v:59-72`

## 3. Well-formedness

- [C32] `wf_ival_in (IRange lo hi rem modu)` requires:
  - `0 < modu` and `0 <= rem < modu`;
  - each finite bound is congruent to `rem`;
  - `lo <= hi` when both bounds are finite.
  `wf_ival_in IBot` is `True`.
  `offsetmap-verified/rocq/BitVal.v:62-71`
- [C33] `wf_vou` constrains only the value part: `VBot`, `VZero` and `VTop` are always well formed,
  `VInt` is well formed iff its `IRange` is, and the flags are unconstrained.
  `offsetmap-verified/rocq/VOrUninit.v:84-91`
- [C34] `wf_slice` has five clauses:
  - `sl_lo <= sl_hi`;
  - `0 < sl_modu`;
  - `0 <= sl_rem < sl_modu`;
  - `wf_vou sl_val`;
  - an isotropic value forces `sl_rem = 0` and `sl_modu = 1`.
  `offsetmap-verified/rocq/OffsetmapSpec.v:38-43`
- [C35] `wf_offsetmap m` is `wf_slices_from 0 m`:
  - every slice is well formed;
  - the first slice starts at 0;
  - each next slice starts at `sl_hi + 1`;
  - no two adjacent slices satisfy `slices_can_coalesce`.
  `offsetmap-verified/rocq/OffsetmapSpec.v:55-69`
- [C36] `slices_can_coalesce s1 s2` requires all four of: equal values (`vou_eqb`), equal `sl_modu`,
  equal `abs_rem`, and `sl_rem s2 = 0`. `offsetmap-verified/rocq/OffsetmapSpec.v:49-53`
- [C37] `wf_itvs` requires an `IItvList` to be non-empty and strictly separated, with
  `prev_hi + 1 < lo`, so adjacent intervals must be merged.
  `offsetmap-verified/rocq/IntIntervals.v:13-17` `offsetmap-verified/rocq/IntIntervals.v:25-30`
- [C38] `wf_validity` per constructor:
  - `VKnown`: `0 <= lo <= hi`;
  - `VUnknown`: `0 <= lo`, `lo - 1 <= known_hi` and `known_hi <= max_hi`;
  - `VVariable`: `-1 <= min_alloc <= max_alloc`;
  - `VInvalid` and `VEmpty`: `True`.
  `offsetmap-verified/rocq/TrOffset.v:21-28`
- [C39] `wf_tr_offset` requires:
  - `TrSet`: a non-empty list of valid accesses;
  - `TrInterval`: `0 < size <= modu`, aligned bounds, and valid accesses at both ends;
  - `TrOverlap`: bounds within `validity_bounds`.
  `trim_by_validity_wf` proves that `trim_by_validity` returns a well-formed result when the ival is
  well formed.
  `offsetmap-verified/rocq/TrOffset.v:61-75` `offsetmap-verified/rocq/TrOffset.v:209-211`
- [C40] The parametric layer's canonical invariant `wf_v_scalar_canon` additionally forbids
  `VInt (Some 0) (Some 0)`; `wf_vou_canon` lifts it to `v_or_uninit`.
  `offsetmap-verified/rocq/OffsetmapParamInst.v:97-105`
- [C41] Operations proved to preserve `wf_offsetmap`:
  - the constructors `om_empty`, `om_create` and `om_create_isotropic`;
  - `om_add`;
  - `om_update`, together with `om_size m' = om_size m`;
  - `om_copy_slice`, with size `0` when `stop < start` and `stop - start + 1` otherwise;
  - `om_paste_slice`, together with `om_size m' = om_size dst`.
  `offsetmap-verified/rocq/OffsetmapSpec.v:688` `offsetmap-verified/rocq/OffsetmapSpec.v:694-695`
  `offsetmap-verified/rocq/OffsetmapSpec.v:762-763` `offsetmap-verified/rocq/OffsetmapWrite.v:414-416`
  `offsetmap-verified/rocq/OffsetmapWrite.v:1087-1090` `offsetmap-verified/rocq/OffsetmapSlice.v:96-100`
  `offsetmap-verified/rocq/OffsetmapSlice.v:434-437`
- [C42] `om_join_wf` and `om_widen_wf` take the premise `om_size m1 = om_size m2`. `om_narrow_wf` has no
  size premise and concludes only for a `Value` result.
  `offsetmap-verified/rocq/OffsetmapLattice.v:1281-1283` `offsetmap-verified/rocq/OffsetmapLattice.v:1456-1458`
  `offsetmap-verified/rocq/OffsetmapLattice.v:1912-1915`
- [C43] The read functions return a well-formed value from a well-formed map: `om_find_wf`,
  `om_find_single_wf` and `om_find_imprecise_everywhere_wf` conclude `wf_vou` from `wf_offsetmap`.
  `offsetmap-verified/rocq/OffsetmapRead.v:797-798` `offsetmap-verified/rocq/OffsetmapRead.v:333-334`
  `offsetmap-verified/rocq/OffsetmapRead.v:56-57`
- [C44] Some statements carry no well-formedness premise:
  - `om_is_single_interval_spec`, `om_single_interval_value_spec` and `om_is_same_value_spec`;
  - `om_update_under_overlap_unchanged`;
  - `vou_topify_sound` and `vou_anisotropic_cast_sound`;
  - `vou_narrow_sound_isotropic`.
  `offsetmap-verified/rocq/OffsetmapSpec.v:816-835` `offsetmap-verified/rocq/OffsetmapWrite.v:1210-1212`
  `offsetmap-verified/rocq/VOrUninit.v:375-376` `offsetmap-verified/rocq/VOrUninit.v:392-393`
  `offsetmap-verified/rocq/VOrUninit.v:2094-2097`

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C45] `itv_bottom`, `itv_top`: `itv_bottom_wf`, `itv_top_wf`; well-formedness only.
  `offsetmap-verified/rocq/IntIntervals.v:149-153` `offsetmap-verified/rocq/Extract.v:18-19`
- [C46] `itv_is_top`, `itv_is_bottom`, `itv_mem`: `itv_is_top_iff`, `itv_is_bottom_iff`, `itv_mem_iff`.
  Each is an exact equation (boolean iff a property of `gamma_itvs`) under `wf_itvs`.
  `offsetmap-verified/rocq/IntIntervals.v:155-156` `offsetmap-verified/rocq/IntIntervals.v:167-168`
  `offsetmap-verified/rocq/IntIntervals.v:179-180`
- [C47] `itv_inject_bounds`, `itv_inject_list`: `*_wf` plus `itv_inject_bounds_iff` and
  `itv_inject_list_iff`, exact equations with no premise.
  `offsetmap-verified/rocq/IntIntervals.v:263` `offsetmap-verified/rocq/IntIntervals.v:271-272`
  `offsetmap-verified/rocq/IntIntervals.v:336` `offsetmap-verified/rocq/IntIntervals.v:342-343`
- [C48] `itv_is_included`, `itv_intersects`, `itv_join`, `itv_narrow`: `itv_is_included_iff`,
  `itv_intersects_iff`, `itv_join_iff` and `itv_narrow_iff` (plus `*_wf`), each an exact equation under
  `wf_itvs` of both arguments.
  `offsetmap-verified/rocq/IntIntervals.v:405-407` `offsetmap-verified/rocq/IntIntervals.v:484-486`
  `offsetmap-verified/rocq/IntIntervals.v:559-561` `offsetmap-verified/rocq/IntIntervals.v:642-644`
- [C49] `itv_diff`: `itv_diff_sound` is an over-approximation (`p` in `s1` and not in `s2` implies `p` in
  the result). The exact equation `itv_diff_finite_iff` holds only when both operands are `IItvList`.
  `offsetmap-verified/rocq/IntIntervals.v:765-768` `offsetmap-verified/rocq/IntIntervals.v:776-779`
- [C50] `itv_project_singleton`: `itv_project_singleton_spec`, an exact equation that applies when the
  result is `Some (lo, hi)`; no statement covers the `None` case.
  `offsetmap-verified/rocq/IntIntervals.v:794-797`
- [C51] `itv_from_ival_size`: `itv_from_ival_size_sound`, an over-approximation (every bit
  `p in [o, o+size)` for `o` in the ival is in the result).
  `itv_from_ival_size_under`: `itv_from_ival_size_under_sound`, an under-approximation (every `p` in the
  result comes from some `o` in the ival).
  `offsetmap-verified/rocq/IntIntervals.v:935-939` `offsetmap-verified/rocq/IntIntervals.v:963-966`
- [C52] `is_weak_validity`: none (no `Print Assumptions` line names it). `size_from_validity`:
  `size_from_validity_nonneg`, `size_from_validity_bounds`, `size_from_validity_empty`
  (`size_from_validity VEmpty = Value 0`, exact equation) and `size_from_validity_exact`
  (`size_from_validity val = Value sz -> validity_bounds val = Some (vmin, vmax) -> sz = vmax + 1`,
  exact equation), which relate the result to `VEmpty` and `validity_bounds`, not to memory.
  `offsetmap-verified/rocq/Extract.v:43-53` `offsetmap-verified/rocq/TrOffset.v:112-113`
  `offsetmap-verified/rocq/TrOffset.v:122-126` `offsetmap-verified/rocq/TrOffset.v:141-150`
- [C53] `trim_by_validity`:
  - equations for `VInvalid`, `VEmpty` and `IBot`, each giving `TrInvalid`;
  - `trim_by_validity_sound`, an over-approximation of the accessed offsets: `o` in the ival with
    `valid_access` is covered;
  - `trim_by_validity_bounds_preserved`: every covered offset is a valid access;
  - `trim_by_validity_non_overlap_complete`: when the result is not `TrOverlap`, every covered offset
    is in the ival.
  `offsetmap-verified/rocq/TrOffset.v:164-179` `offsetmap-verified/rocq/TrOffset.v:249-253`
  `offsetmap-verified/rocq/TrOffset.v:283-286` `offsetmap-verified/rocq/TrOffset.v:302-306`
- [C54] `vou_bottom`, `vou_uninitialized`, `vou_zero`, `vou_top`, `vou_singleton`, `vou_of_ival`:
  well-formedness only (`*_wf`). `vou_merge_neutral_element` has no theorem of its own; it is defined as
  `vou_zero`.
  `offsetmap-verified/rocq/Extract.v:56-61` `offsetmap-verified/rocq/VOrUninit.v:166`
- [C55] `vou_is_bottom`: `vou_is_bottom_empty` and `vou_is_bottom_empty_conflated` (a true answer means
  an empty gamma, premise `0 < w`). `vou_is_isotropic`: none.
  `offsetmap-verified/rocq/VOrUninit.v:341-342` `offsetmap-verified/rocq/VOrUninit.v:352-353`
  `offsetmap-verified/rocq/Extract.v:62-63`
- [C56] `vou_topify`, `vou_anisotropic_cast`: `vou_topify_sound` and `vou_anisotropic_cast_sound`,
  over-approximations with no premise.
  `offsetmap-verified/rocq/VOrUninit.v:375-376` `offsetmap-verified/rocq/VOrUninit.v:392-393`
- [C57] `vou_extract_bits`: `vou_extract_bits_sound`, an over-approximation of the extracted sub-word
  `cword_slice cw start`, with premises `0 <= start <= stop < size`.
  `offsetmap-verified/rocq/VOrUninit.v:470-474`
- [C58] `vou_shift_bits`: only `vou_shift_bits_wf` (well-formedness only). No audited statement of
  `VOrUninit` relates it to concrete words.
  `offsetmap-verified/rocq/VOrUninit.v:601-602` `offsetmap-verified/rocq/Extract.v:71`
- [C59] `vou_merge_distinct_bits`: `vou_merge_distinct_bits_false_sound` and
  `vou_merge_distinct_bits_true_sound`, over-approximations of a word assembled from two disjoint bit
  masks `P1`/`P2`. A premise requires each operand that is bottom to own at least one bit of its mask.
  `offsetmap-verified/rocq/VOrUninit.v:963-972` `offsetmap-verified/rocq/VOrUninit.v:1242-1251`
- [C60] `vou_is_included`: the soundness of a true answer, stated in three forms:
  - `vou_is_included_sound_bit` (premise: `v1` isotropic);
  - `vou_is_included_sound` (premise `0 < w`);
  - `vou_is_included_sound_conflated`.
  `vou_is_included_refl` is also audited. No statement covers completeness.
  `offsetmap-verified/rocq/VOrUninit.v:1459-1463` `offsetmap-verified/rocq/VOrUninit.v:1479-1483`
  `offsetmap-verified/rocq/VOrUninit.v:1535-1539` `offsetmap-verified/rocq/VOrUninit.v:1558-1559`
- [C61] `vou_join`: `vou_join_incl_l/r` and `vou_join_sound_l/r`, over-approximations with premise
  `0 < w`; `vou_join_sound_conflated_l/r` give the same for the conflated gamma.
  `offsetmap-verified/rocq/VOrUninit.v:1883` `offsetmap-verified/rocq/VOrUninit.v:1899`
  `offsetmap-verified/rocq/VOrUninit.v:1915-1917` `offsetmap-verified/rocq/VOrUninit.v:1923`
  `offsetmap-verified/rocq/VOrUninit.v:1931` `offsetmap-verified/rocq/VOrUninit.v:1939`
- [C62] `vou_narrow` is covered only partly:
  - `vou_narrow_sound_val` is stated on the value-level `gamma_vou_val`, not on words;
  - `vou_narrow_sound_isotropic` is a word-level meet statement that requires both operands isotropic;
  - no word-level statement covers a `VInt` operand.
  `offsetmap-verified/rocq/VOrUninit.v:2029-2032` `offsetmap-verified/rocq/VOrUninit.v:2094-2097`
- [C63] `vou_narrow_reinterpret`: `vou_narrow_reinterpret_sound`, an over-approximation of the
  intersection (a word in both gammas is in the result), premise `0 < w`.
  `offsetmap-verified/rocq/VOrUninit.v:2151-2155`
- [C64] `vou_widen`: `vou_join_incl_widen` and `vou_widen_sound_l/r`, over-approximations with premise
  `0 < w`. No premise requires `v1` to be included in `v2`.
  `offsetmap-verified/rocq/VOrUninit.v:2390-2392` `offsetmap-verified/rocq/VOrUninit.v:2435-2437`
  `offsetmap-verified/rocq/VOrUninit.v:2445`
- [C65] `vou_cardinal_zero_or_one`: `vou_cardinal_zero_or_one_spec`. A true answer implies that any two
  words in gamma agree on `[0,w)`; premise `0 < w`.
  `offsetmap-verified/rocq/VOrUninit.v:2469-2475`
- [C66] `vou_reduce_by_initializedness`, `vou_reduce_by_danglingness`, `vou_remove_indeterminateness`:
  each has `*_wf` and `*_sound` statements. Each sound statement is an over-approximation restricted to
  the words that satisfy the reduction:
  - no uninit bit;
  - all bits uninit, with `0 < w`;
  - no esc bit;
  - all bits esc, with `0 < w`;
  - all bits `CB_bit` (`cword_all_bits`).
  `offsetmap-verified/rocq/VOrUninit.v:2521-2523` `offsetmap-verified/rocq/VOrUninit.v:2537-2540`
  `offsetmap-verified/rocq/VOrUninit.v:2555-2557` `offsetmap-verified/rocq/VOrUninit.v:2571-2574`
  `offsetmap-verified/rocq/VOrUninit.v:2589-2591`
- [C67] `om_empty`: `om_empty_wf` and `om_empty_sound` (every memory). `om_create`: `om_create_wf`, the
  equation `om_create_size`, and `om_create_sound`, an over-approximation that requires a gamma word for
  every window; `om_create_single_word_sound` specialises it to a single word of width `size`.
  `offsetmap-verified/rocq/OffsetmapSpec.v:688-692` `offsetmap-verified/rocq/OffsetmapSpec.v:706-707`
  `offsetmap-verified/rocq/OffsetmapSpec.v:716-721` `offsetmap-verified/rocq/OffsetmapSpec.v:745-748`
- [C68] `om_create_isotropic`: `om_create_isotropic_wf` and `om_create_isotropic_sound`. The sound
  statement is an over-approximation from the per-bit premise that every `p` in `[0,size)` satisfies
  `gamma_bit v`, plus `0 < size`.
  `offsetmap-verified/rocq/OffsetmapSpec.v:762-763` `offsetmap-verified/rocq/OffsetmapSpec.v:776-779`
- [C69] `om_size` and `om_bounds`: `om_size` has no theorem named after it but appears in the equations
  `om_create_size` and `om_bounds_spec`; `om_bounds_spec` is an exact equation under `wf_offsetmap`
  (`None` iff empty, else `(0, om_size - 1)`).
  `offsetmap-verified/rocq/OffsetmapSpec.v:797-801` `offsetmap-verified/rocq/OffsetmapSpec.v:706-707`
- [C70] `om_is_single_interval`, `om_single_interval_value`, `om_is_same_value`: structural equations on
  the list shape (`om_is_single_interval_spec`, `om_single_interval_value_spec`,
  `om_is_same_value_spec`), with no concretisation.
  `offsetmap-verified/rocq/OffsetmapSpec.v:816-817` `offsetmap-verified/rocq/OffsetmapSpec.v:826-828`
  `offsetmap-verified/rocq/OffsetmapSpec.v:834-835`
- [C71] `om_cardinal_zero_or_one`: `om_cardinal_zero_or_one_spec`. Two memories in gamma agree on
  `[0, om_size m)` when the answer is true.
  `offsetmap-verified/rocq/OffsetmapSpec.v:842-847`
- [C72] `om_is_included`: `om_is_included_sound` (soundness of a true answer, no size premise) and
  `om_is_included_refl`. `offsetmap-verified/rocq/OffsetmapLattice.v:423-427` `offsetmap-verified/rocq/OffsetmapLattice.v:445-446`
- [C73] `om_join`, `om_widen`: wf, size and `sound_l/r` over-approximations, plus `om_join_incl_widen`;
  every one requires `om_size m1 = om_size m2`.
  `offsetmap-verified/rocq/OffsetmapLattice.v:1308-1311` `offsetmap-verified/rocq/OffsetmapLattice.v:1483-1485`
  `offsetmap-verified/rocq/OffsetmapLattice.v:1496-1499`
- [C74] `om_narrow`: `om_narrow_wf`, `om_narrow_size` and `om_narrow_sound_isotropic`. The sound
  statement (a memory in both gammas is in the result's gamma, with a `Value` result) requires every
  slice of both maps to have an isotropic value.
  `offsetmap-verified/rocq/OffsetmapLattice.v:1936-1941`
- [C75] `om_narrow_reinterpret`: `om_narrow_reinterpret_sound`, an over-approximation of the
  intersection with a `Value` result, plus wf and size statements; premise `om_size m1 = om_size m2`.
  `offsetmap-verified/rocq/OffsetmapLattice.v:2443-2446` `offsetmap-verified/rocq/Extract.v:135-137`
- [C76] `om_map_on_values`: wf, size and `om_map_on_values_sound`, an over-approximation that requires
  `f` to preserve `wf_vou` and to over-approximate `gamma_v` at every width `w > 0`.
  `offsetmap-verified/rocq/OffsetmapLattice.v:2520-2525`
- [C77] `om_find`: `om_find_wf` and `om_find_sound`. The sound statement is an over-approximation of the
  word read at `o`, with the conflated gamma when `cb` is true. Premises: `wf_ival_in`, `wf_validity`,
  `gamma_ival_in offsets o`, `valid_access validity o size`, `0 <= o` and `o + size <= om_size m`.
  `offsetmap-verified/rocq/OffsetmapRead.v:879-886`
- [C78] `om_find_single`: `om_find_single_wf` and `om_find_single_sound`, an over-approximation with
  premises `0 < size`, `0 <= offset` and `offset + size <= om_size m`.
  `offsetmap-verified/rocq/OffsetmapRead.v:705-710`
- [C79] `om_find_imprecise`, `om_find_imprecise_everywhere`: wf, isotropy and sound statements. The
  sound statements are over-approximations of any word inside the map, given `0 < w` and bounds; for
  `om_find_imprecise` every bit of `[a, a+w)` must also be in `iv`.
  `offsetmap-verified/rocq/OffsetmapRead.v:92-96` `offsetmap-verified/rocq/OffsetmapRead.v:173-178`
- [C80] `om_add`: `om_add_wf` and the equation `om_add_size`, plus four write statements:
  - `om_add_exact_write_sound`: only `exact = true` with `lo = o`, `hi = o+size-1`, `rem = 0` and
    `modu = size`;
  - `om_add_weak_unchanged`: any weak add keeps the old memory in gamma;
  - `om_add_weak_aligned_write_sound`: premise `o mod modu = (lo+rem) mod modu`;
  - `om_add_weak_isotropic_write_sound`: requires `v` isotropic.
  No statement covers `om_add true` with other `rem`/`modu`.
  `offsetmap-verified/rocq/OffsetmapWrite.v:505-510` `offsetmap-verified/rocq/OffsetmapWrite.v:871-874`
  `offsetmap-verified/rocq/OffsetmapWrite.v:886-892` `offsetmap-verified/rocq/OffsetmapWrite.v:907-914`
- [C81] `om_update`: `om_update_wf` (wf and size) and `om_update_sound`, an over-approximation: a
  `Value m'` exists whose gamma contains `mem_write_slice M o size cw`, under the premises of [C77] plus
  `gamma_v le size v cw`. `om_update_weak_unchanged` (old memory kept) requires `exact = false` or a weak
  validity.
  `offsetmap-verified/rocq/OffsetmapWrite.v:1087-1090` `offsetmap-verified/rocq/OffsetmapApi.v:162-172`
  `offsetmap-verified/rocq/OffsetmapWrite.v:1171-1176`
- [C82] `om_update_under`: `om_update_under_wf`, the equation `om_update_under_overlap_unchanged`
  (`TrOverlap` gives `Value m`), and `om_update_under_sound_exact`. The latter is an over-approximation
  limited to `exact = true`, non-weak validity and `trim_by_validity = TrSet [o]`. No audited statement
  has an under-approximation shape.
  `offsetmap-verified/rocq/OffsetmapWrite.v:1210-1212` `offsetmap-verified/rocq/NegativeWitnesses.v:186-195`
  `offsetmap-verified/rocq/Extract.v:164-166`
- [C83] `om_update_imprecise_everywhere`: wf, and `om_update_imprecise_everywhere_sound`, which concludes
  that both `M` and `mem_write_slice M o w cw` are in the result's gamma, with premise
  `valid_access validity o w`.
  `offsetmap-verified/rocq/OffsetmapWrite.v:1252-1261`
- [C84] `om_copy_slice`: `om_copy_slice_wf` and `om_copy_slice_sound`, an over-approximation of the
  shifted memory `fun p => M (p + start)`, with premises `0 <= start <= stop < om_size m`.
  `offsetmap-verified/rocq/OffsetmapSlice.v:155-161`
- [C85] `om_paste_slice`: the equations `om_paste_slice_bottom` (IBot gives Bottom) and
  `om_paste_slice_invalid` (VInvalid gives Bottom); `om_paste_slice_wf`; and `om_paste_slice_sound`, an
  over-approximation with the extra premise `om_size src = size`. `api_om_copy_paste_sound` composes the
  copy and paste statements.
  `offsetmap-verified/rocq/OffsetmapSlice.v:237-244` `offsetmap-verified/rocq/OffsetmapSlice.v:553-562`
  `offsetmap-verified/rocq/OffsetmapApi.v:174-185`
- [C86] The 23 `vou_flags_*` operations are stated only against the flag layer, through `gamma_flags_bit`.
  `join`, `narrow`, `widen`, `merge_distinct_bits`, the three reductions and `unspecify_escaping_locals`
  each have a `*_sound` theorem; `link` and `meet` have the equations `link_eq_join` and
  `meet_eq_narrow`.
  `offsetmap-verified/rocq/VOrUninitFlags.v:186-188` `offsetmap-verified/rocq/VOrUninitFlags.v:200-202`
  `offsetmap-verified/rocq/VOrUninitFlags.v:207` `offsetmap-verified/rocq/VOrUninitFlags.v:213`
  `offsetmap-verified/rocq/VOrUninitFlags.v:225-227` `offsetmap-verified/rocq/VOrUninitFlags.v:232-234`
  `offsetmap-verified/rocq/VOrUninitFlags.v:240-243` `offsetmap-verified/rocq/VOrUninitFlags.v:266-270`
- [C87] The remaining flag operations:
  - `vou_flags_extract_bits`, `vou_flags_shift_bits` and `vou_flags_anisotropic_cast` are the identity
    and have only projection equations (`vou_flags_proj_*`), which equate an operation with the flags of
    the corresponding `VOrUninit` operation;
  - `vou_flags_make`, `vou_flags_is_initialized`, `vou_flags_is_noesc` and
    `vou_flags_is_indeterminate` are covered only by the accessor equation `vou_flags_make_accessors`;
  - `vou_flags_is_bottom` and `vou_flags_cardinal_zero_or_one` have only projection equations;
  - `vou_flags_is_included` has refl, trans, antisym, an exact equation `vou_flags_is_included_iff`
    against `gamma_flags_bit`, and a projection equation that assumes `vou_is_bottom v1 = false`;
  - `vou_flags_uninitialized` has the projection equation `vou_flags_uninitialized_proj` and
    `vou_flags_uninitialized_sound` (all-`CB_uninit` words satisfy `gamma_flags_word`);
  - `vou_flags_top` has the projection equation `vou_flags_top_proj` and `vou_flags_top_sound`
    (every concrete word satisfies `gamma_flags_word`);
  - `vou_flags_bottom` appears in no theorem.
  `offsetmap-verified/rocq/VOrUninitFlags.v:103-110` `offsetmap-verified/rocq/VOrUninitFlags.v:130-133`
  `offsetmap-verified/rocq/VOrUninitFlags.v:160-162` `offsetmap-verified/rocq/VOrUninitFlags.v:285-311`
  `offsetmap-verified/rocq/VOrUninitFlags.v:417-439`
  `offsetmap-verified/rocq/VOrUninitFlags.v:52-54` `offsetmap-verified/rocq/Extract.v:228-232`
  `offsetmap-verified/rocq/Extract.v:246-262`
- [C88] IntIntervalsExt operations:
  - `ival_in_to_ext`: no theorem of its own; the equation `trim_by_validity_ext_compat` states that
    `trim_by_validity_ext (ival_in_to_ext iv)` equals `trim_by_validity iv` (lines 329-331);
  - `itv_inject_itv`, `itv_link`, `itv_meet`: `*_wf` and `*_iff` (exact equations);
  - `itv_from_ival_size_ext` and `itv_from_ival_size_under_ext`: sound/under_sound, `set_exact` and
    `under_incl_over`.
  `offsetmap-verified/rocq/IntIntervalsExt.v:36-40` `offsetmap-verified/rocq/IntIntervalsExt.v:67-102`
  `offsetmap-verified/rocq/IntIntervalsExt.v:201-205` `offsetmap-verified/rocq/IntIntervalsExt.v:234-237`
- [C89] `trim_by_validity_ext`: compat, wf, sound (over-approximation of the accessed offsets), bounds
  preserved, and non-overlap completeness. `om_trim_by_validity_ext`: `om_trim_by_validity_ext_sound` and
  `om_trim_by_validity_ext_imprecise_align`.
  `offsetmap-verified/rocq/IntIntervalsExt.v:329-331` `offsetmap-verified/rocq/IntIntervalsExt.v:371-375`
  `offsetmap-verified/rocq/IntIntervalsExt.v:414-418` `offsetmap-verified/rocq/IntIntervalsExt.v:472-476`
  `offsetmap-verified/rocq/IntIntervalsExt.v:488-492`
- [C90] Parametric helpers with no statement of their own:
  - `om_extract_bits_bounds` and `om_merge_bits_offset` have range `Lemma`s that no `Print Assumptions`
    line names; both are called by `om_extract_and_stitch_step`, so they are covered only through
    `om_extract_and_stitch_sound`;
  - `om_extract_and_stitch_step` is called by the stitch loop and is likewise covered only through
    `om_extract_and_stitch_sound`.
  `offsetmap-verified/rocq/OffsetmapParam.v:46-69` `offsetmap-verified/rocq/OffsetmapParam.v:747-761`
  `offsetmap-verified/rocq/OffsetmapParam.v:772` `offsetmap-verified/rocq/Extract.v:286-302`
- [C91] Parametric functions with audited statements:
  - `om_realign`: five arithmetic statements;
  - `om_is_above`: zero_l/zero_r/adjacent_antisym;
  - `om_normalize_rem_modu`: `om_normalize_rem_modu_spec` (exact equation returning `(0, 1)` when
    `v_iso v = true` and `(rem, modu)` otherwise);
  - `om_copy_node_params` and `om_subspan_params`: `*_spec`;
  - `om_are_mergeable_nodes`: `om_are_mergeable_nodes_sound`.
  `offsetmap-verified/rocq/OffsetmapParam.v:281-341` `offsetmap-verified/rocq/OffsetmapParam.v:422-424`
  `offsetmap-verified/rocq/OffsetmapParam.v:441-449`
  `offsetmap-verified/rocq/OffsetmapParam.v:477-487` `offsetmap-verified/rocq/OffsetmapParam.v:503-513`
- [C92] `om_is_included_node_step` (refl/trans_same_span/sound), `om_extract_and_stitch` (sound) and
  `om_find_slice_fold` (sound) take `v_sem_laws ops sem` as a premise; the soundness shapes are
  over-approximations stated through `gamma_param_span`.
  `offsetmap-verified/rocq/OffsetmapParam.v:597-602` `offsetmap-verified/rocq/OffsetmapParam.v:1073-1089`
  `offsetmap-verified/rocq/OffsetmapParam.v:1213-1222`
- [C93] `om_merge_node_generic` and `om_merge_node_decision` have no theorem of their own. They are
  covered through `om_merge_node_upper_sound`, `om_merge_node_join_sound`,
  `om_merge_node_narrow_reinterpret_sound` and `om_merge_node_narrow_generic_sound`, which assume
  `v_sem_laws` plus hypotheses about `merge_v`. The generic-narrow statement also assumes that equal
  periods imply full windows or two isotropic values.
  `offsetmap-verified/rocq/OffsetmapParamOps.v:149-165` `offsetmap-verified/rocq/OffsetmapParamOps.v:256-267`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:322-337` `offsetmap-verified/rocq/OffsetmapParamOps.v:361-379`
- [C94] `om_widen_node_step`: `om_widen_node_step_sound`. `om_weak_update_node_step`:
  `om_weak_update_node_step_preserves_old`, and `om_weak_update_node_step_covers_write` with premise
  `w_off mod size = (offset+rem) mod size` and a condition on `once`.
  `offsetmap-verified/rocq/OffsetmapParamOps.v:276-293` `offsetmap-verified/rocq/OffsetmapParamOps.v:513`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:605-620`
- [C95] `om_tr_offset_approximates`: no theorem of its own; the equation
  `om_update_under_approx_exact_iff` relates it to `om_update_under_approx`. `om_update_under_approx`
  also has `_overlap` (equation) and `_false_exact` (a false answer implies each covered offset is in the
  ival and is a valid access).
  `offsetmap-verified/rocq/OffsetmapParamOps.v:796-797` `offsetmap-verified/rocq/OffsetmapParamOps.v:803-806`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:818-823`
- [C96] `om_copy_slice_plan`: `om_copy_slice_plan_sound` and `om_copy_slice_plan_zero` (exact equation
  returning `CopyEmpty` at size 0 for non-invalid validity and non-empty offsets). `om_paste_slice_plan`:
  `_bottom_safe`, `_invalid_bottom`, `_sound` and `om_paste_slice_plan_exact_flag` (exact equation
  `e = exact && negb (is_weak_validity validity)` on `PasteExactOffsets`/`PasteExactStride`). These are
  statements about plans (offset parameters), not about offsetmap values.
  `offsetmap-verified/rocq/OffsetmapParamOps.v:862-868` `offsetmap-verified/rocq/OffsetmapParamOps.v:946-947`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:952-953` `offsetmap-verified/rocq/OffsetmapParamOps.v:969-974`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:1010-1029` `offsetmap-verified/rocq/Extract.v:315-320`
- [C97] No `.v` file of the stage opens a `Section` or declares a `Variable`, `Hypothesis`, `Context`,
  `Parameter` or `Axiom` (a line-start search found none). Parametricity is by explicit arguments, such
  as the `v_ops` record, and the assumptions of the parametric layer are explicit premises such as
  `v_sem_laws`. The Extract.v header states that the core theorems must print no axioms.
  `offsetmap-verified/rocq/OffsetmapParam.v:17-29` `offsetmap-verified/rocq/Extract.v:11-15`
- [C98] The CompCert bridge statements (31 `Print Assumptions` lines) relate CompCert `Mem` operations to
  offsetmap gammas. `compcert_mem_store_int_sound` restricts the chunk to bool/int8/int16/int32, and
  `c99_load_int32_sound` is one of the load statements that the header allows to depend on 4
  Stdlib.Reals axioms.
  `offsetmap-verified/rocq/Extract.v:195-225` `offsetmap-verified/rocq/OffsetmapCompCertBridge.v:636-649`
  `offsetmap-verified/rocq/OffsetmapCompCertBridge.v:1078-1087` `offsetmap-verified/rocq/Extract.v:11-15`

## 5. Fidelity to upstream

- [C99] Transcriptions on flags agree with the upstream bit encoding (flag value 2 = init, 1 = noesc):
  - `vou_join` returns the other operand when one satisfies `vou_is_bottom`, and otherwise combines
    flags like `land`, i.e. init AND init and esc OR esc;
  - `vou_narrow` combines flags like `lor`, i.e. init OR init and esc AND esc.
  `offsetmap-verified/rocq/VOrUninit.v:1603-1610` `offsetmap-verified/rocq/VOrUninit.v:1986-1990` `upstream:src/kernel/services/abstract_interp/cvalue.ml:721-729`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:703-709`
- [C100] Both reductions agree case by case with the flags and values produced by upstream's `meet` and
  `narrow` against the constants it uses:
  - `vou_reduce_by_initializedness` matches `meet v (C_init_esc top)` / `meet v (C_uninit_noesc bottom)`;
  - `vou_reduce_by_danglingness` matches `narrow v (C_init_esc bottom)` / `narrow v (C_uninit_noesc top)`.
  `offsetmap-verified/rocq/VOrUninit.v:2498-2510` `upstream:src/kernel/services/abstract_interp/cvalue.ml:887-897`
- [C101] `vou_cardinal_zero_or_one` follows upstream's case split:
  - init-noesc defers to the value;
  - init-esc and uninit-noesc are true only for a bottom value;
  - uninit-esc is false.
  `offsetmap-verified/rocq/VOrUninit.v:2457-2467` `upstream:src/kernel/services/abstract_interp/cvalue.ml:794-798`
- [C102] `vou_flags_reduce_by_initializedness` and `vou_flags_reduce_by_danglingness` have identical bodies:
  true gives `(true, esc)` and false gives `(init, false)`. This agrees with the flag part of both
  upstream reductions, which coincide on flags.
  `offsetmap-verified/rocq/VOrUninitFlags.v:92-98` `upstream:src/kernel/services/abstract_interp/cvalue.ml:887-897`
- [C103] Recorded difference (negative witness `refute_buggy_v_or_uninit_widen`): `buggy_vou_widen`
  models upstream `widen`, which takes the flags of `t2` only. The stage's `vou_widen` instead joins both
  flag sets, and its spec `vou_widen_spec` has no inclusion premise, following the lattice comment that
  widen over-approximates join.
  `offsetmap-verified/rocq/NegativeWitnesses.v:261-276` `upstream:src/kernel/services/abstract_interp/cvalue.ml:714-715`
  `upstream:src/kernel/services/abstract_interp/offsetmap_lattice_with_isotropy.ml:21-24`
- [C104] Candidate about the scope of [C103]. The widen witness uses `v1 = (false,false,VZero)` and
  `v2 = vou_singleton 1`, where `v1` is not included in `v2`. Upstream offsetmap `widen` replaces `v2`
  by `join v1 v2` when `v1` is not included, and a comment there says the widening operations require
  inclusion. The witness does not show which upstream caller reaches `V_Or_Uninitialized.widen` with
  non-included arguments.
  `offsetmap-verified/rocq/NegativeWitnesses.v:287-288` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1260-1265`
- [C105] Recorded difference (`refute_buggy_paste_slice_bottom`, `refute_buggy_paste_slice_invalid_zero`):
  - upstream `paste_slice` returns `Value dst` for size 0 before any validity check, and computes
    `min_max_r_mod offsets` before any emptiness check;
  - `om_paste_slice` checks `VInvalid` and `IBot` before size 0;
  - the model `buggy_paste_slice` delegates every `IRange` case to `om_paste_slice`, so it differs from
    the stage's function only on size 0 and `IBot`.
  `offsetmap-verified/rocq/OffsetmapSlice.v:204-212` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2018-2023`
  `offsetmap-verified/rocq/NegativeWitnesses.v:53-63`
- [C106] Recorded difference (`refute_buggy_update_under_overlap`):
  - upstream `update_under` performs a topified write over `TrOverlap`, because
    `update_aux_tr_offsets_approximates` is false for `Overlap`;
  - `om_update_under` returns `Value m`;
  - the parametric `om_tr_offset_approximates` returns true for `TrOverlap`.
  `offsetmap-verified/rocq/OffsetmapWrite.v:980` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1793-1795`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1809-1817` `offsetmap-verified/rocq/OffsetmapParamOps.v:778-780`
- [C107] The model `buggy_update_under` matches upstream only partly:
  - it returns `Value m` for every non-singleton `TrSet` and for every `TrInterval`;
  - upstream `update_under` writes intervals that it does not consider approximated;
  - the refutation exercises only the `TrOverlap` branch.
  `offsetmap-verified/rocq/NegativeWitnesses.v:155-163` `offsetmap-verified/rocq/NegativeWitnesses.v:206-216`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1881-1888`
- [C108] Recorded difference (`refute_buggy_straddling_weak_isotropic_shortcut`): the model
  `buggy_straddling_weak_update_step` is described as upstream after a stage-side change to
  `new_node_size`. It computes `new_node_size` through `om_subspan_params`, whereas upstream line 1666
  computes `write_max - new_offset`. It is therefore a model of a variant, not of the upstream text.
  `offsetmap-verified/rocq/OffsetmapParamInst.v:412-431` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1666`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1683-1684`
- [C109] Every negative witness refutes a Rocq definition named `buggy_*` against a spec written by the
  stage (`paste_slice_spec`, `update_under_spec`, `vou_widen_spec`, `om_add_weak_isotropic_spec`); none
  executes upstream OCaml.
  `offsetmap-verified/rocq/NegativeWitnesses.v:71-93` `offsetmap-verified/rocq/NegativeWitnesses.v:170-195`
  `offsetmap-verified/rocq/NegativeWitnesses.v:269-276` `offsetmap-verified/rocq/NegativeWitnesses.v:368-380`
- [C110] Candidate (hand evaluation of the stage's definitions, not a proved statement), for
  `le = true`.
  Inputs:
  - `m1 = [mk_slice 0 7 0 1 vou_zero]`;
  - `m2 = [mk_slice 0 3 0 1 vou_zero; mk_slice 4 7 4 8 (true,false,VInt (Some 1) (Some 2) 0 1)]`,
    which is well formed with `abs_rem = 0`.
  The all-`CB_bit false` memory is in both gammas, taking `n = 1` for the only window `w0 = 0`.
  Evaluation:
  - `sweep2_ob` splits `m1` at bit 3;
  - `slice_narrow` takes its third branch (`s1` isotropic, the moduli differ);
  - `v_scalar_narrow VZero (VInt (Some 1) (Some 2) 0 1)` is `VBot` because `bound_le_b (Some 1) 0` is
    false;
  - the result has flags `(true,false)`, so `om_narrow m1 m2 = Bottom`.
  Upstream `narrow` reinterprets a value that is neither isotropic nor fitting before narrowing.
  `offsetmap-verified/rocq/OffsetmapLattice.v:51-56` `offsetmap-verified/rocq/OffsetmapLattice.v:1585-1605`
  `offsetmap-verified/rocq/VOrUninit.v:1980-1981` `offsetmap-verified/rocq/VOrUninit.v:1403-1404`
  `offsetmap-verified/rocq/VOrUninit.v:1986-1990` `offsetmap-verified/rocq/VOrUninit.v:177-181`
  `offsetmap-verified/rocq/OffsetmapSpec.v:73-82`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1144-1155` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1186-1192`
- [C111] `om_narrow` is not covered for non-isotropic slices: its only audited soundness statement
  requires all slices isotropic, so the case of [C110] is outside every audited statement. Upstream
  Cvalue `narrow` also returns `Bottom` when a node narrow yields bottom, but only after
  `f_aux_merge_generic` has reinterpreted the values.
  `offsetmap-verified/rocq/OffsetmapLattice.v:1936-1941` `upstream:src/kernel/services/abstract_interp/cvalue.ml:940-951`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1235-1236`
- [C112] Candidate: `slice_join` topifies both values when neither is isotropic and the periods or
  alignments differ. Upstream `f_aux_merge_generic` reinterprets them with `extract_bits_and_stitch`, and
  so does the parametric `om_merge_node_generic`, so the list layer and the parametric layer implement
  join differently.
  `offsetmap-verified/rocq/OffsetmapLattice.v:1113-1114` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1146-1165`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:30-38`
- [C113] Candidate: `slice_join` and `slice_narrow` never apply `vou_anisotropic_cast` to the merged
  value, whereas upstream `f_aux_merge_generic` and `f_aux_merge_join` do.
  `offsetmap-verified/rocq/OffsetmapLattice.v:1105-1112` `offsetmap-verified/rocq/OffsetmapLattice.v:1585-1605`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1136`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1194`
- [C114] Candidate: `om_update` and `om_update_under` do not apply `vou_anisotropic_cast` to `v`;
  upstream `update_aux` and `update_under` apply `V.anisotropic_cast ~size` first.
  `offsetmap-verified/rocq/OffsetmapWrite.v:949-968` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1861`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1879`
- [C115] Candidate: on `TrInterval`, `om_update` writes weakly (`om_add false` in a loop) whatever the
  value of `exact`, with a step cap of `min (max 0 plevel) 1000` and no `period = size` exception.
  Upstream passes `~exact` to `update_itvs`, takes that path when `number <= plevel || period = size`,
  and has no cap of 1000.
  `offsetmap-verified/rocq/OffsetmapWrite.v:957-965` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1819-1824`
- [C116] Candidate on `VEmpty` and size 0:
  - `trim_by_validity` returns `TrInvalid` for any size `<= 0` and for `VEmpty` (no `validity_bounds`),
    so `om_update` returns `Bottom` there;
  - upstream `reduce_offset_by_validity` returns `Set []` for `Empty`, and for size 0 under `Known`,
    `Unknown` or `Variable` (`Invalid` is matched first and gives `Invalid`); `update` then returns the
    map unchanged.
  `offsetmap-verified/rocq/TrOffset.v:86-89` `offsetmap-verified/rocq/TrOffset.v:48`
  `offsetmap-verified/rocq/OffsetmapWrite.v:954` `upstream:src/kernel/services/abstract_interp/tr_offset.ml:29-30`
  `upstream:src/kernel/services/abstract_interp/tr_offset.ml:45-50` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1846-1851`
- [C117] Candidate: `trim_by_validity` returns `TrSet` only as the singleton `[lo]`, and a multi-element
  range becomes `TrInterval` or `TrOverlap`, whereas upstream returns `Set l` for any small set. The
  `TrSet l` branches of `om_update`, `om_update_under` and `om_paste_slice` (the non-singleton case) are
  thus not reached through `trim_by_validity`.
  `offsetmap-verified/rocq/TrOffset.v:104-106` `upstream:src/kernel/services/abstract_interp/tr_offset.ml:35-36`
  `offsetmap-verified/rocq/OffsetmapWrite.v:956` `offsetmap-verified/rocq/OffsetmapSlice.v:220-221`
- [C118] Candidate: under a weak validity (`VVariable true ...`), `om_update_under` still writes with
  `eff_exact = false`, while upstream `update_under` returns `Value t` unchanged. The parametric
  `om_update_under_approx` does test `is_weak_validity`, so the two exported routes disagree.
  `offsetmap-verified/rocq/OffsetmapWrite.v:977-990` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1881-1884`
  `offsetmap-verified/rocq/OffsetmapParamOps.v:789-790`
- [C119] Candidate on `vou_merge_distinct_bits`:
  - when either operand satisfies `vou_is_bottom`, it returns `vou_bottom` regardless of
    `conflate_bottom`;
  - when only the value part is `VBot` and `conflate_bottom` is false, it returns the other value part;
  - upstream returns bottom only when `conflate_bottom` holds, and `topify (join acc value)` otherwise.
  `offsetmap-verified/rocq/VOrUninit.v:791-798` `upstream:src/kernel/services/abstract_interp/cvalue.ml:624-631`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:851-854`
- [C120] Candidate: `vou_anisotropic_cast` topifies a non-isotropic value only when `size <= 0`; upstream
  `anisotropic_cast` returns `top_int` when `all_values ~size v` holds, which includes every value at
  size 0 and any ival that covers all `size`-bit values.
  `offsetmap-verified/rocq/VOrUninit.v:195-198` `upstream:src/kernel/services/abstract_interp/cvalue.ml:636-646`
- [C121] Candidate: `vou_shift_bits` has no size argument and leaves `VTop` unchanged. Upstream
  `shift_bits` first restricts a `top_int` to the `size`-bit range, then scales it by `2^offset`.
  `offsetmap-verified/rocq/VOrUninit.v:590-599` `upstream:src/kernel/services/abstract_interp/cvalue.ml:615-622`
- [C122] Candidate on coalescing:
  - `slices_can_coalesce` requires `sl_rem s2 = 0`, whereas upstream `are_mergeable_nodes` also merges
    when the left value has `cardinal_zero_or_one`;
  - the parametric `om_are_mergeable_nodes` keeps that disjunct;
  - canonical list forms can therefore split where upstream merges.
  `offsetmap-verified/rocq/OffsetmapSpec.v:49-53` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:567-572`
  `offsetmap-verified/rocq/OffsetmapParam.v:494-501`
- [C123] Candidate: `om_is_same_value` is a `forallb` over all slices and can be true for a map of
  several slices; upstream `is_same_value` returns false for any tree that is not a single node.
  `offsetmap-verified/rocq/OffsetmapSpec.v:147-148` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1901-1905`
- [C124] Candidate: `om_create_isotropic` topifies a non-isotropic value, while upstream
  `create_isotropic` asserts that the value is isotropic.
  `offsetmap-verified/rocq/OffsetmapSpec.v:131-133` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2095-2101`
- [C125] Candidate on read limits:
  - `om_find` reads at most 256 interval steps and beyond that falls back to `om_find_imprecise` over
    the hull, whereas upstream `read` on `Interval` has no such cap;
  - `om_find` returns `vou_bottom` where upstream returns `` `Bottom ``;
  - `om_find_single` falls back to `read_slices_stitch` with fuel 256.
  `offsetmap-verified/rocq/OffsetmapRead.v:769-776` `offsetmap-verified/rocq/OffsetmapRead.v:264-270`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1481-1496`
- [C126] Candidate on signatures:
  - `om_find_imprecise` takes an `int_intervals` where upstream `find_imprecise` takes a validity;
  - `om_copy_slice` takes `start`/`stop` bit bounds where upstream `copy_slice` takes a validity and an
    offsets ival.
  `offsetmap-verified/rocq/OffsetmapRead.v:32-37` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2128-2134`
  `offsetmap-verified/rocq/OffsetmapSlice.v:33-36` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1563-1573`
- [C127] Candidate on `om_paste_slice`:
  - it has no single-node fast path, whereas upstream calls `update` when `src` is one aligned node;
  - its interval loop joins exact pastes regardless of `exact`, capped at 256 steps, then falls back to
    `om_find_imprecise_everywhere src`;
  - upstream `paste_slice_not_contiguous` instead computes `exact` per call from the validity and
    chooses its own imprecise read.
  `offsetmap-verified/rocq/OffsetmapSlice.v:222-231` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2030-2035`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1964` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:1982`
- [C128] Candidate: `om_update_imprecise_everywhere` performs a weak add of `vou_topify v` over the
  validity range, whereas upstream writes `topify (join v_old value)` on each node.
  `offsetmap-verified/rocq/OffsetmapWrite.v:1000` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2171`
- [C129] Candidate: `itv_diff IItvTop IItvTop` is `IItvBot`, because the `_, IItvTop` case comes before
  `IItvTop, IItvList`; upstream `diff Top Top` is `Top`. The Rocq result is the exact difference.
  `offsetmap-verified/rocq/IntIntervals.v:749-756` `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2598`
- [C130] Candidate on interval conversion:
  - `itv_from_ival_size` enumerates at most 64 offsets (`itv_enum_limit`) and otherwise returns the
    hull, or Top when unbounded;
  - `itv_from_ival_size_under` returns Bot where the over-approximation would use the hull;
  - upstream builds the over-approximation with `update_aux`, and its under-approximation uses
    `update_aux_tr_offsets_approximates`.
  `offsetmap-verified/rocq/IntIntervals.v:807` `offsetmap-verified/rocq/IntIntervals.v:861-891`
  `upstream:src/kernel/services/abstract_interp/offsetmap.ml:2736-2752`

## 6. Limits of what is proved

- [C131] Every offsetmap read/write soundness statement requires `0 <= o` and `o + size <= om_size m`.
  `valid_access` mentions only `validity_bounds`, and no statement links `om_size m` to the validity, so
  the caller must establish that the map is at least as large as the valid range.
  `offsetmap-verified/rocq/TrOffset.v:54-59` `offsetmap-verified/rocq/OffsetmapRead.v:883-884`
  `offsetmap-verified/rocq/OffsetmapSlice.v:558-559`
- [C132] Binary lattice statements require `om_size m1 = om_size m2`. For maps of different sizes,
  `sweep2_map` stops when either list runs out, `sweep2_ob` returns `Bottom`, and no statement describes
  the result.
  `offsetmap-verified/rocq/OffsetmapLattice.v:14-42` `offsetmap-verified/rocq/OffsetmapLattice.v:1308-1310`
- [C133] Many value statements require `0 < w`. Because width-0 gammas are vacuous ([C23]), a caller
  reading or writing 0 bits gets no information from them.
  `offsetmap-verified/rocq/VOrUninit.v:341-342` `offsetmap-verified/rocq/VOrUninit.v:1915-1917`
- [C134] No audited statement shows that `om_update_under` under-approximates. A caller using it for
  reduction must rely on `om_update_under_overlap_unchanged` and the single-offset over-approximation
  alone.
  `offsetmap-verified/rocq/OffsetmapWrite.v:1210-1227` `offsetmap-verified/rocq/Extract.v:164-166`
- [C135] Weak writes are only partly covered:
  - `om_update` is stated to keep the old memory only when `exact = false` or the validity is weak,
    although its `TrInterval` path writes weakly in every case;
  - `om_paste_slice_sound` has no conjunct keeping the old destination memory on weak pastes.
  `offsetmap-verified/rocq/OffsetmapWrite.v:1171-1176` `offsetmap-verified/rocq/OffsetmapSlice.v:553-562`
- [C136] The parametric files do not import OffsetmapSpec, OffsetmapLattice, OffsetmapRead,
  OffsetmapWrite or OffsetmapSlice, so no theorem there relates the parametric node functions to the
  list-based `om_*` functions; the two layers are exported side by side.
  `offsetmap-verified/rocq/OffsetmapParam.v:2` `offsetmap-verified/rocq/OffsetmapParamOps.v:2`
  `offsetmap-verified/rocq/OffsetmapParamInst.v:2-4`
- [C137] The parametric instance `vou_v_ops` fixes the endianness of `vop_extract_bits` to `true`, and its
  `vop_shift_bits` ignores the size argument. Statements instantiated with it therefore say nothing
  about big-endian extraction through `v_ops`.
  `offsetmap-verified/rocq/OffsetmapParamInst.v:25-26`
- [C138] `om_update` takes `le` but its body never uses it, and the written word is placed by bit index
  alone. Only the soundness statement, through `gamma_v le`, ties `le` to the encoding of `v`.
  `offsetmap-verified/rocq/OffsetmapWrite.v:949-968` `offsetmap-verified/rocq/OffsetmapApi.v:162-171`
- [C139] Extraction realises the number types (shared identically by `Extract.v` and `ExtractDiff.v`):
  - `positive`, `Z` and `N` become `Zarith_shim.z`, with constructors and case functions mapped to shim
    functions (for example `Zneg` to `z_opp`, `Zpos` to the identity);
  - `nat` becomes OCaml `int`, with successor `Stdlib.succ`;
  - `comparison` becomes `int`.
  `offsetmap-verified/rocq/Extract.v:332-352` `offsetmap-verified/rocq/ExtractDiff.v:24-44`
- [C140] `Extract Inlined Constant` realises Z, Pos and N functions by shim functions, among them:
  - `Z.div` and `Z.modulo` by `z_fdiv` and `z_fmod`;
  - `Z.div2` by a shift;
  - `Pos.sub` by `max 1 (a - b)`;
  - `Pos.div2` by `max 1 (a asr 1)`;
  - `N.sub` by `max 0 (a - b)`.
  Their agreement with the Rocq definitions rests on `Zarith_shim`, which these sources do not contain.
  `offsetmap-verified/rocq/Extract.v:354-428` `offsetmap-verified/rocq/ExtractDiff.v:46-120`
- [C141] `Init.Nat.add` is realised as OCaml `(+)` on `int`, and loop fuel comes from `Z.to_nat` of a
  step count bounded by 256 or 1000 (or `256%nat` literal fuel). No statement bounds these ints apart from
  those caps.
  `offsetmap-verified/rocq/Extract.v:426` `offsetmap-verified/rocq/OffsetmapWrite.v:959-961`
  `offsetmap-verified/rocq/OffsetmapRead.v:269` `offsetmap-verified/rocq/OffsetmapRead.v:773-774`
- [C142] Comments in Extract.v disagree with the lines that follow them:
  - the header says 26 CompCert theorems, but 31 `Print Assumptions` lines follow;
  - it says 25 VOrUninitFlags theorems, but 35 lines follow;
  - it says 16 OffsetmapParam theorems, but 17 lines follow;
  - it says 14 OffsetmapParamOps theorems, but 16 lines follow;
  - the header's "19 discrete" plus "7 Mem.load" totals 26.
  `offsetmap-verified/rocq/Extract.v:194-225` `offsetmap-verified/rocq/Extract.v:227-262`
  `offsetmap-verified/rocq/Extract.v:285-302` `offsetmap-verified/rocq/Extract.v:304-320`
  `offsetmap-verified/rocq/Extract.v:11-15`
- [C143] Statements a reader might expect that are absent:
  - no precision or exactness statement for `om_find` on a singleton offset;
  - no completeness statement for `om_is_included` or `vou_is_included`;
  - no algebraic laws (commutativity, idempotence) for `om_join`;
  - no statement for `om_add` outside the four shapes of [C80].
  The audited list for these operations is only what [C60], [C72], [C73], [C77] and [C80] cite.
  `offsetmap-verified/rocq/Extract.v:121-168`
- [C144] The model's `VInt` gamma does not bound `n` to `w` bits ([C18]), and the CompCert bridge maps
  every `Fragment` to `CB_esc` ([C15]). Integer-overflow behaviour of stored values and pointer contents
  are therefore not distinguished by the stage's concretisation.
  `offsetmap-verified/rocq/VOrUninit.v:110-118` `offsetmap-verified/rocq/OffsetmapCompCertBridge.v:50-55`
