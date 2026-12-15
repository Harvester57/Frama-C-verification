# Specification digest: `model-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/model-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `model-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The whole-program state type `model` has the constructors `MBottom`, `MTop` and `MMap` of a list of
  (base_id, offsetmap) pairs; upstream `lmap` has `Bottom`, `Top` and `Map of M.t`, where `M` is a
  `Hptmap.Make_with_compositional_bool` tree. `model-verified/rocq/ModelTypes.v:750-753`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:535-538` `upstream:src/kernel/services/abstract_interp/lmap.ml:86-87`
- [C2] Bases are integers (`base_id`) read through an environment `model_env := base_id -> base_info`;
  `base_info` holds a `base_kind` (`BKNull`, `BKGlobal`, `BKLocal`, `BKFormal`, `BKLogic`, `BKAllocated`,
  `BKAbsolute`), a validity and a read-only flag, whereas upstream `Base.t` has the constructors `Null`,
  `Absolute`, `Var`, `Allocated` and `CLogic_Var`, whose sizes `bits_sizeof` reads from a C variable or
  logic type. `model-verified/rocq/ModelTypes.v:616-634` `upstream:src/kernel/services/abstract_interp/base.ml:152-158`
- [C3] `default_value` gives the variable kinds (`BKGlobal`, `BKLocal`, `BKFormal`, `BKLogic`) the value
  `vou_uninitialized` and `BKNull`, `BKAllocated`, `BKAbsolute` the value `vou_bottom`; `default_offsetmap`
  makes an isotropic offsetmap of that value sized by `size_from_validity`, or `Bottom` when there is no
  size. This follows `Cvalue.Default_offsetmap.default_offsetmap`. `model-verified/rocq/ModelTypes.v:688-698`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:973-985`
- [C4] Zones are `ZTop bs org` or `ZMap` of a sorted list of (base, int_intervals), the shape of
  `Map_lattice.Make_MapSet_Lattice` used by `Memory_zone`. `model-verified/rocq/ModelTypes.v:806-808`
  `model-verified/rocq/MemoryZone.v:1-11` `upstream:src/kernel/services/abstract_interp/memory_zone.ml:26-27`
- [C5] Bit and byte addresses share one type `addr_bits` (`ABTop bs org` or `ABMap` of (base, ival_in)),
  `addr_bytes` being a synonym; a `location` pairs an `addr_bits` with a `size_or_top` (`SValue n` or
  `STop`). `model-verified/rocq/ModelTypes.v:831-835` `model-verified/rocq/ModelTypes.v:851-858`
  `upstream:src/kernel/services/abstract_interp/locations.ml:69`
- [C6] `access_kind` has the four constructors `AKRead`, `AKWrite`, `AKObjectPointer` and `AKAnyPointer`, the
  access size being passed as a separate argument; upstream `Locations.access` has the same four
  constructors and `base_access` moves the size into `Base.Read`/`Base.Write`. `model-verified/rocq/ModelTypes.v:873-877`
  `upstream:src/kernel/services/abstract_interp/locations.ml:15` `upstream:src/kernel/services/abstract_interp/locations.ml:24-28`
- [C7] `Lmap_bitwise` is modelled over a value type `V` through an explicit record `lat_ops` (join, inclusion
  test, equality test, top, bottom, default, `lo_default_is_bottom`); states are `LMBBottom`, `LMBTop` or
  `LMBMap` of a list of (base, bit_offsetmap), and a `bit_offsetmap` is a list of inclusive intervals
  `(lo, hi, v)`; upstream is the functor `Make_bitwise (V: With_default)`. `model-verified/rocq/ModelTypes.v:886-894`
  `model-verified/rocq/ModelTypes.v:919-926` `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:84`
- [C8] `LmapParam` restates the `Lmap` top-level lattice over an abstract map type (`lmap_state M`) and the
  per-base decisions over abstract offsetmap and value types; `default_contents` has the four upstream
  constructors. `model-verified/rocq/LmapParam.v:31-47` `upstream:src/kernel/services/abstract_interp/lmap.ml:12-16`
- [C9] `LocationsExt` defines a second address type `addr_bits_ext` whose offsets are `ival_in_ext`, a
  location type `location_ext`, their own `wf_addr_ext`, `gamma_addr_ext`, `wf_loc_ext` and `gamma_loc_ext`
  (same shape as the `LocationsSpec` ones, `gamma_loc_ext` ignoring the size), and enumeration functions that
  take an explicit `plevel` argument. `model-verified/rocq/LocationsExt.v:323-330`
  `model-verified/rocq/LocationsExt.v:335-355` `model-verified/rocq/LocationsExt.v:818-824`
- [C10] The concrete semantics is a `cstate`: a liveness function `cs_live` and one bit-addressed memory per
  base `cs_mem`; `cs_read` and `cs_write` read and write slices of one base. `model-verified/rocq/ModelTypes.v:729-744`
- [C11] The `LocationsSpec` header states that `Bits.convert_absolute_addresses`,
  `Bits.remove_absolute_addresses` and `Base.final_empty_struct` are not modelled; upstream `Bits.inject` and
  `Bits.add` (on the NULL base) and `of_bytes` call `convert_absolute_addresses`, and `to_bytes` and
  `to_bytes_under` call `remove_absolute_addresses`. `model-verified/rocq/LocationsSpec.v:8-16`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:427-445`
- [C12] Offsetmaps and their operations (`offsetmap`, `om_update`, `om_paste_slice`, `gamma_offsetmap`) are
  imported from the sibling `OffsetmapVerified` library, not defined in this stage. `model-verified/rocq/LmapModel.v:15-16`
  `model-verified/rocq/LmapModel.v:1772-1774` `model-verified/rocq/LmapModel.v:2295-2297`
- [C13] Precise writes of `m_add_binding` use the constant precision level `model_plevel = 200`.
  `model-verified/rocq/LmapModel.v:27` `model-verified/rocq/LmapModel.v:1772-1774`
- [C14] Extraction is split into two files under identical directives: `Extract.v` exports the 57 Frama-C-facing
  operations called by the verified fork (`model-verified/rocq/Extract.v:619-688`), and `ExtractDiff.v` exports
  the full 168-identifier (167-operation plus `api_exported_ops`) differential harness surface
  (`model-verified/rocq/ExtractDiff.v:126-302`). Neither `Extraction` command exports any counterpart of upstream
  `filter_by_shape`, `fold`, `iter`, `cached_fold`, `cached_map`, `Cvalue.Model.uninitialize_blocks_locals` or
  `Cvalue.Model.cardinal_estimate`. `upstream:src/kernel/services/abstract_interp/lmap.ml:625-628`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:749-760` `upstream:src/kernel/services/abstract_interp/cvalue.ml:1037-1052`

## 2. Concretisation

- [C15] `gamma_model env le st cs` is `False` for `MBottom`, `True` for `MTop` (every concrete state), and
  for `MMap m` requires `gamma_base` of the bound-or-default offsetmap of every base `b >= 0`; negative base
  identifiers are unconstrained. `model-verified/rocq/ModelTypes.v:785-792`
- [C16] `gamma_base` is `True` for a base whose validity is `VInvalid`, whatever its liveness and memory.
  `model-verified/rocq/ModelTypes.v:776-780`
- [C17] For a base with another validity, `gamma_base` requires a non-`BKAllocated` base to be live, and a
  live base's memory to be in `gamma_offsetmap` of an `om` with `ob = Value om`; a dead allocated base
  satisfies both conjuncts with any memory, and a non-allocated base whose offsetmap is `Bottom` satisfies
  no concrete state. `model-verified/rocq/ModelTypes.v:776-783`
- [C18] `find_or_default` returns the bound offsetmap or `default_offsetmap (env b)`, so an unbound base of a
  `MMap` state is constrained by its default (uninitialized for variables, bottom otherwise).
  `model-verified/rocq/ModelTypes.v:756-761` `model-verified/rocq/ModelTypes.v:688-692`
- [C19] Bottom has an empty concretisation and top a full one: `gamma_model_bottom` and `m_bottom_empty` state
  `~ gamma_model ... MBottom cs`, `gamma_model_top` and `m_top_sound` state `gamma_model ... MTop cs` for
  every `cs`. `model-verified/rocq/ModelTypes.v:794-798` `model-verified/rocq/LmapModel.v:439-442`
- [C20] `gamma_zone (ZTop bs _) b p` is `bs_mem b bs` for every bit `p`, and `bs_mem b BSTop` is `0 <= b`;
  `gamma_zone (ZMap m) b p` requires a binding of `b` whose interval set contains `p`. The origin is not
  used. `model-verified/rocq/ModelTypes.v:818-822` `model-verified/rocq/ModelTypes.v:45-49`
- [C21] `z_bottom` is `ZMap []` and `z_top` is `ZTop BSTop 0`; `z_bottom_empty` states that no bit is in the
  bottom zone and `z_top_full` that every bit of every base `b >= 0` is in the top zone.
  `model-verified/rocq/MemoryZone.v:390-391` `model-verified/rocq/MemoryZone.v:413-416`
- [C22] `gamma_addr (ABTop bs _) b o` holds for every offset `o` of every base in `bs`; `gamma_loc l b o` is
  `gamma_addr (loc_addr l) b o` and does not read `loc_size l`. `model-verified/rocq/ModelTypes.v:845-849`
  `model-verified/rocq/ModelTypes.v:867-870`
- [C23] `ab_bottom` is `ABMap []` and `ab_top` is `ABTop BSTop 0`; `ab_bottom_empty` and `loc_bottom_empty`
  state empty concretisations, `ab_top_full` and `loc_top_full` full ones on `b >= 0`; `loc_bottom` pairs
  `ab_bottom` with the size `STop`, as upstream `Locations.bottom`. `model-verified/rocq/LocationsSpec.v:660-673`
  `model-verified/rocq/LocationsSpec.v:1199-1218` `upstream:src/kernel/services/abstract_interp/locations.ml:105-106`
- [C24] `gamma_lmb ops vle env m f` is `False` on `LMBBottom`, `True` on `LMBTop`, and on `LMBMap mm` requires,
  for every base `b >= 0` and bit `p` with `in_range env b p`, some `x` with `lmb_get ops env mm b p = Some x`
  and `vle (f b p) x`; bits outside `in_range` are unconstrained. `model-verified/rocq/LmapBitwise.v:643-645`
  `model-verified/rocq/LmapBitwise.v:671-680`
- [C25] `gamma_lmb_bottom` and `gamma_lmb_top` state the empty and full concretisations of `lmb_bottom` and
  `lmb_top`. `model-verified/rocq/LmapBitwise.v:801-807`
- [C26] The parametric `gamma_lmap_state` is `False` on `LMBottom`, `True` on `LMTop`, and the caller-supplied
  `gamma_m m s` on `LMMap m`. `model-verified/rocq/LmapParam.v:413-419`
- [C27] `possibly_valid env ak n b o` is defined as membership of `o` in the model's own
  `valid_offset env true ak n b`; it is tied to the offsetmap-level `valid_access` only by
  `valid_access_possibly_valid` (for `AKRead`, and for `AKWrite` on a base that is not read-only) and to
  `surely_valid` by `surely_valid_possibly`. `model-verified/rocq/LocationsSpec.v:1068-1070`
  `model-verified/rocq/LocationsSpec.v:1105-1110` `model-verified/rocq/LocationsSpec.v:1168-1169`
- [C28] `surely_valid` excludes writes to read-only bases and otherwise requires `in_validity_surely` of the
  base validity, or `AKAnyPointer` on a `BKNull` base at offset 0; `in_validity_surely` encodes upstream
  `Unknown (_, None, _)` as `VUnknown lo kh _` with `kh < lo`. `model-verified/rocq/LocationsSpec.v:1134-1150`
  `upstream:src/kernel/services/abstract_interp/base.ml:384-390`
- [C29] The read and write statements of `LmapModel` relate abstract values to concrete words through the
  imported `gamma_v le n v cw` and restrict the accessed slice with the imported
  `valid_access (env_validity env b) o n`. `model-verified/rocq/LmapModel.v:1755-1760`
  `model-verified/rocq/LmapModel.v:1950-1955`

## 3. Well-formedness

- [C30] `wf_model` is `True` on `MBottom` and `MTop`; on `MMap m` it requires sorted keys and `wf_binding` of
  every pair: `0 <= b`, `wf_offsetmap om`, and `size_from_validity (bi_validity (env b)) = Value (om_size om)`,
  so no base without a size can be bound. `model-verified/rocq/ModelTypes.v:763-771`
- [C31] `wf_env` requires, for every `b >= 0`, `wf_validity` of its validity, `b = base_null <-> bi_kind = BKNull`,
  and a `VVariable` validity only for `BKAllocated` bases; it constrains no negative identifier.
  `model-verified/rocq/ModelTypes.v:677-683`
- [C32] `wf_zone` requires `wf_bs` on `ZTop`, and on `ZMap` sorted keys, non-negative bases, well-formed and
  non-bottom interval sets; `wf_addr` has the same clauses with `ival_in` and `IBot`; `wf_loc` adds
  `0 <= n` for a size `SValue n`. `model-verified/rocq/ModelTypes.v:810-816` `model-verified/rocq/ModelTypes.v:837-843`
  `model-verified/rocq/ModelTypes.v:860-865`
- [C33] `wf_lmb` requires sorted keys and `wf_bound` of each binding (the base has a size `sz` and the
  offsetmap satisfies `wf_bo sz`: contiguous non-empty intervals covering `0 .. sz - 1`); it has no clause
  on the canonical form that `bo_canon` maintains (a stored offsetmap may equal the default).
  `model-verified/rocq/LmapBitwise.v:30-39` `model-verified/rocq/LmapBitwise.v:682-691` `model-verified/rocq/LmapBitwise.v:755-757`
- [C34] Preservation of `wf_model` is stated for `m_join`, `m_widen`, `m_narrow`, `m_merge`, `m_remove_base`,
  `m_filter_base`, `m_remove_variables`, `m_replace_base`, `m_add_indeterminate_binding`, `m_add_binding`,
  `m_reduce_*` and `m_paste_offsetmap`, each under `wf_model` of its state arguments plus `wf_loc`, `wf_vou`,
  `wf_addr` or `wf_offsetmap` where they apply, and none of these takes `wf_env`. `model-verified/rocq/Extract.v:254-304`
  `model-verified/rocq/LmapModel.v:672-673` `model-verified/rocq/LmapModel.v:1833-1835` `model-verified/rocq/LmapModel.v:2360-2362`
- [C35] `m_add_base_wf` needs the caller to supply `wf_binding env b om`, and `m_add_base_value_wf` needs
  `0 <= b`, `wf_vou v`, `0 <= size` and `size_from_validity ... = Value size`. `model-verified/rocq/LmapModel.v:1130-1131`
  `model-verified/rocq/LmapModel.v:1149-1152`
- [C36] `lmb_join_base_step_wf` concludes `wf_bo size bo` and `bo_is_default ops bo = false` for a result
  `Some bo`, i.e. canonicity of the per-base join step. `model-verified/rocq/LmapBitwiseExt.v:423-428`
- [C37] Several soundness statements take no well-formedness premise: `lmb_find_sound` (no `wf_lmb`, no
  `wf_zone`), `ab_cardinal_zero_or_one_sound` (no `wf_addr`), `lmb_is_included_base_step_sound` (no `wf_bo`),
  `api_bo_add_binding_ival_sound` (no `wf_bo`), and `m_find_base_sound` / `m_find_base_or_default_sound`
  (no `wf_model`). `model-verified/rocq/LmapBitwise.v:1074-1077` `model-verified/rocq/LocationsSpec.v:828-831`
  `model-verified/rocq/LmapBitwiseExt.v:522-527` `model-verified/rocq/ModelApi.v:693-704` `model-verified/rocq/LmapModel.v:401-418`
- [C38] The parametric statements take the laws of the abstract operations as explicit premises rather than
  section hypotheses: for example `lm_join_top_bot_sound` quantifies `m_equal` and `m_join` and assumes a
  transfer law for `m_equal` and an upper-bound law for `m_join`. A search of the `.v` files found no line
  starting with `Section`, `Hypothesis`, `Variable`, `Context`, `Axiom`, `Parameter` or `Admitted`, and the
  `lat_ops` comment states that the record is passed explicitly with no section variables.
  `model-verified/rocq/LmapParam.v:463-468` `model-verified/rocq/ModelTypes.v:884-885`
- [C39] The header of `Extract.v` requires every audited theorem to print "Closed under the global context",
  except the 7 `Mem.load` corollaries of `ModelCompCertBridge` (4 `Stdlib.Reals` axioms); the printed output
  is not part of the sources. `model-verified/rocq/Extract.v:11-15` `model-verified/rocq/ModelCompCertBridge.v:33-35`

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C40] `api_bs_union`, `api_bs_inter`: `api_bs_union_wf`, `api_bs_union_sound` (exact: membership iff
  membership in either set), `api_bs_inter_wf`, `api_bs_inter_sound` (over-approximation: a base of both
  sets is in the result); premises `wf_bs`. `model-verified/rocq/Extract.v:354-357` `model-verified/rocq/ModelApi.v:573-585`
- [C41] `api_bs_included`, `api_bs_intersects`: `api_bs_included_sound` (a `true` answer transfers membership,
  premise `wf_bs s1`) and `api_bs_intersects_sound` (a common member forces `true`); no completeness
  statement. `model-verified/rocq/Extract.v:358-359` `model-verified/rocq/ModelApi.v:587-593`
- [C42] `api_z_bottom`, `api_z_top`, `api_z_is_bottom`, `api_z_is_top`: `z_bottom_wf`, `z_top_wf`,
  `z_bottom_empty`, `z_top_full`, `z_is_bottom_sound` with `z_is_bottom_complete` (exact on a well-formed
  `ZMap`), and `z_is_top_sound` (a `true` answer gives the full concretisation on `b >= 0`; no completeness).
  `model-verified/rocq/Extract.v:20-26` `model-verified/rocq/MemoryZone.v:407-438`
- [C43] `api_z_inject`, `api_z_add`, `api_z_find`, `api_z_mem_base`, `api_z_get_bases`: exact
  characterisations `z_inject_iff`, `z_add_map_iff` (on `ZMap` only), `z_find_map_iff`, `z_mem_base_map_iff`,
  `z_mem_base_top_iff`, and over-approximations `z_add_sound`, `z_find_sound`, `z_mem_base_sound`,
  `z_get_bases_sound`, with their `*_wf`. `model-verified/rocq/Extract.v:27-39` `model-verified/rocq/MemoryZone.v:447-623`
- [C44] `api_z_of_bases`: `z_of_bases_wf`, `z_of_bases_iff` (exact: `In b l`, `0 <= b` and `bit_in_base`),
  `z_of_bases_covering`, `z_of_bases_covering_unknown` (NULL and size-less bases are covered at every bit)
  and `z_of_bases_precise` (no bit at or beyond the size of a sized non-NULL base). `model-verified/rocq/Extract.v:40-44`
  `model-verified/rocq/MemoryZone.v:749-798`
- [C45] `api_z_is_included`, `api_z_join`, `api_z_narrow`: `z_is_included_sound`, `z_is_included_refl`,
  `z_join_wf`, `z_join_sound` (over-approximation of the union), `z_join_included_l`, `z_narrow_wf`,
  `z_narrow_sound` (over-approximation of the intersection), re-exported as `api_z_is_included_sound` and
  `api_z_join_sound`; all under `wf_zone`. `model-verified/rocq/Extract.v:45-51` `model-verified/rocq/Extract.v:338-339`
  `model-verified/rocq/MemoryZone.v:821-1010`
- [C46] `api_z_diff`: `z_diff_wf`, `z_diff_sound` (a bit of `z1` outside `z2` is in the result) and
  `z_diff_reduce` (the result is within `z1`). `model-verified/rocq/Extract.v:52-54` `model-verified/rocq/MemoryZone.v:1072-1093`
- [C47] `api_z_intersects`, `api_valid_itvs`, `api_z_valid_intersects`: `z_intersects_sound` (a shared bit
  forces `true`), `z_intersects_map_iff` (exact on two `ZMap`), `api_valid_itvs_wf`, `api_valid_itvs_sound`
  (exact: iff `valid_bit`), `z_valid_intersects_sound` (a shared valid bit forces `true`),
  `z_valid_intersects_intersects` and `api_z_valid_intersects_sound`. `model-verified/rocq/Extract.v:55-58`
  `model-verified/rocq/Extract.v:340` `model-verified/rocq/Extract.v:360-361` `model-verified/rocq/MemoryZone.v:1165-1248`
- [C48] `api_z_filter_base`: `z_filter_base_wf`, `z_filter_base_sound`, `z_filter_base_reduce`, and the exact
  `z_filter_base_fin_iff` / `z_filter_base_map_iff`; on `ZTop BSTop` only the sound/reduce pair applies.
  `model-verified/rocq/Extract.v:59-63` `model-verified/rocq/MemoryZone.v:1275-1308`
- [C49] `api_z_link`: `z_link_wf` and `z_link_under` (re-exported as `api_z_link_under`), an under-approximation of
  the union (`gamma (z_link z1 z2) -> gamma z1 \/ gamma z2`); no statement says which bits of the union are kept.
  `model-verified/rocq/Extract.v:64-65` `model-verified/rocq/Extract.v:382` `model-verified/rocq/MemoryZone.v:1335-1337`
  `model-verified/rocq/ModelApi.v:719-723`
- [C50] `api_ab_bottom`, `api_ab_top`, `api_ab_inject`, `api_ab_add`: `ab_bottom_wf`, `ab_top_wf`,
  `ab_bottom_empty`, `ab_top_full`, `ab_inject_wf`, `ab_inject_iff` (exact), `ab_add_wf`, `ab_add_keep` and
  `ab_add_new` (over-approximation: old and added offsets stay). `model-verified/rocq/Extract.v:68-76`
  `model-verified/rocq/LocationsSpec.v:663-689` `model-verified/rocq/LocationsSpec.v:736-750`
- [C51] `api_ab_filter_base`: `ab_filter_base_wf`, `ab_filter_base_exact` (iff, excluding `ABTop BSTop`),
  `ab_filter_base_sound`, `ab_filter_base_reduce`. `model-verified/rocq/Extract.v:77-80` `model-verified/rocq/LocationsSpec.v:781-813`
- [C52] `api_ab_cardinal_zero_or_one`: `ab_cardinal_zero_or_one_sound`, soundness of a `true` answer only
  (two concretisations coincide and the base is not weak); no completeness and no `wf_addr` premise.
  `model-verified/rocq/Extract.v:81` `model-verified/rocq/LocationsSpec.v:828-831`
- [C53] `api_ab_map_ival`: well-formedness only (`api_ab_map_ival_wf`, under a premise that the mapped function
  preserves `wf_ival_in`). `model-verified/rocq/Extract.v:362` `model-verified/rocq/ModelApi.v:602-604`
- [C54] `api_ab_of_bytes`, `api_ab_to_bytes`, `api_ab_to_bytes_under`: `ab_of_bytes_iff` and
  `api_ab_of_bytes_sound` (exact scaling by 8), `ab_of_bytes_map_exact`, `ab_to_bytes_sound`
  (over-approximation: bit offset `o` gives byte `o / 8`), `ab_to_bytes_under_sound` (under-approximation:
  a byte offset `ob` of the result comes from bit offset `8 * ob`), with `*_wf`. `model-verified/rocq/Extract.v:82-88`
  `model-verified/rocq/Extract.v:341` `model-verified/rocq/LocationsSpec.v:866-909`
- [C55] `api_ab_intersects`: `ab_intersects_sound`: two well-formed addresses that both contain base `b`, at
  offsets `o1` and `o2` that need not be equal, force `true` (a shared base, not a shared offset); no
  completeness. `model-verified/rocq/Extract.v:89` `model-verified/rocq/LocationsSpec.v:944-946`
- [C56] `api_offset_for_validity`, `api_valid_offset`, `api_offset_is_in_validity`, `api_is_valid_offset`:
  `api_offset_for_validity_wf`, `valid_offset_wf`, `possibly_valid_bitfield`,
  `api_offset_for_validity_covers_surely` (surely valid offsets are in the bitfield result),
  `api_offset_is_in_validity_sound` and `api_is_valid_offset_sound` (a `true` answer gives
  `in_validity_surely` / `surely_valid` for every offset of the argument). `model-verified/rocq/Extract.v:90-93`
  `model-verified/rocq/Extract.v:363-366` `model-verified/rocq/ModelApi.v:606-623`
- [C57] `api_loc_bottom`, `api_loc_top`, `api_loc_make`, `api_loc_addr_bytes`: `loc_bottom_wf`, `loc_top_wf`,
  `loc_bottom_empty`, `loc_top_full`, `loc_make_wf` (well-formedness only for `loc_make`),
  `loc_addr_bytes_wf` and `loc_addr_bytes_sound` (over-approximation through `o / 8`).
  `model-verified/rocq/Extract.v:94-100` `model-verified/rocq/LocationsSpec.v:1204-1225`
- [C58] `api_loc_is_valid`: `loc_is_valid_sound` / `api_loc_is_valid_sound` conclude
  `surely_valid env ak n b o` for every concretisation, with premises `wf_loc` and `loc_size l = SValue n`.
  `model-verified/rocq/Extract.v:101` `model-verified/rocq/Extract.v:342` `model-verified/rocq/LocationsSpec.v:1320-1322`
- [C59] `api_loc_valid_part`: `loc_valid_part_wf`, `loc_valid_part_reduce` (the result is within the input)
  and `loc_valid_part_sound` (an offset that is `possibly_valid` at size `proj_size`, with `proj_size_top_zero`
  for `STop`, and a multiple of 8 when `bitfield = false`, is kept); re-exported as `api_loc_valid_part_sound`.
  `model-verified/rocq/Extract.v:102-104` `model-verified/rocq/Extract.v:119` `model-verified/rocq/Extract.v:343`
  `model-verified/rocq/LocationsSpec.v:1196-1197` `model-verified/rocq/LocationsSpec.v:1378-1382`
- [C60] `api_loc_cardinal_zero_or_one`, `api_loc_valid_cardinal_zero_or_one`: `loc_cardinal_zero_or_one_sound`
  and `loc_valid_cardinal_zero_or_one_sound`, soundness of a `true` answer only (uniqueness and non-weakness,
  the second restricted to `possibly_valid` concretisations). `model-verified/rocq/Extract.v:105-106`
  `model-verified/rocq/LocationsSpec.v:1404-1407` `model-verified/rocq/LocationsSpec.v:1442-1447`
- [C61] `api_loc_filter_base`: `loc_filter_base_wf`, `loc_filter_base_sound`, `loc_filter_base_reduce`.
  `model-verified/rocq/Extract.v:107-109` `model-verified/rocq/LocationsSpec.v:1482-1493`
- [C62] `api_loc_overlaps`: `loc_overlaps_sound` / `api_loc_overlaps_sound`: two accesses at one base that
  share a bit (and, with `partial`, differ in offset or size) force `true`; when a size is `STop` the
  premise on sizes is vacuous and the definition returns `true`. `model-verified/rocq/Extract.v:110`
  `model-verified/rocq/Extract.v:344` `model-verified/rocq/LocationsSpec.v:1554-1575`
- [C63] `api_loc_enumerate_bits`, `api_loc_enumerate_valid_bits`: `*_wf` and the over-approximations
  `loc_enumerate_bits_sound` and `loc_enumerate_valid_bits_sound` (every bit `o + k`, `0 <= k < n`, of a
  concretisation, `possibly_valid` for the second, is in the zone; with `STop` every `k`).
  `model-verified/rocq/Extract.v:111-112` `model-verified/rocq/Extract.v:115-116` `model-verified/rocq/LocationsSpec.v:1638-1641`
  `model-verified/rocq/LocationsSpec.v:1719-1723`
- [C64] `api_loc_enumerate_bits_under`, `api_loc_enumerate_valid_bits_under`: `*_wf` and
  `loc_enumerate_bits_under_sound` / `loc_enumerate_valid_bits_under_sound`, which state that a bit of the
  zone has a known size, a non-weak base and SOME concretisation `o` with `o <= p < o + n`.
  `model-verified/rocq/Extract.v:113-114` `model-verified/rocq/Extract.v:117-118` `model-verified/rocq/LocationsSpec.v:1677-1680`
  `model-verified/rocq/LocationsSpec.v:1761-1764`
- [C65] `api_addr_to_ext`, `api_loc_to_ext`: `addr_to_ext_wf`, `addr_to_ext_gamma` (exact: iff),
  `loc_to_ext_wf`, `loc_to_ext_gamma` (exact). `model-verified/rocq/Extract.v:122-125` `model-verified/rocq/LocationsExt.v:440-455`
- [C66] `api_loc_is_valid_ext`, `api_loc_valid_part_ext`, `api_loc_cardinal_zero_or_one_ext`,
  `api_loc_valid_cardinal_zero_or_one_ext`, `api_loc_filter_base_ext`, `api_loc_overlaps_ext`: the
  `*_ext_sound`, `*_ext_reduce` and `*_ext_wf` statements, with the shapes of their `LocationsSpec`
  counterparts, each soundness statement also re-exported as `api_loc_*_ext_sound` (`api_loc_is_valid_ext_sound`
  concludes `surely_valid`). `model-verified/rocq/Extract.v:126-135` `model-verified/rocq/Extract.v:377`
  `model-verified/rocq/Extract.v:383-387` `model-verified/rocq/LocationsExt.v:568-570`
  `model-verified/rocq/LocationsExt.v:630-634` `model-verified/rocq/LocationsExt.v:771-776`
  `model-verified/rocq/ModelApi.v:725-761`
- [C67] `api_loc_enumerate_bits_ext`, `api_loc_enumerate_valid_bits_ext`: over-approximations
  `loc_enumerate_bits_ext_sound` (re-exported as `api_loc_enumerate_bits_ext_sound`) and
  `loc_enumerate_valid_bits_ext_sound` (re-exported as `api_loc_enumerate_valid_bits_ext_sound`), plus
  `loc_enumerate_bits_ext_set_exact` (exact for one base with an explicit offset set and `0 < n`) and
  `loc_enumerate_bits_ext_nonperiodic_precision` (one closed example at `plevel 200`).
  `model-verified/rocq/Extract.v:136-137` `model-verified/rocq/Extract.v:140-145`
  `model-verified/rocq/Extract.v:378` `model-verified/rocq/Extract.v:389` `model-verified/rocq/LocationsExt.v:838-841`
  `model-verified/rocq/LocationsExt.v:922-926` `model-verified/rocq/LocationsExt.v:990-1010`
  `model-verified/rocq/ModelApi.v:770-775`
- [C68] `api_loc_enumerate_bits_under_ext`, `api_loc_enumerate_valid_bits_under_ext`: `*_wf` and the same
  existential shape as C64 (`exists n ... exists o, gamma_loc_ext l b o /\ o <= p < o + n`), re-exported as
  `api_loc_enumerate_bits_under_ext_sound` and `api_loc_enumerate_valid_bits_under_ext_sound`.
  `model-verified/rocq/Extract.v:138-139` `model-verified/rocq/Extract.v:142-143` `model-verified/rocq/Extract.v:388`
  `model-verified/rocq/Extract.v:390` `model-verified/rocq/LocationsExt.v:876-879`
  `model-verified/rocq/LocationsExt.v:966-969` `model-verified/rocq/ModelApi.v:763-768`
  `model-verified/rocq/ModelApi.v:777-783`
- [C69] `api_bo_create`, `api_bo_get`, `api_bo_map`, `api_bo_add`, `api_bo_add_iset`, `api_bo_join`: wf
  statements and the exact pointwise equations `bo_get_create` (`api_bo_create_get`), `bo_get_map`
  (`api_bo_map_get`), `bo_get_add`, `bo_get_add_iset` (`api_bo_add_iset_sound`), `bo_get_join`
  (`api_bo_join_sound`) (`api_bo_get` has no statement of its own beyond these).
  `model-verified/rocq/Extract.v:148-153` `model-verified/rocq/Extract.v:158-161`
  `model-verified/rocq/Extract.v:391-392` `model-verified/rocq/Extract.v:395-396`
  `model-verified/rocq/LmapBitwise.v:164-165` `model-verified/rocq/LmapBitwise.v:250-255`
  `model-verified/rocq/LmapBitwise.v:565-567` `model-verified/rocq/ModelApi.v:785-792`
  `model-verified/rocq/ModelApi.v:804-816`
- [C70] `api_bo_find_itv`, `api_bo_join_all`, `api_bo_find_iset`: over-approximations `bo_find_itv_sound`
  (`api_bo_find_itv_sound`), `bo_join_all_sound`, `bo_find_iset_sound` (`api_bo_find_iset_sound`), with
  `itvs_memb_spec`. `model-verified/rocq/Extract.v:154-157` `model-verified/rocq/Extract.v:393-394`
  `model-verified/rocq/LmapBitwise.v:322-385` `model-verified/rocq/ModelApi.v:794-802`
- [C71] `api_bo_is_included`: `bo_is_included_sound` (`api_bo_is_included_sound`) and `bo_is_included_refl`; the
  latter assumes `lo_is_included` reflexive, a law that `lat_laws` does not contain.
  `model-verified/rocq/Extract.v:162-163` `model-verified/rocq/Extract.v:397`
  `model-verified/rocq/LmapBitwise.v:586-604` `model-verified/rocq/ModelTypes.v:906-917`
  `model-verified/rocq/ModelApi.v:818-821`
- [C72] `api_bo_is_default`, `api_bo_canon`: `api_bo_is_default_sound` (a `true` answer means every value read
  equals `lo_default`) and `api_bo_canon_sound` (`Some bo'` implies `bo' = bo`). `model-verified/rocq/Extract.v:367-368`
  `model-verified/rocq/ModelApi.v:625-632`
- [C73] `api_lmb_bottom`, `api_lmb_top`, `api_lmb_empty`, `api_lmb_is_bottom`, `api_lmb_is_empty`:
  `lmb_bottom_wf`, `lmb_top_wf`, `lmb_empty_wf`, `gamma_lmb_bottom`, `gamma_lmb_top`, `gamma_lmb_empty`, and the
  exact `lmb_is_bottom_spec`, `lmb_is_empty_spec`. `model-verified/rocq/Extract.v:164-171` `model-verified/rocq/LmapBitwise.v:792-809`
- [C74] `api_lmb_default_bo`, `api_lmb_find_bo`, `api_lmb_get`: `api_lmb_default_bo_wf`, `api_lmb_default_bo_sound`,
  `api_lmb_find_bo_wf` (well-formedness only for `lmb_find_bo`), the exact equations `api_lmb_get_bound` and
  `api_lmb_get_unbound`, and `api_lmb_get_cover`. `model-verified/rocq/Extract.v:369-374` `model-verified/rocq/ModelApi.v:634-660`
- [C75] `api_zone_memb`, `api_loc_memb`: exact specifications `zone_memb_spec` and `loc_memb_spec` (the latter
  under `wf_loc`, against `loc_covers`). `model-verified/rocq/Extract.v:172` `model-verified/rocq/Extract.v:194`
  `model-verified/rocq/LmapBitwise.v:1599-1600`
- [C76] `api_lmb_add_binding`: `lmb_add_binding_wf`, `lmb_add_binding_weak_sound` (each bit keeps an
  approximation of its old value, or lies in the zone and approximates `v`) and
  `lmb_add_binding_exact_sound` (bits of the zone approximate `v`, other bits their old value), re-exported as
  `api_lmb_add_binding_exact_sound`, plus the `bool_lmb_*` instances; premises `lat_laws`, `wf_lmb`,
  `wf_zone` and `gamma_lmb` of the old state. `model-verified/rocq/Extract.v:173-175`
  `model-verified/rocq/Extract.v:347` `model-verified/rocq/LmapBitwise.v:986-1013`
- [C77] `api_lmb_find`: `lmb_find_sound` (over-approximation: for a bit of the zone that is in range, the
  answer is `Some x` above the concrete value), `lmb_find_top_state`, `lmb_find_top_zone`, `lmb_find_bottom`,
  re-exported as `api_lmb_find_sound`. `model-verified/rocq/Extract.v:176-179` `model-verified/rocq/Extract.v:345`
  `model-verified/rocq/LmapBitwise.v:1074-1104`
- [C78] `api_lmb_join`, `api_lmb_is_included`: `lmb_join_wf`, `lmb_join_sound_l`, `lmb_join_sound_r`
  (over-approximation of the union), `lmb_is_included_sound`, `lmb_is_included_refl` (needs reflexive
  `lo_is_included`), `api_lmb_join_sound`. `model-verified/rocq/Extract.v:180-184` `model-verified/rocq/Extract.v:346`
  `model-verified/rocq/LmapBitwise.v:1148-1149` `model-verified/rocq/LmapBitwise.v:1286-1329`
- [C79] `api_lmb_add_base`, `api_lmb_remove_base`, `api_lmb_filter_base`, `api_lmb_map`: `*_wf`,
  `lmb_add_base_sound`, `lmb_remove_base_sound`, `lmb_filter_base_sound`, `lmb_map_sound`,
  `lmb_map_sound_frame`; `lmb_map_sound` requires `g` monotone and `vle (g lo_default) lo_default`.
  `model-verified/rocq/Extract.v:185-193` `model-verified/rocq/LmapBitwise.v:1371-1384` `model-verified/rocq/LmapBitwise.v:1470-1477`
- [C80] `api_loc_zone`: well-formedness only (`loc_zone_wf`); the covering fact `loc_covers_zone` is a
  `Lemma` and has no `Print Assumptions` line. `model-verified/rocq/Extract.v:195` `model-verified/rocq/LmapBitwise.v:1657`
  `model-verified/rocq/LmapBitwise.v:1669-1670`
- [C81] `api_lmb_add_binding_loc`: `lmb_add_binding_loc_wf`, `lmb_add_binding_loc_weak_sound`,
  `lmb_add_binding_loc_exact_sound`, and the equations `lmb_add_binding_loc_not_exact` and
  `lmb_add_binding_loc_not_single` (the exact call equals the weak one when the location is not a single
  non-weak target). `model-verified/rocq/Extract.v:196-200` `model-verified/rocq/LmapBitwise.v:1776-1835`
- [C82] `api_lmb_loc_exact` (exported in `Extract.v`) has the exact iff specification `lmb_loc_exact_spec` /
  `api_lmb_loc_exact_spec` (single non-weak base with `loc_is_single = true`), in addition to appearing in
  `lmb_add_binding_loc_not_exact` and the unaudited lemmas `lmb_loc_exact_single` and `exact_loc_unique`.
  `api_loc_is_single` and `api_bool_lat_ops` (exported only in `ExtractDiff.v`) have no standalone theorem of
  their own: `loc_is_single` occurs in `lmb_loc_exact_spec`, `lmb_add_binding_loc_not_single` and the unaudited
  `lmb_loc_exact_single` / `single_zone_covers`, and `bool_lat_ops` occurs through `bool_lat_laws`,
  `bool_incl_refl`, `api_bool_lat_laws`, the `bool_lmb_*` instances and two closed examples.
  `model-verified/rocq/Extract.v:199-213` `model-verified/rocq/Extract.v:348` `model-verified/rocq/Extract.v:401`
  `model-verified/rocq/Extract.v:638` `model-verified/rocq/ExtractDiff.v:215-218`
  `model-verified/rocq/LmapBitwise.v:1690-1729` `model-verified/rocq/LmapBitwise.v:1826-1835`
  `model-verified/rocq/LmapBitwise.v:1846-1858` `model-verified/rocq/ModelApi.v:837-841`
  `model-verified/rocq/LmapBitwiseExt.v:517-519` `model-verified/rocq/NegativeWitnesses.v:818-819`
  `model-verified/rocq/NegativeWitnesses.v:849-851`
- [C83] `api_model_plevel` (the constant 200) and `api_exported_ops` (the constant 166), exported only in
  `ExtractDiff.v` (not `Extract.v`): none. `model-verified/rocq/ExtractDiff.v:128`
  `model-verified/rocq/ExtractDiff.v:221` `model-verified/rocq/ModelApi.v:211`
  `model-verified/rocq/ModelApi.v:443`
- [C84] `api_vou_make_initialized`: exact equation `api_vou_make_initialized_spec` (equal to
  `vou_remove_indeterminateness`) and `api_vou_make_initialized_wf`. `model-verified/rocq/Extract.v:375-376`
  `model-verified/rocq/ModelApi.v:662-668`
- [C85] `api_m_bottom`, `api_m_top`, `api_m_empty`, `api_m_is_reachable`, `api_m_is_top`, `api_m_is_empty`:
  `m_bottom_wf`, `m_top_wf`, `m_empty_wf`, `m_bottom_empty`, `m_top_sound`, `m_empty_gamma` (exact: every base
  described by its default), `m_is_reachable_sound` (a `false` answer gives an empty concretisation), and the
  exact `m_is_top_spec`, `m_is_empty_spec`. `model-verified/rocq/Extract.v:245-253` `model-verified/rocq/LmapModel.v:430-458`
- [C86] `api_m_find_base`, `api_m_find_base_or_default`: `m_find_base_wf`, `m_find_base_or_default_wf`,
  `m_find_base_sound`, `m_find_base_or_default_sound`: for a live base of non-`VInvalid` validity, a
  `BLValue om` result describes its memory; the `BLTop` branch is `True`. `model-verified/rocq/Extract.v:241-244`
  `model-verified/rocq/LmapModel.v:384-418`
- [C87] `api_m_join`, `api_m_widen`: `m_join_wf`, `m_join_sound_l`, `m_join_sound_r`, `m_widen_wf`,
  `m_widen_sound_l`, `m_widen_sound_r` (over-approximation of the union under `wf_model`), re-exported as
  `api_m_join_sound`. `model-verified/rocq/Extract.v:254-259` `model-verified/rocq/Extract.v:349` `model-verified/rocq/LmapModel.v:672-697`
- [C88] `api_m_is_included`: `m_is_included_sound`, `m_is_included_refl`, `api_m_is_included_sound`.
  `model-verified/rocq/Extract.v:260-261` `model-verified/rocq/Extract.v:350` `model-verified/rocq/LmapModel.v:726-757`
- [C89] `api_m_narrow`: `m_narrow_wf`, `m_narrow_sound` (a state in both concretisations is in the result),
  and the precision facts `m_narrow_bottom_base_dead`, `m_narrow_allocated_dropped`, `m_narrow_static_bottom`.
  `model-verified/rocq/Extract.v:262-266` `model-verified/rocq/LmapModel.v:882-883` `model-verified/rocq/LmapModel.v:911-1003`
- [C90] `api_m_merge`: `m_merge_wf`, `m_merge_sound_frame` (a state agreeing with `cs2` on the bases of `t` and
  with `cs1` elsewhere is in the result) and `m_merge_sound` (premise: `cs` in both concretisations).
  `model-verified/rocq/Extract.v:267-269` `model-verified/rocq/LmapModel.v:1058-1093`
- [C91] `api_m_add_base`, `api_m_add_base_value`, `api_m_remove_base`, `api_m_filter_base`,
  `api_m_remove_variables`, `api_m_replace_base`: `*_wf` and frame-shaped `*_sound` statements over a target
  state `cs'` that agrees with `cs` outside the touched bases; the caller must supply `gamma_base` of the new
  or default contents on `cs'`. `model-verified/rocq/Extract.v:270-281` `model-verified/rocq/LmapModel.v:1136-1140`
  `model-verified/rocq/LmapModel.v:1192-1196` `model-verified/rocq/LmapModel.v:1236-1241` `model-verified/rocq/LmapModel.v:1313-1324`
- [C92] `api_m_find_indeterminate`, `api_m_find`: `m_find_indeterminate_wf`, `m_find_wf`,
  `m_find_indeterminate_sound`, `_sound_false`, `_sound_conflated`, `_sound_top_size`, `m_find_sound` and
  `api_m_find_sound`: over-approximation of the word read at one concretisation `(b, o)`, with premises
  `wf_env`, `0 <= b`, `cs_live cs b = true`, `loc_size = SValue n` (or `STop` with a width `w`),
  `valid_access`, and for `m_find_sound` also `cword_all_bits n`. `model-verified/rocq/Extract.v:282-288`
  `model-verified/rocq/Extract.v:351` `model-verified/rocq/LmapModel.v:1690-1760`
- [C93] `api_m_add_indeterminate_binding`, `api_m_add_binding`: `*_wf`, the exact equations
  `m_add_indeterminate_binding_bottom` and `m_add_indeterminate_binding_zero_size`, the over-approximations
  `m_add_indeterminate_binding_sound`, `_sound_top_size`, `m_add_binding_sound` (the state after writing a word
  `cw` with `gamma_v le n v cw` and `cword_all_bits n cw` at one concretisation is in the result),
  `api_m_add_binding_sound`, and
  `m_add_binding_exact_two_bases_keeps_other`. `model-verified/rocq/Extract.v:289-296` `model-verified/rocq/Extract.v:352`
  `model-verified/rocq/LmapModel.v:1833-1970`
- [C94] `api_m_reduce_indeterminate_binding`, `api_m_reduce_previous_binding`: `*_wf`, `*_sound` (a state whose
  current word at `(b, o)` is already in `gamma_v le n v` stays in the result) and
  `m_reduce_indeterminate_binding_strong` (equal to `m_add_indeterminate_binding ... true` when
  `reduce_applies`). `model-verified/rocq/Extract.v:297-301` `model-verified/rocq/LmapModel.v:2002-2058`
- [C95] `api_m_copy_offsetmap`, `api_m_paste_offsetmap`: `m_copy_offsetmap_wf`, `m_copy_offsetmap_sound`
  (premise `0 < n`: the copy exists, has size `n` and describes the source memory at one concretisation),
  `m_paste_offsetmap_wf`, `m_paste_offsetmap_sound`, and `m_memcpy_sound` / `api_m_memcpy_sound` (copy then
  paste). `model-verified/rocq/Extract.v:302-306` `model-verified/rocq/Extract.v:353` `model-verified/rocq/LmapModel.v:2222-2250`
  `model-verified/rocq/LmapModel.v:2360-2432`
- [C96] `api_lm_is_top`, `api_lm_is_bottom`, `api_lm_is_reachable`, `api_lm_is_empty_map`: exact
  `lm_is_top_spec` (`api_lm_is_top_spec`), `lm_is_bottom_spec`, `lm_is_reachable_spec`
  (`api_lm_is_reachable_spec`), `lm_is_empty_map_spec` (`api_lm_is_empty_map_spec`).
  `model-verified/rocq/Extract.v:309-312` `model-verified/rocq/Extract.v:413-415`
  `model-verified/rocq/LmapParam.v:429-452` `model-verified/rocq/ModelApi.v:920-931`
- [C97] `api_lm_join_top_bot`, `api_lm_is_included_top_bot`, `api_lm_narrow_top_bot`, `api_lm_widen_top_bot`,
  `api_lm_merge_top_bot`: `lm_*_top_bot_sound` (re-exported as `api_lm_*_top_bot_sound`), conditional on
  caller-supplied laws of the map operation (`m_join` and `m_widen` are upper bounds, `m_equal` transfers
  concretisation, `m_narrow` returns `Some` covering every common state, `m_merge` combines the two given
  states). `model-verified/rocq/Extract.v:313-317` `model-verified/rocq/Extract.v:416-420`
  `model-verified/rocq/LmapParam.v:463-518` `model-verified/rocq/ModelApi.v:933-971`
- [C98] `api_lm_find_base_or_default`: `lm_find_base_or_default_sound` / `api_lm_find_base_or_default_sound`,
  conditional on caller-supplied soundness of `m_find_opt` and of `default_om`.
  `model-verified/rocq/Extract.v:318` `model-verified/rocq/Extract.v:421`
  `model-verified/rocq/LmapParam.v:525-537` `model-verified/rocq/ModelApi.v:973-986`
- [C99] `api_lm_decide_join_base`, `api_lm_decide_widen_base`, `api_lm_decide_is_included_base`,
  `api_lm_decide_narrow_base`: `lm_decide_join_base_sound`, `lm_decide_widen_base_sound`,
  `lm_decide_is_included_base_sound`, `lm_decide_narrow_base_sound` (re-exported as `api_lm_decide_*_base_sound`,
  and `lm_decide_combine_base_sound`), with a premise that depends on the `default_contents` mode and is `True`
  for `DCOther` (for inclusion and narrow also for `DCConstant`). `model-verified/rocq/Extract.v:319-323`
  `model-verified/rocq/Extract.v:422-425` `model-verified/rocq/LmapParam.v:548-566`
  `model-verified/rocq/LmapParam.v:598-683` `model-verified/rocq/ModelApi.v:988-1069`
- [C100] `api_lm_add_base_step`, `api_lm_find_step`, `api_lm_copy_offsetmap_step`: `lm_add_base_step_sound`,
  `lm_find_step_sound`, `lm_copy_offsetmap_step_sound` (re-exported as `api_lm_*_step_sound`), each conditional
  on caller-supplied soundness of the per-offsetmap operation. `model-verified/rocq/Extract.v:324-326`
  `model-verified/rocq/Extract.v:426` `model-verified/rocq/Extract.v:429-430`
  `model-verified/rocq/LmapParam.v:716-774` `model-verified/rocq/ModelApi.v:1071-1088`
  `model-verified/rocq/ModelApi.v:1104-1124`
- [C101] `api_lm_add_binding_step`, `api_lm_paste_offsetmap_step`: `lm_add_binding_step_sound` and
  `lm_paste_offsetmap_step_sound` (re-exported as `api_lm_*_step_sound`) assume `base_om = Value om` and that the
  per-offsetmap update already returns a `Value` in the target concretisation, and conclude that the step returns
  `(true, act)` carrying it; `lm_paste_offsetmap_step_oob_preserves_bottom` /
  `api_lm_paste_offsetmap_step_oob_bottom` is an exact equation for a `Bottom` paste, and
  `lm_paste_offsetmap_step_size_nonpos` / `api_lm_paste_offsetmap_step_size_nonpos` is an exact equation giving
  `(true, LMKeep)` for `size <= 0`. `model-verified/rocq/Extract.v:327-330` `model-verified/rocq/Extract.v:379`
  `model-verified/rocq/Extract.v:431-433` `model-verified/rocq/LmapParam.v:790-869`
  `model-verified/rocq/ModelApi.v:1126-1165`
- [C102] `api_lm_remove_base_step`, `api_lm_filter_base_step`, `api_lm_finalize_binding` (all exported in
  `Extract.v`): `lm_remove_base_step_sound` / `api_lm_remove_base_step_sound` and
  `lm_filter_base_step_sound` / `api_lm_filter_base_step_sound` (soundness conditional on caller-supplied
  map-operation soundness), and the exact equation `lm_finalize_binding_spec` / `api_lm_finalize_binding_spec`
  (`had_nb = true` gives `LMMap m`, `false` gives `LMBottom`), alongside the closed example
  `fixed_lmap_paste_offsetmap_oob_bottom`. `model-verified/rocq/Extract.v:331-333`
  `model-verified/rocq/Extract.v:427-428` `model-verified/rocq/Extract.v:434`
  `model-verified/rocq/Extract.v:511` `model-verified/rocq/Extract.v:665-671`
  `model-verified/rocq/LmapParam.v:317-331` `model-verified/rocq/LmapParam.v:404-405`
  `model-verified/rocq/LmapParam.v:871-895` `model-verified/rocq/ModelApi.v:1090-1102`
  `model-verified/rocq/ModelApi.v:1167-1169` `model-verified/rocq/NegativeWitnesses.v:1157-1161`
- [C103] `api_bo_add_binding_ival`: `bo_add_binding_ival_wf`, `bo_add_binding_ival_sound` /
  `api_bo_add_binding_ival_sound` (for one concrete offset `o` with `valid_access val o n`, a result
  `Value bo'` exists whose bits in `[o, o + n)` approximate `v` and whose other bits approximate their old
  value), and `bo_add_binding_ival_top_size_sound`. `model-verified/rocq/Extract.v:221-223` `model-verified/rocq/Extract.v:380`
  `model-verified/rocq/ModelApi.v:693-704` `model-verified/rocq/LmapBitwiseExt.v:273-282`
- [C104] `api_bo_is_single_interval`, `api_bo_single_interval_value`, `api_bo_is_same_value`:
  `bo_is_single_interval_iff` (`api_bo_is_single_interval_iff`, exact), `bo_single_interval_value_sound`
  (`api_bo_single_interval_value_sound`), `bo_is_same_value_sound` (`api_bo_is_same_value_sound`),
  `bo_is_same_value_default_eq`, `bo_is_same_value_create`. `model-verified/rocq/Extract.v:216-220`
  `model-verified/rocq/Extract.v:398-400` `model-verified/rocq/LmapBitwiseExt.v:39-74`
  `model-verified/rocq/ModelApi.v:823-835`
- [C105] `api_lmb_join_base_step`, `api_lmb_is_included_base_step`, `api_lmb_add_binding_base_step`,
  `api_lmb_find_base_step`: `lmb_join_base_step_wf`, `lmb_join_base_step_sound` (re-exported as
  `api_lmb_join_base_step_sound`), `lmb_join_base_step_canonical_default_not_bottom` (one closed example),
  `lmb_is_included_base_step_sound` (`api_lmb_is_included_base_step_sound`), `lmb_add_binding_base_step_sound`
  (`api_lmb_add_binding_base_step_sound`), `lmb_find_base_step_sound` (`api_lmb_find_base_step_sound`): pointwise
  over-approximations per bit. `model-verified/rocq/Extract.v:224-229` `model-verified/rocq/Extract.v:381`
  `model-verified/rocq/Extract.v:402-404` `model-verified/rocq/LmapBitwiseExt.v:423-564`
  `model-verified/rocq/ModelApi.v:843-866`
- [C106] `api_lmb_top_bot_join`, `api_lmb_top_bot_is_included`: `lmb_top_bot_join_sound`
  (`api_lmb_top_bot_join_sound`) and `lmb_top_bot_is_included_sound` (`api_lmb_top_bot_is_included_sound`),
  conditional on caller-supplied laws of the map operation. `model-verified/rocq/Extract.v:230-231`
  `model-verified/rocq/Extract.v:407-408` `model-verified/rocq/LmapBitwiseExt.v:577-592`
  `model-verified/rocq/ModelApi.v:877-890`
- [C107] `api_lmb_top_bot_is_bottom`, `api_lmb_top_bot_is_empty`, `api_lmb_top_bot_add_base`,
  `api_lmb_top_bot_remove_base`, `api_lmb_top_bot_filter_base`, `api_lmb_top_bot_map` (all exported in
  `Extract.v`): exact specifications `lmb_top_bot_is_bottom_spec` / `api_lmb_top_bot_is_bottom_spec` and
  `lmb_top_bot_is_empty_spec` / `api_lmb_top_bot_is_empty_spec` (via `lm_is_bottom_spec` /
  `lm_is_empty_map_spec`), and soundness theorems `lmb_top_bot_add_base_sound`, `lmb_top_bot_remove_base_sound`,
  `lmb_top_bot_filter_base_sound`, `lmb_top_bot_map_sound` (with their `api_*` re-exports), each conditional on
  caller-supplied soundness of the underlying map operation; `lmb_top_bot_remove_base` and
  `lmb_top_bot_filter_base` are defined as `lm_remove_base_step` and `lm_filter_base_step`.
  `model-verified/rocq/Extract.v:232-237` `model-verified/rocq/Extract.v:405-406`
  `model-verified/rocq/Extract.v:409-412` `model-verified/rocq/Extract.v:681-688`
  `model-verified/rocq/LmapBitwiseExt.v:302-348` `model-verified/rocq/LmapBitwiseExt.v:599-648`
  `model-verified/rocq/ModelApi.v:868-875` `model-verified/rocq/ModelApi.v:892-918`
- [C108] Among the audited `LmapParam` statements, only `model_lmap_state_join_compat` and
  `model_lmap_state_merge_compat` mention `gamma_model`; the join one instantiates `m_equal` with
  `fun _ _ => false`, so the equality shortcut of `lm_join_top_bot` is not exercised by that instance.
  `model-verified/rocq/Extract.v:334-335` `model-verified/rocq/LmapParam.v:915-946` `model-verified/rocq/LmapParam.v:112-118`

## 5. Fidelity to upstream

- [C109] `mm_combine` (used by `m_join` and `m_widen`) combines a key bound on one side with the base's
  `default_offsetmap` when that default is a `Value` (and keeps it unchanged otherwise), while upstream with `default_contents = Bottom` uses `join ~decide:op`, which keeps a
  one-sided binding unchanged; the stage header records this difference. `model-verified/rocq/LmapModel.v:4-12`
  `model-verified/rocq/LmapModel.v:467-477` `upstream:src/kernel/services/abstract_interp/lmap.ml:221-225`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:987`
- [C110] Candidate difference: `m_widen` is total and has no `priority` or `hint` argument, no
  `is_widening_convergent` pass and no weak-base validity update, whereas upstream `M.widen` has all three and
  the top-level `widen` reaches `assert false` on `(Top, Bottom)`, `(Map _, Bottom)` and `(Top, Map _)`; the
  stage comment mentions only the totality. `model-verified/rocq/LmapModel.v:618-626`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:411-466`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:725-731`
- [C111] `m_narrow` drops the binding of a non-static base whose narrowed offsetmap is `Bottom` and returns
  `MBottom` only for a static one; the stage records that upstream raises `NarrowReturnsBottom` and returns
  `Bottom` for the whole state. `model-verified/rocq/LmapModel.v:792-804` `model-verified/rocq/LmapModel.v:965-968`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:692-700`
- [C112] `m_merge` (and `lm_merge_top_bot`) return Bottom if either side is Bottom and Top if either side is
  Top, where upstream `merge ~into t` returns `t` in each of those cases; the stage records this, with the
  negative witness `refute_buggy_lmap_merge_into_top` for `into = Top`. `model-verified/rocq/LmapModel.v:1036-1047`
  `model-verified/rocq/LmapParam.v:154-162` `upstream:src/kernel/services/abstract_interp/lmap.ml:703-706`
  `model-verified/rocq/NegativeWitnesses.v:705`
- [C113] Paraphrase: `m_replace_base` takes one pair `(b_from, b_to)` and returns `MTop` when the sizes differ,
  a base is negative or a base has no offsetmap, while upstream `replace_base` takes a shape and calls
  `M.replace_key ~decide:Offsetmap.join`, returning the state unchanged when nothing is modified; the stage
  comment records the Top fallback. `model-verified/rocq/LmapModel.v:1276-1294` `upstream:src/kernel/services/abstract_interp/lmap.ml:645-651`
- [C114] Paraphrase with another result type: `m_find` returns a `v_or_uninit` through
  `vou_remove_indeterminateness`, whereas upstream `Model.find` returns `V_Or_Uninitialized.get_v` of the
  indeterminate result, a value of `V.t`. `model-verified/rocq/LmapModel.v:1618-1619`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:1011-1013` `upstream:src/kernel/services/abstract_interp/cvalue.ml:899-901`
- [C115] Candidate difference: `m_reduce_indeterminate_binding` (and through it `m_reduce_previous_binding`)
  returns the state unchanged when `reduce_applies` is false, whereas upstream asserts
  `Locations.cardinal_zero_or_one l`; the comment above `reduce_applies` does not mention the difference. `model-verified/rocq/LmapModel.v:1983-2000`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:1023-1030`
- [C116] `m_add_indeterminate_binding` uses the effective exactness `exact && single_key keys` (one target base,
  any offsets) and returns the state for sizes `<= 0`, whereas upstream `M.add_binding` passes `exact`
  unchanged to `Offsetmap.update`; the stage records the exactness point as `bug_lmap_add_binding_exact_multibase`
  (`refute_buggy_lmap_add_binding_exact_multibase`). `model-verified/rocq/LmapModel.v:1780-1799`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:144-146` `model-verified/rocq/NegativeWitnesses.v:35-38`
  `model-verified/rocq/NegativeWitnesses.v:310`
- [C117] Candidate difference: `m_paste_offsetmap` uses `exact && single_key (loc_keys dst)`, whereas upstream
  uses `exact && Locations.cardinal_zero_or_one loc_dst`, which also requires at most one offset and a
  non-weak base; the stage comment says "exact only for a single destination base" without the other two
  conditions. `model-verified/rocq/LmapModel.v:2299-2313` `upstream:src/kernel/services/abstract_interp/lmap.ml:471`
  `upstream:src/kernel/services/abstract_interp/locations.ml:109-110` `upstream:src/kernel/services/abstract_interp/addresses.ml:157-162`
- [C118] `m_paste_offsetmap` returns `MBottom` when no target base is written (through `mm_write`) and a
  weak `m_add_indeterminate_binding` for a garbled finite destination; the stage records upstream setting
  `had_non_bottom := true` before inspecting `paste_slice` (`bug_lmap_paste_all_invalid_unchanged`) and the
  0-bit garbled paste (`bug_lmap_paste_size0_garbled_dst`). `model-verified/rocq/LmapModel.v:2304-2317`
  `model-verified/rocq/LmapModel.v:1496-1498` `upstream:src/kernel/services/abstract_interp/lmap.ml:484`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:496-505` `model-verified/rocq/NegativeWitnesses.v:47-55`
- [C119] Candidate difference: `ab_add` joins the added offsets into an existing binding (`ii_hull`) and
  ignores `IBot`, while `Addresses` inherits `Make_MapSet_Lattice.add`, which replaces an existing binding and
  removes the key for a bottom value; the stage comment calls it a sound hull without naming the difference.
  `model-verified/rocq/LocationsSpec.v:699-713` `upstream:src/kernel/services/abstract_interp/map_lattice.ml:290-298`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:59-65`
- [C120] Candidate difference: `lmb_add_base` stores the offsetmap as given, while upstream `add_base` goes
  through the overridden `LBase.add`, which removes a binding equal to the default (comparing with
  `default Base.null` for NULL); `lmb_filter_base` likewise filters the list directly while upstream
  `filter_base` re-inserts kept bindings through `LBase.add`. `model-verified/rocq/LmapBitwise.v:1342-1361`
  `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:116-125` `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:243-249`
  `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:279-281`
- [C121] On a Bottom state, `lmb_find` answers `None` for every zone and `lmb_add_binding` returns
  `LMBBottom` for every zone, where upstream `find` returns `` `Value V.top `` for any `Memory_zone.Top _`
  zone and `add_binding` returns `Top` for a `Top (Base.SetLattice.Top, _)` zone; the stage records this in
  comments and as `bug_lmap_bitwise_bottom_top_zone`.
  `model-verified/rocq/LmapBitwise.v:910-922` `model-verified/rocq/LmapBitwise.v:1044-1056`
  `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:261-267` `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:287-290`
  `model-verified/rocq/NegativeWitnesses.v:43-46`
- [C122] `lmb_is_included` takes the empty-left fast path only when `lo_default_is_bottom`, whereas upstream
  always passes `LBase.decide_fast_inclusion`; recorded as `bug_lmap_bitwise_is_included_fast_path`.
  `model-verified/rocq/LmapBitwise.v:1272-1284` `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:323-330`
  `model-verified/rocq/NegativeWitnesses.v:796-797`
- [C123] `lmb_add_binding_loc` passes `exact && lmb_loc_exact env loc` (one base, one offset, known size,
  non-weak base), where upstream passes `exact` unchanged to `LOffset.add_binding_ival`; recorded as
  `bug_lmap_bitwise_add_binding_loc_exact_imprecise`. `model-verified/rocq/LmapBitwise.v:1697-1708`
  `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:269-277` `model-verified/rocq/NegativeWitnesses.v:919-920`
- [C124] Transcription: `lmb_join` keeps a one-sided binding when `lo_default_is_bottom` and joins it with the
  default offsetmap otherwise, as upstream `join_on_map`; Top wins over Bottom at the top level in both.
  `model-verified/rocq/LmapBitwise.v:1111-1137` `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:305-321`
- [C125] `base_bits` (used by `z_of_bases`) binds `[0, sz - 1]` for a positive size, nothing for a zero size,
  and `IItvTop` for NULL or a size-less base, while upstream binds `Int_Intervals.inject_bounds Z.zero size`;
  recorded as `bug_memory_zone_of_bases_extra_bit`. `model-verified/rocq/MemoryZone.v:671-683`
  `upstream:src/kernel/services/abstract_interp/memory_zone.ml:68-74` `model-verified/rocq/NegativeWitnesses.v:209-210`
- [C126] `z_valid_intersects` tests two `ZMap` zones on valid bits only, while upstream defines
  `valid_intersects = intersects`; recorded in the stage comment. `model-verified/rocq/MemoryZone.v:1187-1225`
  `upstream:src/kernel/services/abstract_interp/memory_zone.ml:59`
- [C127] `z_diff` of a `ZMap` minus `ZTop BSTop` is `ZMap []` and minus `ZTop (BSFin l)` removes the bases of
  `l`, whereas upstream `diff` returns `t1` whenever either side is `Top`; recorded in the stage comment.
  `model-verified/rocq/MemoryZone.v:1031-1041` `upstream:src/kernel/services/abstract_interp/map_lattice.ml:398-401`
- [C128] `z_link` returns the `Top` operand against a map, as upstream `link`; for two tops it takes
  `bs_union s1 s2` and keeps the left origin, where upstream calls `KSet.link s1 s2` and joins the origins.
  `model-verified/rocq/MemoryZone.v:1316-1326` `upstream:src/kernel/services/abstract_interp/map_lattice.ml:353-358`
- [C129] `offset_for_validity` with `bitfield = false` builds `mk_range ... 0 8` and is total, where upstream
  calls `Ival.inject_interval ~rem:0z ~modu:8z`; the stage records a failure of the upstream call on
  `Known (1, 6)` for a 1-bit read as `bug_base_offset_for_validity_bitfield_false`.
  `model-verified/rocq/LocationsSpec.v:1007-1017` `upstream:src/kernel/services/abstract_interp/base.ml:350-362`
  `model-verified/rocq/NegativeWitnesses.v:963-964`
- [C130] `last_valid_offset` uses `mx + 1` for every zero-size read or write and `last_valid_offset_under`
  uses `mx`, where upstream returns `max + 1` only when `final_empty_struct base`; recorded in the header.
  `model-verified/rocq/LocationsSpec.v:979-993` `upstream:src/kernel/services/abstract_interp/base.ml:340-348`
- [C131] `valid_offset` for `AKAnyPointer` on a NULL base hulls `{0}` with the bitfield result and narrows to
  multiples of 8 when `bitfield = false`, where upstream joins `Ival.zero` with the `~bitfield` result;
  recorded as a superset in the comment. `model-verified/rocq/LocationsSpec.v:1054-1066`
  `upstream:src/kernel/services/abstract_interp/base.ml:364-374`
- [C132] `loc_overlaps` requires `o1 <> o2` under `partial` only when the two sizes are equal, where upstream
  uses `size = max n1 n2` and requires `|o1 - o2| >= 1` (recorded as `bug_locations_overlaps_partial_prefix`).
  Its other branches follow upstream: a `STop` size gives `true` (upstream `Z_or_top.project` raises
  `Error_Top`, caught as `true`), and a Top address uses `ab_intersects` where upstream uses `intersects`.
  `model-verified/rocq/LocationsSpec.v:1495-1499` `model-verified/rocq/LocationsSpec.v:1554-1568`
  `upstream:src/kernel/services/abstract_interp/locations.ml:275-279` `upstream:src/kernel/services/abstract_interp/z_or_top.ml:18-19`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:285-293`
- [C133] Transcription: `offset_is_in_validity`, `is_valid_offset`, `loc_is_valid` and
  `loc_cardinal_zero_or_one` follow the upstream case structure (Empty, Invalid, Known/Unknown, Variable;
  `false` on a Top size or Top address). `model-verified/rocq/LocationsSpec.v:1258-1318`
  `model-verified/rocq/LocationsSpec.v:1398-1402` `upstream:src/kernel/services/abstract_interp/base.ml:376-396`
  `upstream:src/kernel/services/abstract_interp/locations.ml:71-77` `upstream:src/kernel/services/abstract_interp/locations.ml:109-110`
- [C134] Transcription: `loc_enumerate_bits_under` and `loc_enumerate_valid_bits_under` give `z_bottom` for a
  Top address or a Top size and an empty interval set for a weak base, as upstream `enumerate_bits_under`,
  `enumerate_valid_bits_under` and `interval_from_ival_under`. `model-verified/rocq/LocationsSpec.v:1657-1663`
  `model-verified/rocq/LocationsSpec.v:1740-1747` `upstream:src/kernel/services/abstract_interp/locations.ml:172-192`
  `upstream:src/kernel/services/abstract_interp/locations.ml:230-233`
- [C135] Transcription: `lm_add_base_step` follows upstream `M.add`: `DCBottom` always sets, `DCTop` and
  `DCConstant` remove when `is_same_value`, `DCOther` removes when equal to the default.
  `model-verified/rocq/LmapParam.v:303-315` `upstream:src/kernel/services/abstract_interp/lmap.ml:92-104`
- [C136] Candidate difference: `lm_paste_offsetmap_step` returns `(true, LMKeep)` for `size <= 0` before
  looking at `base_om`, so a 0-bit paste on a base whose offsetmap is `Bottom` marks the state reachable,
  whereas upstream asserts `0 <= size` and, for a `Bottom` destination offsetmap, returns the accumulator
  without setting `had_non_bottom`; the stage comment mentions the 0-bit handling but not the Bottom-base
  case. `model-verified/rocq/LmapParam.v:381-401` `upstream:src/kernel/services/abstract_interp/lmap.ml:470-484`
- [C137] Stage line references drift from the import commit: `lm_widen_top_bot` cites lmap.ml:740-746 for the
  top-level widen (at 725-731; 740-741 are in `paste_offsetmap`), `lm_paste_offsetmap_step` cites lmap.ml:491
  for `had_non_bottom` (line 484; 491 is `in`) while `NegativeWitnesses` cites 484 in its header and 491 in
  the comments of `buggy_lm_paste_offsetmap_step`, and `lmap_state` cites lmap.ml:542-545 for the type (at
  535-538; 542-545 are in `equal`). `model-verified/rocq/LmapParam.v:43` `model-verified/rocq/LmapParam.v:143-144`
  `model-verified/rocq/LmapParam.v:381-384` `model-verified/rocq/NegativeWitnesses.v:47-48` `model-verified/rocq/NegativeWitnesses.v:1090-1109`
  `upstream:src/kernel/services/abstract_interp/lmap.ml:484-491` `upstream:src/kernel/services/abstract_interp/lmap.ml:535-545`
- [C138] The `LmapBitwiseExt` header and the comment of `lmb_join_base_step_canonical_default_not_bottom` cite
  lmap_bitwise.ml lines 361-367 and 367, past the last line (344) of that file at the import commit; the join
  code is `join_on_map` at 305-315. `model-verified/rocq/LmapBitwiseExt.v:1-6` `model-verified/rocq/LmapBitwiseExt.v:513-520`
  `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:305-315` `upstream:src/kernel/services/abstract_interp/lmap_bitwise.ml:344`
- [C139] `NegativeWitnesses` lists 12 `WITNESS` lines; the 12th (`bug_lmap_paste_offsetmap_oob_non_bottom`)
  shares the diff identifier of the 5th, and the numbered defect list in the same header stops at 11.
  `model-verified/rocq/NegativeWitnesses.v:18-29` `model-verified/rocq/NegativeWitnesses.v:68-72`
- [C140] Negative witnesses recorded by name: `refute_buggy_memory_zone_of_bases_extra_bit`,
  `refute_buggy_lmap_add_binding_exact_multibase`, `refute_buggy_locations_overlaps_partial_prefix`,
  `refute_buggy_lmap_bitwise_bottom_top_zone_find`, `refute_buggy_lmap_bitwise_bottom_top_zone_add`,
  `refute_buggy_lmap_paste_all_invalid_unchanged`, `refute_buggy_lmap_merge_into_top`,
  `refute_buggy_lmap_paste_size0_garbled_dst`, `refute_buggy_lmap_bitwise_is_included_fast_path`,
  `refute_buggy_lmap_bitwise_add_binding_loc_exact_imprecise`, `refute_buggy_base_offset_for_validity_bitfield_false`,
  `refute_buggy_lmap_write_empty_base`, `refute_buggy_lmap_paste_offsetmap_oob_non_bottom`, each paired with
  `fixed_*` statements. `model-verified/rocq/Extract.v:478-511`

## 6. Limits of what is proved

- [C141] `m_find_sound` and `m_add_binding_sound` need the caller to establish `wf_env env`, `wf_model`,
  `wf_loc`, `0 <= b`, `cs_live cs b = true` and `valid_access` of the accessed slice, and
  `m_copy_offsetmap_sound` / `m_paste_offsetmap_sound` need `wf_env`, `cs_live` and `valid_access`; dead
  bases and out-of-bounds slices are outside these statements. Only the witness environments `wenv` and
  `eenv` are shown to satisfy `wf_env` (`wenv_wf`, `eenv_wf`). `model-verified/rocq/LmapModel.v:1755-1760`
  `model-verified/rocq/LmapModel.v:1950-1955` `model-verified/rocq/LmapModel.v:2244-2250` `model-verified/rocq/LmapModel.v:2377-2383`
  `model-verified/rocq/NegativeWitnesses.v:95` `model-verified/rocq/NegativeWitnesses.v:1032`
- [C142] `loc_is_valid_sound` concludes the model predicate `surely_valid`; the CompCert bridge reaches
  permissions only through `match_env`, whose clauses assume that a surely valid 8-bit `AKRead` / `AKWrite`
  gives the `Readable` / `Writable` permission and that `Readable` gives `valid_access`.
  `model-verified/rocq/LocationsSpec.v:1320-1322` `model-verified/rocq/ModelCompCertBridge.v:64-69`
  `model-verified/rocq/ModelCompCertBridge.v:1101-1113`
- [C143] The CompCert bridge header makes liveness of the accessed bases an explicit hypothesis, and
  `match_cstate_le` only gives "live implies valid block" for bases `b > 0`. `model-verified/rocq/ModelCompCertBridge.v:27-31`
  `model-verified/rocq/ModelCompCertBridge.v:57-60`
- [C144] Absent statement: no statement says that a bit of `loc_enumerate_bits_under` (or of the other
  `*_under` enumerations) is covered by EVERY concretisation of the location; the audited shape only gives
  one covering concretisation. `model-verified/rocq/LocationsSpec.v:1677-1680` `model-verified/rocq/LocationsExt.v:876-879`
- [C145] `lmb_add_binding_loc_exact_sound` requires, as a premise, that every in-range bit with
  `loc_memb loc b p = true` approximates `v` in the new state, and concludes `gamma_lmb` of the exact result;
  a single concrete write at one offset of a location with several offsets leaves the other covered bits
  at their old values, so it does not meet this premise and only `lmb_add_binding_loc_weak_sound` speaks
  about it. `model-verified/rocq/LmapBitwise.v:1798-1805` `model-verified/rocq/LmapBitwise.v:1783-1789`
- [C146] The "no valid target gives Bottom" facts `fixed_lmap_paste_all_invalid_unchanged_satisfies_spec` and
  `fixed_lmap_write_empty_base_satisfies_spec` are stated for one fixed input each (`wenv`/`p_dst` and
  `eenv`/`e_loc`), not for all inputs. `model-verified/rocq/NegativeWitnesses.v:622-630`
  `model-verified/rocq/NegativeWitnesses.v:1076-1082`
- [C147] Absent statement: among the `LmapModel` audit lines, none bounds the precision of `m_join` or
  `m_widen` (for example that joining a state with itself returns it) or the termination of widening
  sequences; `m_narrow` alone has precision facts (C89). `model-verified/rocq/Extract.v:254-266`
- [C148] `Extract.v` (and identically `ExtractDiff.v`) realizes `positive`, `Z` and `N` as `Zarith_shim.z`,
  `nat` as OCaml `int` (successor `Stdlib.succ`), `comparison` as `int`, and inlines the `Z` arithmetic
  constants as `Zarith_shim` functions (`Z.div` as `z_fdiv`, `Z.modulo` as `z_fmod`).
  `model-verified/rocq/Extract.v:521-570` `model-verified/rocq/ExtractDiff.v:28-77`
- [C149] Helper realizations: `Z.of_N` is the identity, `Pos.sub` is `max 1 (a - b)`, `N.sub` is
  `max 0 (a - b)`, and `Init.Nat.add` is OCaml `(+)` on machine integers; `ExtrOcamlBasic` is also imported
  (with identical directives in `ExtractDiff.v`). `model-verified/rocq/Extract.v:2`
  `model-verified/rocq/Extract.v:580` `model-verified/rocq/Extract.v:588` `model-verified/rocq/Extract.v:606`
  `model-verified/rocq/Extract.v:615` `model-verified/rocq/ExtractDiff.v:11`
  `model-verified/rocq/ExtractDiff.v:87` `model-verified/rocq/ExtractDiff.v:95`
  `model-verified/rocq/ExtractDiff.v:113` `model-verified/rocq/ExtractDiff.v:122`
- [C150] The per-file counts in the `Extract.v` comments differ from the 470 `Print Assumptions` lines below them:
  "51 theorems" for 52 `LocationsSpec` lines (68-119), "65 theorems" for 66 `LmapBitwise` lines (148-213),
  "16 theorems" for 22 `LmapBitwiseExt` lines (216-237), "23 theorems" for 27 `LmapParam` lines (309-335),
  "39 theorems" for 97 `ModelApi` lines (338-434), "28 theorems ... all 21 others" for 35 `ModelCompCertBridge`
  lines (440-474), and "31 theorems" for 34 `NegativeWitnesses` lines (478-511).
  `model-verified/rocq/Extract.v:67-119` `model-verified/rocq/Extract.v:147-213`
  `model-verified/rocq/Extract.v:215-237` `model-verified/rocq/Extract.v:308-335`
  `model-verified/rocq/Extract.v:337-434` `model-verified/rocq/Extract.v:436-474`
  `model-verified/rocq/Extract.v:476-511`
