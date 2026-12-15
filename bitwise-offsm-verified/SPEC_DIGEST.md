# Specification digest: `bitwise-offsm-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/bitwise-offsm-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `bitwise-offsm-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage models the Eva value abstraction `Offsm_value` and the Eva domain `Offsm_domain` named
  "bitwise": the headers name them (`bitwise-offsm-verified/rocq/OffsmValue.v:1-2`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:3-5`). At the upstream commit they are the module `Offsm`
  (`upstream:plugins/eva/src/values/offsm_value.ml:358-463`), the reduced-product hook
  (`upstream:plugins/eva/src/values/offsm_value.ml:486-542`) and the module `D`
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:77-210`), registered as "bitwise"
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:212-217`).
- [C2] The Rocq value type `offsm_or_top` has the constructors `O (om : offsetmap)` and `Top`
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:20-22`), the same two constructors as the upstream type
  (`upstream:plugins/eva/src/values/offsm_value.ml:332`, `upstream:plugins/eva/src/values/offsm_value.mli:9`).
  The Rocq `offsetmap` is not defined in this stage; it is in scope through the imports at
  `bitwise-offsm-verified/rocq/BitwiseTypes.v:9-11`, and the stage handles it as a list of slices (cases `[]` and `s :: t` of
  `om_eqb`, `bitwise-offsm-verified/rocq/BitwiseTypes.v:65-70`), not as the tree of upstream `V_Offsetmap`.
- [C3] A slice has the fields `sl_lo`, `sl_hi`, `sl_rem`, `sl_modu` and a value `sl_val`
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:58-63`). A value carries the flags `v_init` and `v_esc`
  and a scalar `vou_val` whose constructors, as the exhaustive match of `bw_cmp_v_scalar` lists them, are
  `VBot`, `VZero`, `VTop` and `VInt min max rem modu` (`bitwise-offsm-verified/rocq/BitwiseCexp.v:408-428`).
  No constructor stands for a float or for an address relative to a base.
- [C4] The state type `bw_state` has the constructors `BWBottom`, `BWTop` and `BWMap` of a `ptree offsetmap`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:43-46`), which the header describes as HptmapVerified Patricia
  trees (`bitwise-offsm-verified/rocq/OffsmDomain.v:7-8`), keyed by base identifiers (`pt_find b m`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:56`). It stands for upstream
  `Lmap.Make_LOffset(V_Or_Uninitialized)(V_Offsetmap)(Default_offsetmap)`
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:63-65`), whose lattice operations come from Lmap
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:90-95`), code outside the files read here.
- [C5] A base absent from a `BWMap` reads as `bw_default_offsetmap`, which is `Bottom` when
  `size_from_validity` is `Bottom` and otherwise an isotropic offsetmap of `vou_top` of that size
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:48-59`), as in upstream `default_offsetmap`
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:24-32`). The Rocq function reads only the validity in
  `base_info`; upstream first matches the base kinds Var, CLogic_Var, Allocated, Null and Absolute
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:25-27`).
- [C6] `bw_unop` is `BwBNot`, `BwNeg`, `BwLNot` (`bitwise-offsm-verified/rocq/BitwiseTypes.v:28-31`), the three
  operators upstream `forward_unop` distinguishes (`upstream:plugins/eva/src/values/offsm_value.ml:420-425`).
  `bw_binop` has 13 constructors: two shifts, bitwise and, or, xor, `BwPlusA`, `BwMinusA` and six comparisons
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:33-46`); multiplication, division and modulo are absent.
- [C7] `scalar_type` is `STInt bits signed`, `STPtr bits` or `STFloat is_double`
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:48-51`), and `scalar_bits` gives 32 and 64 for the two float
  cases (`bitwise-offsm-verified/rocq/OffsmValue.v:2149-2155`). Upstream takes sizes from `Cil.bitsSizeOf`
  and from the `i_bits`/`i_signed` fields of `TSInt`/`TSPtr`
  (`upstream:plugins/eva/src/values/offsm_value.ml:469`, `upstream:plugins/eva/src/values/offsm_value.ml:452-460`);
  no `scalar_type` stands for a float type wider than 64 bits.
- [C8] The record `prod_val` pairs a CvalueVerified `cval` with an `offsm_or_top`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2186-2189`); it models the pair handled by the upstream
  reduced-product hook between CVal and Offsm (`upstream:plugins/eva/src/values/offsm_value.ml:486-542`).
- [C9] `bw_expr` has five constructors; an lvalue is `BELval` of a location, a width and a signedness that
  the caller supplies (`bitwise-offsm-verified/rocq/OffsmDomain.v:2625-2630`). Upstream `extract_expr` and
  `extract_lval` receive Eva AST expressions and precise locations
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:154-183`).
- [C10] Left out or replaced: the endianness that upstream reads from `Machine.little_endian ()`
  (`upstream:plugins/eva/src/values/offsm_value.ml:270`, `upstream:plugins/eva/src/values/offsm_value.ml:293`,
  `upstream:plugins/eva/src/values/offsm_value.ml:305`) is an explicit argument `le`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1552`); the `Binary_cache` memoisation
  (`upstream:plugins/eva/src/values/offsm_value.ml:135-138`, `upstream:plugins/eva/src/values/offsm_value.ml:248-260`)
  has no counterpart; hash-consing is only the parameters `intern`, `fast_eq`, `val_fast_eq` of the `_hc`
  functions, set to the identity and to constant `false` in the non-`_hc` versions
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:607-635`); the constant `store_redundant = false`
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:12`) is the argument of `bw_cexp_norm_val`
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:33-39`).
- [C11] Upstream functions with no operation of that name in either `Extraction` command
  (`bitwise-offsm-verified/rocq/Extract.v:350-413`,
  `bitwise-offsm-verified/rocq/ExtractDiff.v:155-288`): `replace_base`, `resolve_functions`, the `assume_*`
  functions and `constant` of `Offsm` (`upstream:plugins/eva/src/values/offsm_value.ml:399-418`); `update`,
  `relate`, `initialize_variable_using_type`, `initialize_variable`, `logic_assign` and
  `start_recursive_call` of `D`, of which `logic_assign` is a `kill` and `start_recursive_call` a
  `remove_variables` upstream (`upstream:plugins/eva/src/domains/offsm_domain.ml:106`,
  `upstream:plugins/eva/src/domains/offsm_domain.ml:145-147`, `upstream:plugins/eva/src/domains/offsm_domain.ml:186-209`);
  and the widening hints (`upstream:plugins/eva/src/domains/offsm_domain.ml:69-71`).

## 2. Concretisation

- [C12] `gamma_offsm_val le w v cw` (`bitwise-offsm-verified/rocq/BitwiseTypes.v:129-133`): for `Top` it is
  `True`; for `O om` it is `gamma_offsetmap le om` applied to `cw` with every bit outside `[0, w)` replaced by
  `CB_bit false`. `gamma_offsetmap`, `gamma_v` and `wf_offsetmap` are not defined in this stage; they are
  in scope through the imports at `bitwise-offsm-verified/rocq/BitwiseTypes.v:9-11`.
- [C13] The concrete objects are bit vectors (`cword`) whose bits are `CB_bit b`, `CB_uninit` or `CB_esc`, the
  three cases of `cbit_bnot` (`bitwise-offsm-verified/rocq/OffsmValue.v:29-34`); so the concretisation of an
  offsetmap can contain uninitialised and escaping bits, and `Top` accepts them
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:126-128`).
- [C14] `gamma_offsm_int le w signed v z` requires `0 < w`, `z` in the signed or unsigned range of `w` bits, and
  `gamma_offsm_val` of `cw_of_Z_endian le w z` (`bitwise-offsm-verified/rocq/BitwiseTypes.v:136-140`), which
  sets bit `k` to `Z.testbit z (bit_pos le w k)` (`bitwise-offsm-verified/rocq/BitwiseTypes.v:123-124`).
  `bit_pos` is not defined in this stage; two lemmas give `k` for `le = true` and `w - 1 - k` for
  `le = false` on `0 <= k < w` (`bitwise-offsm-verified/rocq/BitwiseTypes.v:238-246`).
- [C15] `gamma_offsm_bytes` with `cw_of_bytes` and `bytes_wf` is defined
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:145-157`) and no statement uses `gamma_offsm_bytes`; outside
  that definition, only the one-byte Theorems `cw_of_bytes_8bit_le` and `cw_of_bytes_8bit_be` use `cw_of_bytes`
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:283-301`).
- [C16] `gamma_bw_state env le st cs` (`bitwise-offsm-verified/rocq/OffsmDomain.v:71-78`): `BWBottom` is
  `False`, `BWTop` is `True`, and `BWMap m` requires, for every base `b >= 0`,
  `gamma_base le (env b) (bw_find_or_default env b m) (cs_live cs b) (cs_mem cs b)`. `gamma_base`, `cstate`,
  `cs_live` and `cs_mem` are not defined in this stage; they are in scope through the imports at
  `bitwise-offsm-verified/rocq/OffsmDomain.v:28-34`. Bases with a negative identifier are not constrained.
- [C17] Bottom: `bw_bottom_sound` proves the concretisation of `bw_bottom` empty
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:234`). `offsm_or_top` has no bottom constructor; a bottom value is
  the `Bottom` of `or_bottom` returned by `ov_basic_copy`, `ov_basic_paste`, `ov_basic_add` and `ov_narrow`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:106-111`, `bitwise-offsm-verified/rocq/OffsmValue.v:127-130`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:1909-1919`).
- [C18] Top: `bw_top_sound` (`bitwise-offsm-verified/rocq/OffsmDomain.v:237`) and `gamma_offsm_val_top`
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:217`) hold of every concrete state or word. `bw_empty` is
  `BWMap pt_empty` (`bitwise-offsm-verified/rocq/OffsmDomain.v:221`), every base then reads as the default of
  `vou_top`, `bw_default_vou := vou_top` (`bitwise-offsm-verified/rocq/BitwiseTypes.v:170`), and
  `bw_empty_sound` needs `wf_env` and `cs_static_live` (`bitwise-offsm-verified/rocq/OffsmDomain.v:240-241`).
- [C19] Branches that hold of every concrete value: `gamma_offsm_val` of `Top`
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:131`), `gamma_bw_state` of `BWTop`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:74`), the `BitZeroOne` branch of `ov_read_bit_sound`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:392`) and of `gamma_bit_info`
  (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:47`).
- [C20] The concrete operators are pointwise (`bitwise-offsm-verified/rocq/OffsmValue.v:61-64`): an and with a
  `CB_bit false` operand gives `CB_bit false`, an or with a `CB_bit true` operand gives `CB_bit true`, and
  otherwise a non-`CB_bit` operand gives `CB_esc` if either is `CB_esc`, else `CB_uninit`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:36-52`); xor gives `CB_esc` or `CB_uninit` as soon as one operand
  is not a `CB_bit` (`bitwise-offsm-verified/rocq/OffsmValue.v:54-59`).
- [C21] `cword_shift` and `cword_cast` (`bitwise-offsm-verified/rocq/OffsmValue.v:66-94`) define shifts and
  casts on positions `0 <= k < w` by direction and `le`: a signed right shift copies `cw (w - 1)`
  (little-endian) or `cw 0` (big-endian), a signed extension copies `cw (old_w - 1)` or `cw 0`, unsigned
  ones fill with `CB_bit false`, and positions
  outside the result width are `CB_bit false`. `cword_shift` itself does not test the range of `n`.

## 3. Well-formedness

- [C22] `wf_offsm_val w v` (`bitwise-offsm-verified/rocq/BitwiseTypes.v:114-118`): for `Top`, `0 <= w`; for
  `O om`, `0 < w`, `wf_offsetmap om` and `om_size om = w`.
- [C23] `wf_bw_state env st` (`bitwise-offsm-verified/rocq/OffsmDomain.v:61-69`): `BWBottom` and `BWTop` are
  always well formed; `BWMap m` requires `wf_ptree m` and `wf_binding env b om` for every binding. The proof of
  `bw_fod_wf` destructs `wf_binding env b om` into three parts and uses the last two as `wf_offsetmap om` and
  `size_from_validity (bi_validity (env b)) = Value (om_size om)`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:194-200`); `wf_binding` is not defined in this stage.
- [C24] Value operations with a well-formedness statement: `ov_default_wf`, `ov_inject_wf` (premise
  `wf_vou v`), `ov_basic_find_wf`, `ov_explode_wf`, `ov_bnot_wf`, `ov_shift_wf` (premise `0 <= size`, result
  size `size`), `ov_cast_wf` (result `wf_offsm_val (Z.max 0 new_size)`), `ov_join_wf`, `ov_widen_wf`,
  `ov_narrow_wf`, `ov_forward_unop_wf`, `ov_forward_binop_wf`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:132`, `bitwise-offsm-verified/rocq/OffsmValue.v:151`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:209-210`, `bitwise-offsm-verified/rocq/OffsmValue.v:767-768`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:1482`, `bitwise-offsm-verified/rocq/OffsmValue.v:1645-1648`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:1769-1771`, `bitwise-offsm-verified/rocq/OffsmValue.v:1938-1939`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:1969-1970`, `bitwise-offsm-verified/rocq/OffsmValue.v:2000-2003`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:2062-2063`, `bitwise-offsm-verified/rocq/OffsmValue.v:2084-2086`).
- [C25] `ov_bitwise_wf` is stated over `ov_map2` applied to `ov_aux_and`/`ov_aux_or`/`ov_aux_xor`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1160-1164`), not over `ov_bitwise_or`/`and`/`xor`, which apply
  `ov_explode` to both operands first (`bitwise-offsm-verified/rocq/OffsmValue.v:877-884`); the composition
  is covered by `ov_forward_binop_wf` (`bitwise-offsm-verified/rocq/OffsmValue.v:2084-2103`).
- [C26] Domain operations with a well-formedness statement: `bw_join_wf`, `bw_widen_wf`, `bw_narrow_wf`,
  `bw_kill_wf` (premise `wf_loc`), `bw_store_wf` and `bw_assign_wf` (premises `wf_loc`, `wf_offsm_val wv v`),
  `bw_find_loc_wf` (result `wf_offsm_val sz` when `loc_size = SValue sz` and `0 < sz`), `bw_filter_base_wf`,
  `bw_remove_variables_wf` and its three wrappers, `bw_start_call_wf`, `bw_assume_wf`, `bw_filter_shape_hc_wf`
  and `bw_overwrite_hc_wf` (`bitwise-offsm-verified/rocq/OffsmDomain.v:677-678`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:740-741`, `bitwise-offsm-verified/rocq/OffsmDomain.v:1679-1680`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:2246-2247`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2477-2479`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:2557-2560`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2719-2720`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:2836-2908`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2937-2939`).
- [C27] No well-formedness statement exists for `ov_basic_copy`, `ov_basic_paste`, `ov_basic_add`,
  `ov_to_offsm`, `ov_reduced_unop`, `ov_reduced_binop`, `ov_reduced_cast`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:106-130`, `bitwise-offsm-verified/rocq/OffsmValue.v:2157-2245`),
  for `bw_extract_expr`, or for `bw_cexp_extract_lval_fold` and `bw_cexp_overwrite_hc`
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:354-384`). The three theorems named `bw_extract_expr_wf_unop`,
  `_binop` and `_cast` are about `ov_forward_unop`, `ov_forward_binop` and `ov_forward_cast` and do not
  mention `bw_extract_expr` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2653-2663`).
- [C28] Premises that no statement of the stage establishes: `wf_env env` (for example
  `bitwise-offsm-verified/rocq/OffsmDomain.v:1027`), `wf_loc` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2485`),
  `cs_static_live` (`bitwise-offsm-verified/rocq/OffsmDomain.v:80-82`) and `CvalTypes.wf_cval 200 cv`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2405`). `wf_env` and `wf_loc` are not defined in this stage
  (they are in scope through the imports at `bitwise-offsm-verified/rocq/OffsmDomain.v:28-34`); in the
  stage's statements all four occur only as premises.

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C29] `api_exported_ops` (shape none) is the constant `65` (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:174`), the
  number of `api_*` definitions: 33 value operations, 22 domain operations, 8 upstream models
  (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:20-172`) and 2 Frama-C-facing compositions
  (`api_ov_join_fast`, `api_ov_narrow_fast`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:298-304`); no
  statement is about it. Extraction is split across two files under identical directives: `Extract.v`
  extracts the 55 roots that Frama-C names (12 `api_*` operations plus direct roots from the stage and
  sibling theories) to `bitwise_offsm_rocq.ml` (`bitwise-offsm-verified/rocq/Extract.v:350-413`), while
  `ExtractDiff.v` extracts all 124 roots (every root of `Extract.v`, the remaining operations and
  `api_exported_ops`) to `bitwise_offsm_diff_rocq.ml` (`bitwise-offsm-verified/rocq/ExtractDiff.v:155-288`).
- [C30] `api_ov_default`: `ov_default_wf`, `ov_default_size` (`0 <= size`) and `ov_default_sound`, which for
  `0 < size` puts the all-`CB_bit false` word in the concretisation
  (`bitwise-offsm-verified/rocq/OffsmValue.v:132-145`). Over-approximation of one word.
- [C31] `api_ov_inject`: `ov_inject_wf` (`wf_vou v`), `ov_inject_size` and `ov_inject_sound`: for `0 < size`
  and `gamma_v le size v cw`, the offsetmap contains `cw` masked to `[0, size)`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:151-164`). Over-approximation.
- [C32] `api_ov_basic_copy` and `api_ov_basic_paste`: no Theorem names `ov_basic_copy` or `ov_basic_paste`;
  they call `om_copy_slice` and `om_paste_slice`, which are not defined in this stage
  (`bitwise-offsm-verified/rocq/OffsmValue.v:106-111`), whose lemmas `om_copy_slice_wf` and
  `om_paste_slice_wf` are used inside the proof of `ov_shift_wf`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1663-1671`). Shape: none.
- [C33] `api_ov_basic_find`: `ov_basic_find_wf` and `ov_basic_find_sound`: with `0 < size`, `0 <= start` and
  `start + size <= om_size m`, the result's `gamma_v` contains the bits read from `start`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:209-219`). Over-approximation; the three premises restrict the
  range.
- [C34] `api_ov_basic_add`: shape none, no statement. The definition sets the flags to initialised and not escaping and
  calls `om_update` with `exact` true and the constant `200`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:127-130`), like upstream `basic_add`
  (`upstream:plugins/eva/src/values/offsm_value.ml:56-62`).
- [C35] `api_ov_read_bit`: `ov_read_bit_sound`: for `0 <= bit < om_size m`, `BitZero` implies the bit is
  `CB_bit false`, `BitOne` implies `CB_bit true`, `BitZeroOne` implies nothing
  (`bitwise-offsm-verified/rocq/OffsmValue.v:385-393`). Over-approximation with a range premise on `bit`.
- [C36] `api_ov_explode`: `ov_explode_wf`, `ov_explode_size` and `ov_explode_sound`: every memory in the
  concretisation of `m` is in that of `ov_explode le m` (`bitwise-offsm-verified/rocq/OffsmValue.v:767-788`).
  Over-approximation; the converse inclusion is not stated.
- [C37] `api_ov_bitwise_or`, `api_ov_bitwise_and`, `api_ov_bitwise_xor`: shape none under these names, over-approximation
  through the statements named below; no Theorem names
  `ov_bitwise_or`/`and`/`xor`. `ov_bitwise_sound` states that when `ov_map2` of the matching `ov_aux_*`
  returns `Some m'`, `m'` contains `cword_bor`/`band`/`bxor` of the operands' memories
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1319-1330`); the composition with `ov_explode` is stated through
  `ov_forward_binop_sound` (`bitwise-offsm-verified/rocq/OffsmValue.v:2105-2111`). The `None` result (sizes
  differ, `bitwise-offsm-verified/rocq/OffsmValue.v:874-875`) has no statement.
- [C38] `api_ov_bnot`: `ov_bnot_wf`, `ov_bnot_size`, `ov_bnot_sound` (`gamma_offsetmap le m M` implies
  `gamma_offsetmap le (ov_bnot m) (cword_bnot M)`) and the re-export `api_ov_bnot_sound`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1482-1495`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:180-183`).
  Over-approximation; no premise beyond `wf_offsetmap m`.
- [C39] `api_ov_shift`: `ov_shift_wf` and `ov_shift_sound`/`api_ov_shift_sound`: with `0 < size`,
  `om_size m = size` and `0 <= n < size`, the result contains `cword_shift le size signed dir n cw`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1674-1678`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:186-191`).
  Over-approximation; the branch for `n` outside `[0, size)` (`bitwise-offsm-verified/rocq/OffsmValue.v:1553-1554`)
  has no soundness statement.
- [C40] `api_ov_cast`: `ov_cast_wf` and `ov_cast_sound`/`api_ov_cast_sound`: with `0 < old_size`,
  `0 < new_size` and `om_size m = old_size`, the result at `new_size` contains
  `cword_cast le old_size new_size signed cw` (`bitwise-offsm-verified/rocq/OffsmValue.v:1769-1803`,
  `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:194-198`). Over-approximation.
- [C41] `api_ov_top` (shape none under that name) is `Top` (`bitwise-offsm-verified/rocq/OffsmValue.v:1886`);
  no Theorem names `ov_top`;
  `wf_offsm_val_top` (`0 <= w`) and `gamma_offsm_val_top` are about the constructor
  (`bitwise-offsm-verified/rocq/BitwiseTypes.v:214-218`).
- [C42] `api_ov_is_included`: `ov_is_included_refl` and `ov_is_included_sound`/`api_ov_is_included_sound`:
  for two values well formed at the same `w`, a `true` answer transfers membership from `o1` to `o2`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1921-1936`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:219-223`).
  Over-approximation (soundness of a `true` answer); a `false` answer has no statement.
- [C43] `api_ov_join`: `ov_join_wf`, `ov_join_sound_l` and `ov_join_sound_r` (both operands well formed at
  the same `w`), re-exported as `api_ov_join_sound_l`/`_r`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1938-1967`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:201-210`).
  Over-approximation (an upper bound); no statement that it is the least one. `api_ov_join_fast`
  (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:298-300`) short-circuits on a caller equality test `eq`
  before calling `ov_join`: `api_ov_join_fast_sound_l` (no premise on `eq`) and `api_ov_join_fast_sound_r`
  (premise `forall a b, eq a b = true -> a = b`) (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:306-325`);
  over-approximation, with no `_wf` statement of its own.
- [C44] `api_ov_widen`: `ov_widen_wf`, `ov_widen_sound_l`, `ov_widen_sound_r`, over-approximation, the same shape as the join
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1969-1998`). No statement about termination of increasing chains.
- [C45] `api_ov_narrow`: `ov_narrow_wf` and `ov_narrow_sound`/`api_ov_narrow_sound`: if `cw` is in both
  operands, `ov_narrow` returns some `Value r` that contains `cw`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2000-2034`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:213-216`).
  Over-approximation of the intersection. `api_ov_narrow_fast`
  (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:302-304`) short-circuits on a caller equality test `eq`
  before calling `ov_narrow`: `api_ov_narrow_fast_sound` (over-approximation of the intersection, no premise
  on `eq`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:327-336`), with no `_wf` statement of its own.
- [C46] `api_ov_forward_unop`: `ov_forward_unop_wf` for every operator, and the over-approximation
  `ov_forward_unop_sound` for
  `BwBNot` on `O m` only (`bitwise-offsm-verified/rocq/OffsmValue.v:2062-2074`). `BwNeg` and `BwLNot` return
  `Top` (`bitwise-offsm-verified/rocq/OffsmValue.v:2036-2040`); the stage defines no concrete operator for them.
- [C47] `api_ov_forward_binop`: `ov_forward_binop_wf` (both operands well formed at `w`) and the
  over-approximation
  `ov_forward_binop_sound` under the premise `op = BwBAnd \/ op = BwBOr \/ op = BwBXor`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2084-2111`). The ten other operators return `Top`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2047`) and have no statement.
- [C48] `api_ov_forward_cast`: shape none under that name; no Theorem has `ov_forward_cast` as its subject.
  `bw_extract_expr_wf_cast`
  gives well-formedness for `STInt` to `STInt` with `0 < w2` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2661-2663`),
  and `bw_cexp_forward_cast_int_sound` with `dst_is_bool = false` unfolds to it for `STInt` to `STInt`
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:107-121`). Casts from or to `STPtr` and `STFloat` have no statement.
- [C49] `api_ov_backward_unop`, `api_ov_backward_binop`, `api_ov_backward_cast` (shape none) return `None`, `(None, None)`
  and `None` for every input (`bitwise-offsm-verified/rocq/OffsmValue.v:2058-2060`), as upstream returns
  `Value None` and `Value (None, None)` (`upstream:plugins/eva/src/values/offsm_value.ml:441-448`); no statement.
- [C50] `api_ov_to_offsm`: shape none, no statement. On `Top` it injects `vou_of_cval cv` at `scalar_bits st` when that
  width is positive (`bitwise-offsm-verified/rocq/OffsmValue.v:2157-2164`); `CvalOffsetmapBridge` is required
  from CvalueVerified (`bitwise-offsm-verified/rocq/OffsmValue.v:19`).
- [C51] `api_ov_strengthen_v`: `ov_strengthen_v_sound_int`/`api_ov_strengthen_v_sound_int`: with `0 < w`,
  `wf_offsm_val w o`, `wf_cval 200 cv`, `gamma_cval cv (CCInt z)` and `gamma_offsm_int le w sg o z`, the result
  for `STInt w sg` still contains `CCInt z` (`bitwise-offsm-verified/rocq/OffsmValue.v:2403-2408`,
  `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:226-231`). Over-approximation for integer types and for an
  integer that both components contain; `STPtr` and `STFloat` have no statement.
- [C52] `api_ov_reduced_unop`, `api_ov_reduced_binop` and `api_ov_reduced_cast`: shape none; no general statement about
  concrete values (`bitwise-offsm-verified/rocq/OffsmValue.v:2191-2245`). The only theorem that evaluates
  one of them is `fixed_shift_strengthen_satisfies_spec`, for one input of `ov_reduced_binop`
  (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:235-247`).
- [C53] `api_ov_float32_bits_to_offsm` and `api_ov_float64_bits_to_offsm`: `ov_float32_bits_to_offsm_sound`
  and `ov_float64_bits_to_offsm_sound`: for bits `b` in `[0, 2^32)` (resp. `2^64`) with
  `flt32_of_bits b = f`, the result is well formed, contains `b` as an unsigned integer, and the value
  read back from its offsetmap by `ov_basic_find`, reinterpreted as a float, contains `CCFloat32 f`
  (resp. `CCFloat64 f`)
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2279-2287`, `bitwise-offsm-verified/rocq/OffsmValue.v:2319-2327`).
  Over-approximation with a range premise on `b`.
- [C54] `api_ov_bool_cast_fixed` (shape none under that name) is defined as `ov_cast le old_w new_w sg m`
  (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:90-92`), the same body as `api_ov_cast`; no Theorem names
  it, and `ov_cast_sound` relates it to `cword_cast`, a bit truncation or extension, not to a `_Bool`
  conversion.
- [C55] `api_bw_bottom` and `api_bw_top`: `bw_bottom_wf`, `bw_top_wf`, `bw_bottom_sound` (empty
  concretisation) and `bw_top_sound` (every state) (`bitwise-offsm-verified/rocq/OffsmDomain.v:223-238`).
  Exact descriptions of the two constants.
- [C56] `api_bw_empty`: `bw_empty_wf` and `bw_empty_sound`/`api_bw_empty_sound`, under `wf_env env` and
  `cs_static_live env cs` (`bitwise-offsm-verified/rocq/OffsmDomain.v:229-245`,
  `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:234-235`). Over-approximation of states in which every valid
  non-allocated base is live.
- [C57] `api_bw_join` and `api_bw_widen`: `bw_join_wf`, `bw_join_sound_l`, `bw_join_sound_r`, `bw_widen_wf`,
  `bw_widen_sound_l`, `bw_widen_sound_r` (`bitwise-offsm-verified/rocq/OffsmDomain.v:677-761`); only
  `api_bw_join_sound_l` is re-exported (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:238-241`).
  Over-approximation; no statement about termination of the widening.
- [C58] `api_bw_is_included`: `bw_is_included_sound`/`api_bw_is_included_sound`: under `wf_env` and well-formed
  states, a `true` answer transfers membership from `st1` to `st2`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:1026-1029`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:249-252`).
  Over-approximation (soundness of a `true` answer).
- [C59] `api_bw_narrow`: `bw_narrow_wf` and `bw_narrow_sound`/`api_bw_narrow_sound`: under `wf_env`, a state in
  both concretisations is in that of the result (`bitwise-offsm-verified/rocq/OffsmDomain.v:1679-1693`,
  `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:243-246`). Over-approximation of the intersection.
- [C60] `api_bw_kill_bases`: shape none among audited statements; no Theorem. The Lemmas `bw_kill_bases_hc_wf` and
  `bw_kill_bases_hc_sound` are
  about `bw_kill_bases_hc` (`bitwise-offsm-verified/rocq/OffsmDomain.v:1958-1978`) and have no
  `Print Assumptions` line (`bitwise-offsm-verified/rocq/Extract.v:87-131`). The sound lemma has the premise
  `(forall o, gamma_addr addr b o -> Logic.True)`, which every input satisfies
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:1976`).
- [C61] `api_bw_paste_offsetmap`: shape none among audited statements; no Theorem. The Lemmas `bw_paste_offsetmap_hc_wf` and
  `bw_paste_offsetmap_hc_sound` (premises `om_size from = n`, `gamma_offsetmap le from Msrc`,
  `gamma_addr dst b o`, liveness and `valid_access`; conclusion for the state where base `b` receives the `n`
  bits of `Msrc` at `o`) are about the `_hc` variant (`bitwise-offsm-verified/rocq/OffsmDomain.v:2036-2063`)
  and have no `Print Assumptions` line.
- [C62] `api_bw_kill`: `bw_kill_wf` and `bw_kill_sound`: with `gamma_loc loc b o`, `cs_live cs b = true`, and
  for a size `SValue sz` either `sz <= 0` with unchanged memory or `valid_access` with memory
  `mem_write_slice (cs_mem cs b) o sz cw` for any `cw`, and for `STop` any memory of base `b` when its validity
  is not `VInvalid` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2246-2250`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:2362-2373`). Over-approximation of a write to one base.
- [C63] `api_bw_store`: `bw_store_wf` and `bw_store_sound`/`api_bw_store_sound`: as for `bw_kill`, plus
  `0 < sz`, `wf_offsm_val sz v`, `gamma_offsm_val le sz v cw`, and for `SValue szd` with `0 < szd` the equality
  `szd = sz`; the written bits are `cw` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2477-2501`,
  `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:255-269`). Over-approximation.
- [C64] `api_bw_assign`: `bw_assign` is `bw_store` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2405-2407`) and
  `bw_assign_wf`/`bw_assign_sound` are proved by `exact bw_store_wf`/`exact bw_store_sound`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2503-2523`); over-approximation, with the premises of [C63].
- [C65] `api_bw_find_loc`: `bw_find_loc_wf` and `bw_find_loc_sound`/`api_bw_find_loc_sound`: for
  `loc_size loc = SValue sz` with `0 < sz`, a base `b` and offset `o` in the location, `b` live and
  `valid_access (env_validity env b) o sz`, the result contains the `sz` bits of base `b` from `o`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2557-2585`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:272-278`).
  Over-approximation; a location of size `STop` is not covered.
- [C66] `api_bw_extract_lval` is `bw_find_loc` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2553-2555`); no
  Theorem names `bw_extract_lval` (shape none under that name); by its definition the statements of [C65] apply.
- [C67] `api_bw_extract_expr`: no statement about its result (see [C27];
  `bitwise-offsm-verified/rocq/OffsmDomain.v:2641-2663`). Shape: none.
- [C68] `api_bw_assume`: `bw_assume_wf` and `bw_assume_sound`/`api_bw_assume_sound`: if the concrete bits of
  base `b` at `o` over `sz` bits are in `expected`, with `loc_size loc = SValue sz`, `valid_access` and
  liveness, the state stays in the concretisation of the result
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2937-2957`, `bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:281-289`).
  Over-approximation (soundness of a reduction).
- [C69] `api_bw_filter_base`: `bw_filter_base_wf` and `bw_filter_base_sound`: for `cs'` that agrees with `cs`
  outside the removed bases and in which every removed base `b >= 0` satisfies `gamma_base` of its default
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2719-2749`). Over-approximation with a premise on `cs'`.
- [C70] `api_bw_remove_variables`, `api_bw_enter_scope`, `api_bw_leave_scope`, `api_bw_finalize_call`: the
  last three are `bw_remove_variables` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2817-2834`); each has a
  `_wf` and a `_sound` theorem with the premises `wf_env`, `cs_agree_outside (fun b => In b vars) cs cs'` and
  `cs_static_live env cs'` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2836-2896`). Over-approximation.
- [C71] `api_bw_start_call`: `bw_start_call_wf` only, under `Forall` of `wf_loc` and of some well-formed width
  for each formal (`bitwise-offsm-verified/rocq/OffsmDomain.v:2898-2902`). Well-formedness only; no statement
  about concrete states.
- [C72] `bw_join_hc`, `bw_widen_hc`, `bw_narrow_hc`: over-approximation, as the non-`_hc` theorems, plus the
  premises `forall t, intern t = t`, `fast_eq a b = true` implies equal lookups, and
  `val_fast_eq v1 v2 = true` implies `v1 = v2` (`bitwise-offsm-verified/rocq/OffsmDomain.v:637-738`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:1591-1629`). `bw_is_included_hc` takes no `intern`;
  `bw_is_included_hc_sound` has the two premises on `fast_eq` and `val_fast_eq` and `wf_env`, and states
  soundness of a `true` answer (`bitwise-offsm-verified/rocq/OffsmDomain.v:791-796`).
- [C73] `bw_kill_hc` and `bw_store_hc`: over-approximation, by `bw_kill_hc_wf`, `bw_kill_hc_sound`,
  `bw_store_hc_wf`, `bw_store_hc_sound`, each with the premise `forall t, intern t = t`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2218-2283`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2409-2441`).
  `bw_kill_bases_hc` and `bw_paste_offsetmap_hc` have only the Lemmas of [C60] and [C61].
- [C74] `bw_assign_hc`, `bw_assume_hc`, `bw_filter_base_hc`, `bw_remove_variables_hc`, `bw_enter_scope_hc`,
  `bw_leave_scope_hc`, `bw_finalize_call_hc`, `bw_start_call_hc`: shape none; no Theorem or Lemma names them; the
  statements of their non-`_hc` counterparts fix `intern` to `fun t => t`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2684-2685`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2716-2717`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:2829-2831`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2933-2935`).
- [C75] `bw_filter_shape_hc` and `bw_overwrite_hc`: well-formedness only (`bw_filter_shape_hc_wf` with
  `wf_pset shape`, `bw_overwrite_hc_wf`) (`bitwise-offsm-verified/rocq/OffsmDomain.v:2751-2779`).
- [C76] Direct sibling-theory roots in `Extract.v` (`bitwise-offsm-verified/rocq/Extract.v:352-372`,
  required at `bitwise-offsm-verified/rocq/Extract.v:14-16`, `bitwise-offsm-verified/rocq/Extract.v:27-30`):
  `HptTree.pt_find`, `pt_empty`, `pt_add`, `HptTreeOps.pt_to_list`, `HptSet.ps_empty`, `ps_add`
  (HptmapVerified; `HptSet.ps_of_list` is in `ExtractDiff.v` only,
  `bitwise-offsm-verified/rocq/ExtractDiff.v:239`), `VOrUninit.mk_v_int`, `vou_top`, `vou_is_isotropic`,
  `OffsetmapSpec.mk_norm_slice`, `slice_restrict`, `om_size`, `om_create_isotropic` (OffsetmapVerified),
  `IvalSpec.top` (IvalVerified), and `IvalUnified.flt32_to_bits`, `flt32_of_bits`, `flt64_to_bits`,
  `flt64_of_bits` (CvalueVerified); shape none in this stage, which proves nothing about them. `Extract.v`
  also names four stage helpers directly (`bitwise-offsm-verified/rocq/Extract.v:374-376`,
  `bitwise-offsm-verified/rocq/Extract.v:394`): `OffsmValue.ov_map2` (covered on `ov_aux_*` by [C37]),
  `OffsmValue.ov_sign_bit` (shape none), `OffsmValue.ov_signed_default` (Lemmas
  `ov_signed_default_wf`/`_size`/`_sound`, not in `Print Assumptions`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:1599-1623`), and `BitwiseCexp.bw_cexp_is_empty_or_top` (shape
  none, `bitwise-offsm-verified/rocq/BitwiseCexp.v:348`).
- [C77] `bw_cexp_is_single_slice` (one-element list test) and `bw_cexp_to_offsm`: shape none, no statement
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:25-29`, `bitwise-offsm-verified/rocq/BitwiseCexp.v:129-139`).
- [C78] `bw_cexp_norm_val`: `bw_cexp_norm_val_wf` and `bw_cexp_norm_val_sound` (membership is kept, with no
  well-formedness premise) (`bitwise-offsm-verified/rocq/BitwiseCexp.v:41-54`). Over-approximation.
- [C79] `bw_cexp_inject_int`: `bw_cexp_inject_int_wf` (`0 <= size`) and `bw_cexp_inject_int_nonpos_top`
  (`size <= 0` gives `Top`) (`bitwise-offsm-verified/rocq/BitwiseCexp.v:61-75`): well-formedness only, and
  an exact equation for non-positive sizes; no statement about the concrete value injected.
- [C80] `bw_cexp_forward_cast`: `bw_cexp_forward_cast_int_wf` and `bw_cexp_forward_cast_int_sound` for
  `Some (STInt ...)` to `Some (STInt ...)` only, for both values of `dst_is_bool`, concluding membership of
  `cword_cast le old_sz new_sz sg cw` (`bitwise-offsm-verified/rocq/BitwiseCexp.v:91-121`).
  Over-approximation for integer-to-integer casts; other type pairs have no statement.
- [C81] `bw_cexp_reduced_unop_plan`, `bw_cexp_reduced_binop_prep`, `bw_cexp_reduced_binop_finish`,
  `bw_cexp_reduced_cast_finish`, `bw_cexp_extract_lval_fold`: shape none on concrete values; their theorems
  are exact equations that state only which constructor or
  component is returned (`float_uses_core`, `int_narrows`, `shift_preserves_rhs`, `shiftlt_keeps_native`,
  `top_keeps_native`, `volatile_top`, `nonscalar_top`) (`bitwise-offsm-verified/rocq/BitwiseCexp.v:158-170`,
  `bitwise-offsm-verified/rocq/BitwiseCexp.v:187-193`, `bitwise-offsm-verified/rocq/BitwiseCexp.v:214-220`,
  `bitwise-offsm-verified/rocq/BitwiseCexp.v:277-281`, `bitwise-offsm-verified/rocq/BitwiseCexp.v:362-372`);
  none is about concrete values.
- [C82] `bw_cexp_rewrap_integer`: `bw_cexp_rewrap_integer_mismatch_none` and
  `bw_cexp_rewrap_integer_sound_int` (the premises of [C51] plus `= Some cv'`)
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:234-253`). Over-approximation.
- [C83] `bw_cexp_store_loc_hc`: `bw_cexp_store_loc_hc_wf` and `bw_cexp_store_loc_hc_sound`, with the premises
  of `bw_store_hc_sound` (`bitwise-offsm-verified/rocq/BitwiseCexp.v:292-328`); over-approximation. It always
  passes `exact = true`
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:287-290`).
- [C84] `bw_cexp_overwrite_hc`: shape none, no statement (`bitwise-offsm-verified/rocq/BitwiseCexp.v:376-384`).
- [C85] `bw_cmp_offsm` and `bw_cmp_offsm_or_top`: only reflexivity, an exact equation on equal arguments
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:499-511`);
  no antisymmetry, transitivity or agreement with equality. `bw_hash_offsm` and `bw_hash_offsm_or_top`: shape
  none, no statement, in particular none relating hashes of values that `bw_cmp_offsm` finds equal
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:484-491`).
- [C86] The six value-level upstream models `api_ov_merge_split_rem_upstream`, `api_ov_read_bit_upstream`,
  `api_ov_signed_default_upstream`, `api_ov_bnot_float_upstream`, `api_ov_merge_mismatch_upstream`,
  `api_ov_reduced_shift_upstream` have no soundness statement (shape none); each has one `refute_buggy_*`
  theorem, stated for one fixed input (for `bnot_float`, for every `m`) (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:25-29`,
  `bitwise-offsm-verified/rocq/NegativeWitnesses.v:61-69`, `bitwise-offsm-verified/rocq/NegativeWitnesses.v:92-112`,
  `bitwise-offsm-verified/rocq/NegativeWitnesses.v:137-141`, `bitwise-offsm-verified/rocq/NegativeWitnesses.v:169-175`,
  `bitwise-offsm-verified/rocq/NegativeWitnesses.v:225-233`).
- [C87] The two domain-level models `api_bw_store_top_size_upstream` and `api_bw_store_size0_garbled_upstream`
  have no soundness statement (shape none); they have `refute_buggy_domain_store_top_size_crash` (`None` for
  every `STop` location) and `refute_buggy_domain_store_size0_garbled_dst` (with `wf_env` and `cs_static_live`, the model
  maps `bw_empty` to `BWBottom` and loses a state of `bw_empty`)
  (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:195-200`, `bitwise-offsm-verified/rocq/NegativeWitnesses.v:254-265`).
- [C88] The CompCert bridge theorems are over-approximations against CompCert integer operations and
  restrict widths: the cast theorems require `0 < old_w <= 32` and `new_w <= 32`
  (`bitwise-offsm-verified/rocq/BitwiseCompCertBridge.v:92-97`,
  `bitwise-offsm-verified/rocq/BitwiseCompCertBridge.v:136-141`);
  not, bitwise and shift theorems are for 32-bit offsetmaps, shifts with `Int.unsigned sh < 32`
  (`bitwise-offsm-verified/rocq/BitwiseCompCertBridge.v:169-238`); the store theorem admits chunks `Mbool`,
  8-, 16- and 32-bit integers only (`bitwise-offsm-verified/rocq/BitwiseCompCertBridge.v:367-383`).
- [C89] `bridge_clight_bitwise_and_assign_sound`, an over-approximation, covers one statement shape,
  `x = tmp & mask` on `unsigned int` with `ofs = 0`, and concludes, when the abstract result is an offsetmap,
  that some `cs'` matches the final CompCert memory and lies in the concretisation of the assigned state;
  for a `Top` result it concludes `True` (`bitwise-offsm-verified/rocq/BitwiseCompCertBridge.v:464-488`).

## 5. Fidelity to upstream

- [C90] `ov_aux_or`, `ov_aux_and` and `ov_aux_xor` follow upstream `aux_or`, `aux_and`, `aux_xor` test by test
  (`bitwise-offsm-verified/rocq/OffsmValue.v:856-872`, `upstream:plugins/eva/src/values/offsm_value.ml:217-242`),
  including the xor result for equal concrete ranges, a zero with remainder 0 and modulus 1
  (`upstream:plugins/eva/src/values/offsm_value.ml:241`).
- [C91] Candidate (not recorded): two shortcut tests are stricter than upstream. `ov_is_all_ones` also
  requires `sl_modu s = size` (`bitwise-offsm-verified/rocq/OffsmValue.v:803-806`), whereas upstream
  `is_all_ones` ignores the value size `_size_v` (`upstream:plugins/eva/src/values/offsm_value.ml:203-207`);
  `ov_same_concr` also requires the value to be initialised and not escaping
  (`bitwise-offsm-verified/rocq/OffsmValue.v:808-812`), whereas upstream `same_concr` tests equality and
  `cardinal_zero_or_one` of the `V_Or_Uninitialized` value (`upstream:plugins/eva/src/values/offsm_value.ml:214-215`).
  Each Rocq test has a conjunct that the upstream test lacks; whether the remaining conjuncts agree with
  upstream depends on `vou_eqb`, `vou_singleton` and `vou_cardinal_zero_or_one`, not defined in this stage.
- [C92] Candidate (not recorded): `vou_bw_binop` returns `vou_top` when either operand is uninitialised or
  escaping, `vou_bottom` when either is `VBot`, and an initialised `VTop` when neither is `VBot` and either
  is `VTop`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:826-846`); upstream `lift` applies `V_Or_Uninitialized.map2` of
  the Cvalue operator (`upstream:plugins/eva/src/values/offsm_value.ml:209-212`).
- [C93] `merge_list` and `map2` are not transcribed: `ov_map2` returns `None` when sizes differ and otherwise
  `sweep2_map`, not defined in this stage (`bitwise-offsm-verified/rocq/OffsmValue.v:874-875`), while upstream walks two
  range lists, splits ranges with `Rel.sub_abs`/`Rel.add`, asserts on mismatch and adds the results into `o1`
  (`upstream:plugins/eva/src/values/offsm_value.ml:157-184`).
- [C94] Witness #35 (`bug_offsm_merge_list_negative_rem`): the model is the expression `(e1 - (b1 + 1)) + r2`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2461-2462`), from `Rel.sub_abs e1 (Z.succ b1)` and `Rel.add d r2`
  (`upstream:plugins/eva/src/values/offsm_value.ml:170-171`). Its fix theorem is `Z.mod_pos_bound` for that
  expression (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:31-36`) and mentions no function of the model.
- [C95] Witness #36 (`bug_offsm_read_bit_uninit_to_zero`): upstream `read_bit` drops the flags with `get_v`
  and maps an empty set to `Zero` (`upstream:plugins/eva/src/values/offsm_value.ml:70-80`), as the model does
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2464-2478`); the fixed `ov_read_bit` answers `BitZeroOne` for an
  uninitialised or escaping bit and for `VBot` (`bitwise-offsm-verified/rocq/OffsmValue.v:249-264`).
- [C96] Witness #37 (`bug_offsm_cast_signed_uninit_botvalue`): upstream `sign_bit` uses `get_v` and
  `signed_default` wraps it as initialised (`upstream:plugins/eva/src/values/offsm_value.ml:268-281`), as the model
  does (`bitwise-offsm-verified/rocq/OffsmValue.v:2480-2482`); the fixed `ov_signed_default` builds an
  isotropic `vou_top` when the sign bit is uninitialised, escaping or bottom
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1545-1550`).
- [C97] Witness #38 (`bug_offsm_bnot_float_crash`): upstream `bnot` maps `V.bitwise_signed_not` over every
  range (`upstream:plugins/eva/src/values/offsm_value.ml:322-327`). The model takes a boolean
  `is_float_slice` and returns `None` when it is true (`bitwise-offsm-verified/rocq/OffsmValue.v:2484-2485`), so
  the refutation holds by the definition (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:137-141`); the Rocq
  value type has no float to which `ov_bnot` could be applied ([C3]).
- [C98] Witness #39 (`bug_offsm_merge_list_size_mismatch_crash`): upstream asserts on lists of different
  lengths (`upstream:plugins/eva/src/values/offsm_value.ml:160`). The model calls the fixed `ov_bitwise_*` on
  equal sizes and returns `None` otherwise (`bitwise-offsm-verified/rocq/OffsmValue.v:2487-2495`); on
  well-formed operands, where `ov_explode` keeps the size (`ov_explode_size`,
  `bitwise-offsm-verified/rocq/OffsmValue.v:775-776`), that is what `ov_bitwise_*` already return through
  `ov_map2`; the two differ from the fix only at `ov_forward_binop`,
  which maps `None` to `Top` (`bitwise-offsm-verified/rocq/OffsmValue.v:2044-2046`). The harness checks that both
  return `None` (`bitwise-offsm-verified/diff/diff_probe.ml:900-901`).
- [C99] Witness #40 (`bug_offsm_domain_store_top_size_crash`): upstream `store` reaches `assert false` on a
  `Top` size only for an `O o` value that is not a single interval; a `Top` value or a single interval goes to
  `kill` (`upstream:plugins/eva/src/domains/offsm_domain.ml:108-121`). The model returns `None` for every `STop`
  location whatever the value (`bitwise-offsm-verified/rocq/OffsmDomain.v:3001-3006`), and the harness
  checks `None` for a `Top` value at an `STop` location (`bitwise-offsm-verified/diff/diff_probe.ml:911-912`).
  The model's comment names `Int_Base.project` and `Abstract_interp.Error_Top`
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2998-3000`), whereas the store at this commit has
  `assert false` on that branch (`upstream:plugins/eva/src/domains/offsm_domain.ml:117`). Candidate (not
  recorded): the model returns a crash on more inputs than the upstream code shown.
- [C100] Witness #41 (`bug_offsm_shift_cast_no_strengthen`): upstream sets the shifted offsetmap without calling
  `strengthen_v` (`upstream:plugins/eva/src/values/offsm_value.ml:525-536`) while the bitwise case calls it
  (`upstream:plugins/eva/src/values/offsm_value.ml:520-524`); the model keeps `cv_res`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2497-2513`). The witness is a precision witness for `Shiftlt` of
  `1` by `3` at 32 bits (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:225-247`); no witness covers casts.
- [C101] For `BwShiftlt`, `bw_cexp_reduced_binop_finish` returns `BinopKeepNativeCval` with only the offsetmap
  of `ov_reduced_binop` (`bitwise-offsm-verified/rocq/BitwiseCexp.v:204-212`), so the strengthened cval that
  the #41 fix computes for `Shiftlt` (`bitwise-offsm-verified/rocq/OffsmValue.v:2232-2234`) is not passed on by
  this dispatch; the comment attributes this to the unwrapped `Shiftlt` result of CVal
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:199-203`).
- [C102] Witness #17 (`bug_offsm_domain_store_size0_garbled_dst`): the model returns `BWBottom` for a size
  `SValue sz` with `sz <= 0` on an `ABTop` address and the input state for every other input, including
  positive sizes on `ABTop` (`bitwise-offsm-verified/rocq/OffsmDomain.v:3010-3015`); it is defined from the
  comment at `bitwise-offsm-verified/rocq/OffsmDomain.v:3008-3009`. The model ignores the value, the
  refutation holds for every `v` (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:254-259`) and the harness
  passes a `Top` value (`bitwise-offsm-verified/diff/diff_probe.ml:914-915`). Upstream `store` sends a `Top`
  or single-interval value to `kill`, that is `add_binding` (`upstream:plugins/eva/src/domains/offsm_domain.ml:103-114`),
  and other offsetmaps to Lmap `paste_offsetmap` (`upstream:plugins/eva/src/domains/offsm_domain.ml:119-120`);
  neither Lmap function is read here.
- [C103] Witness 9 (`bug_offsm_bool_cast_truncation`): `bool_cast_trunc_buggy` is `ov_cast le old_w 1 false m`
  (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:283-284`) and `api_ov_bool_cast_fixed` is `ov_cast` too
  (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:90-92`). `refute_buggy_bool_cast_truncation` is stated
  about `cword_cast` and `c99_bool_val`, not about `bool_cast_trunc_buggy`
  (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:289-293`), and `fixed_bool_cast_satisfies_spec` is about
  `c99_bool_val` and `cw_of_Z_endian` only (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:300-309`). The
  harness check for this witness expects `api_ov_bool_cast_fixed` of `2` (32 to 8 bits) to keep bit 1 set,
  that is, a truncation (`bitwise-offsm-verified/diff/diff_probe.ml:917-922`).
- [C104] Candidate (not recorded): with `STInt` source and destination, both branches of
  `bw_cexp_forward_cast` compute `ov_cast le old_sz new_sz signed m`
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:83-85`, `bitwise-offsm-verified/rocq/OffsmValue.v:2050-2054`), and
  for `dst_is_bool` `bw_cexp_reduced_cast_finish` strengthens `cv_res` with the post-cast offsetmap
  `o_res` that the caller passes, through `ov_strengthen_v`
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:266-271`). No statement covers that case, and
  witness 9 shows truncation and the C99 `_Bool` conversion differ on the value 2
  (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:289-298`).
- [C105] Candidate (not recorded): for a shift amount outside `[0, size)` upstream returns the zero (or sign)
  filled offsetmap (`upstream:plugins/eva/src/values/offsm_value.ml:284-290`); `ov_shift` returns an isotropic
  `vou_top` offsetmap and also does so when `om_size m <> size` (`bitwise-offsm-verified/rocq/OffsmValue.v:1553-1554`).
- [C106] Upstream `basic_copy`, `basic_paste` and `basic_add` raise `assert false` on `Bottom`
  (`upstream:plugins/eva/src/values/offsm_value.ml:28-62`); the Rocq versions return `or_bottom`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:106-130`) and `ov_shift`/`ov_cast` turn `Bottom` into a top result
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1568-1574`, `bitwise-offsm-verified/rocq/OffsmValue.v:1584-1596`).
  Upstream `cast` returns an offsetmap (`upstream:plugins/eva/src/values/offsm_value.mli:11-13`); `ov_cast`
  returns `offsm_or_top` with `Top` for non-positive sizes or a size mismatch
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1577-1581`).
- [C107] Candidate (not recorded): `ov_join` and `ov_widen` return `Top` and `ov_narrow` returns `Value (O m1)`
  when the two offsetmap sizes differ (`bitwise-offsm-verified/rocq/OffsmValue.v:1895-1919`); upstream `join`
  and `narrow` call `V_Offsetmap.join` and `narrow_reinterpret` with no size test in this file
  (`upstream:plugins/eva/src/values/offsm_value.ml:379-386`), and module `Offsm` defines no `widen`
  (`upstream:plugins/eva/src/values/offsm_value.ml:358-463`).
- [C108] Candidate (not recorded): upstream `constant` returns `Top` while `store_redundant` is false and
  `extract_expr` of the domain returns `Top` for every expression
  (`upstream:plugins/eva/src/values/offsm_value.ml:406-411`, `upstream:plugins/eva/src/domains/offsm_domain.ml:154-155`);
  `bw_extract_expr` evaluates the expression and injects a constant as an offsetmap
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2641-2651`).
- [C109] Candidate (not recorded): upstream `rewrap_integer` of `Offsm` is the identity
  (`upstream:plugins/eva/src/values/offsm_value.ml:450`) and the reduced-product hook does not redefine it
  (`upstream:plugins/eva/src/values/offsm_value.ml:491-537`); `bw_cexp_rewrap_integer` narrows a cval with the
  offsetmap (`bitwise-offsm-verified/rocq/BitwiseCexp.v:224-232`).
- [C110] Candidate (not recorded): the upstream hook redefines `forward_unop` and `forward_binop` only
  (`upstream:plugins/eva/src/values/offsm_value.ml:510-537`). `ov_reduced_cast` strengthens after a cast
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2241-2245`); `ov_reduced_unop` computes the cval itself with
  `CvalForwardBackward.forward_unop` for `BwBNot` and returns its argument `p` unchanged for `BwNeg` and
  `BwLNot` (`bitwise-offsm-verified/rocq/OffsmValue.v:2191-2199`), where upstream evaluates the operator
  (`upstream:plugins/eva/src/values/offsm_value.ml:516`).
- [C111] Candidate (not recorded): upstream `strengthen_v` returns `Bottom` when the narrowed value is bottom,
  and the hook returns the pair unchanged when the offsetmap is `Top`
  (`upstream:plugins/eva/src/values/offsm_value.ml:477-484`, `upstream:plugins/eva/src/values/offsm_value.ml:503-508`);
  `ov_strengthen_v` has no bottom test and returns the reinterpreted cval on `Top`
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2174-2184`).
- [C112] Candidate (not recorded): for shifts the model's signedness is that of `STInt` and `false` otherwise
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2226`), upstream uses `Bit_utils.is_signed_int_enum_pointer typ`
  (`upstream:plugins/eva/src/values/offsm_value.ml:531`); for casts the model uses `false` for an `STPtr`
  source (`bitwise-offsm-verified/rocq/OffsmValue.v:2053`), upstream `src.i_signed` for `TSInt` and `TSPtr`
  (`upstream:plugins/eva/src/values/offsm_value.ml:455-458`).
- [C113] Candidate (not recorded): upstream domain `narrow` returns its first argument
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:73`); `bw_narrow` narrows each base bound on both sides
  and can return `BWBottom` (`bitwise-offsm-verified/rocq/OffsmDomain.v:1038-1089`). Upstream `widen` passes
  widening hints (`upstream:plugins/eva/src/domains/offsm_domain.ml:69-71`); `bw_widen` uses `om_widen`
  without hints (`bitwise-offsm-verified/rocq/OffsmDomain.v:619-635`).
- [C114] Candidate (not recorded): upstream `enter_scope` returns the state, `finalize_call` returns `post`,
  `start_call` only removes recursion variables and `assume` returns the state
  (`upstream:plugins/eva/src/domains/offsm_domain.ml:99`, `upstream:plugins/eva/src/domains/offsm_domain.ml:141-152`).
  In Rocq `bw_enter_scope` and `bw_finalize_call` remove variables, `bw_start_call` stores each formal's value
  at its location, and `bw_assume` pastes an expected value at a single-offset location
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:2817-2834`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2910-2931`).
- [C115] Candidate (not recorded): upstream `store` pastes with `~exact:true` and turns a single-interval value
  into a `kill` (`upstream:plugins/eva/src/domains/offsm_domain.ml:108-121`). `bw_store` takes `exact` as an
  argument, uses `exact && single_key` for the paste, and kills when the value size differs from the location
  size (`bitwise-offsm-verified/rocq/OffsmDomain.v:2015-2030`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2378-2393`);
  the single-interval test is in `bw_cexp_norm_val`, outside `bw_store`
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:33-39`).
- [C116] Candidate (not recorded): upstream `find_loc` returns `Top` for an all-top or single-interval result
  and propagates `Bottom` from `copy_offsetmap` (`upstream:plugins/eva/src/domains/offsm_domain.ml:158-165`);
  `bw_find_loc` returns `Top` on `Bottom`, on `BWBottom`, on `STop` and on a non-positive size, and otherwise
  the copied offsetmap without either test (`bitwise-offsm-verified/rocq/OffsmDomain.v:2536-2551`).
- [C117] `bw_cmp_offsm` is a lexicographic order on slice lists and `bw_hash_offsm` a fold over slices
  (`bitwise-offsm-verified/rocq/BitwiseCexp.v:430-491`); upstream uses `V_Offsetmap.compare` and
  `V_Offsetmap.hash` (`upstream:plugins/eva/src/values/offsm_value.ml:341-349`). Only the hash of `Top`,
  `7895`, is the same constant (`bitwise-offsm-verified/rocq/BitwiseCexp.v:489`).

## 6. Limits of what is proved

- [C118] A caller must supply well-formed inputs: the extracted functions do not test `wf_offsetmap`,
  `wf_bw_state` or the width premises; for example `ov_bnot` is `om_map_on_values` with no guard
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1447-1448`), and every soundness theorem of Section 4 assumes these
  predicates (for example `bitwise-offsm-verified/rocq/OffsmDomain.v:2484-2489`).
- [C119] A caller must establish the model-environment premises `wf_env`, `wf_loc`, `gamma_loc`, liveness,
  `valid_access` and `cs_static_live` for the domain theorems (`bitwise-offsm-verified/rocq/OffsmDomain.v:2579-2585`),
  and for the `_hc` functions that the callbacks it passes satisfy the three premises of [C72]
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:637-642`).
- [C120] Candidate (restrictive premise to check): `bw_leave_scope_sound` and `bw_finalize_call_sound` require
  `cs_static_live env cs'` (`bitwise-offsm-verified/rocq/OffsmDomain.v:2880-2895`), that is, every base `b >= 0`
  whose validity is not `VInvalid` and whose kind is not `BKAllocated` is live in the post state
  (`bitwise-offsm-verified/rocq/OffsmDomain.v:80-82`); a post state in which a variable that left scope is no
  longer live is covered only if that variable's validity or kind is one of the two excluded ones.
- [C121] The operations that place bits take the endianness `le` as an argument (for example `ov_shift`
  and `bw_store`, `bitwise-offsm-verified/rocq/OffsmValue.v:1552`, `bitwise-offsm-verified/rocq/OffsmDomain.v:2395`),
  while others such as `ov_bnot`, `ov_join` and `bw_join` take none
  (`bitwise-offsm-verified/rocq/OffsmValue.v:1447`, `bitwise-offsm-verified/rocq/OffsmValue.v:1895`,
  `bitwise-offsm-verified/rocq/OffsmDomain.v:631`). No statement ties `le` to a machine or requires that the
  operations applied to one state use the same `le`. The CompCert bridge uses `cc_le`, not defined in this
  stage (`bitwise-offsm-verified/rocq/BitwiseCompCertBridge.v:367-383`).
- [C122] `Extract.v` maps `positive`, `Z` and `N` to `Zarith_shim.z`, `nat` to OCaml `int` and `comparison` to
  `int` with `Eq = 0`, `Lt = -1`, `Gt = 1` (`bitwise-offsm-verified/rocq/Extract.v:227-247`), and loads
  `ExtrOcamlBasic` and `ExtrOcamlString` (`bitwise-offsm-verified/rocq/Extract.v:11`); `ExtractDiff.v`
  repeats the same imports and inductive directives (`bitwise-offsm-verified/rocq/ExtractDiff.v:13`,
  `bitwise-offsm-verified/rocq/ExtractDiff.v:41-61`).
- [C123] `Extract.v` realises Z, Pos, N and Nat operations by 86 inlined shim calls or OCaml expressions, for
  example `Z.pow` by `Zarith_shim.z_pow`, `Z.shiftl` by `Zarith_shim.z_shiftl` and `Z.testbit` by an expression
  that returns `false` for a negative index (`bitwise-offsm-verified/rocq/Extract.v:249-339`), repeated
  verbatim in `ExtractDiff.v` (`bitwise-offsm-verified/rocq/ExtractDiff.v:63-153`); no `Extract Constant`
  names a definition of this stage, and neither file states a proof that the shim functions compute the Rocq
  definitions they replace.
- [C124] `Print Assumptions` is run on all 170 Theorems of the seven modules and on no Lemma
  (`bitwise-offsm-verified/rocq/Extract.v:37-218`); `ExtractDiff.v` states no theorem and audits no
  assumption (`bitwise-offsm-verified/rocq/ExtractDiff.v:10-11`), and the stage contains no `Axiom`,
  `Parameter`, `Section` hypothesis or `Admitted`. The comment still says "all 6 Rocq modules"
  (`bitwise-offsm-verified/rocq/Extract.v:33`) and the API file announces 34 value operations
  (`bitwise-offsm-verified/rocq/BitwiseOffsmApi.v:17`) where 33 are defined.
- [C125] Absent statements a reader would expect: soundness of `bw_extract_expr`, of `ov_reduced_*`, of
  `bw_start_call`, of `bw_cexp_extract_lval_fold` and `bw_cexp_overwrite_hc`; concrete semantics and
  statements for `BwNeg`, `BwLNot`, shifts inside `ov_forward_binop`, `BwPlusA`, `BwMinusA` and the comparisons
  (`bitwise-offsm-verified/rocq/OffsmValue.v:2036-2048`); termination of `ov_widen` and `bw_widen`; any
  precision statement beyond the single-input witnesses (`bitwise-offsm-verified/rocq/NegativeWitnesses.v:235-247`).
