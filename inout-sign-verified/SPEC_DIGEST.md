# Specification digest: `inout-sign-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/inout-sign-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `inout-sign-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage models five upstream files, each named in the header of the Rocq file that models it:
  `Sign_val` and `Sign_value` in SignValue.v, `Simple_memory` and the `Simpler_domains` contract in
  SimpleMemory.v, `Inout_domain` in InoutDomain.v, `Hcexprs` in HcexprsSpec.v
  (`inout-sign-verified/rocq/SignValue.v:1-3`, `inout-sign-verified/rocq/SimpleMemory.v:1-3`,
  `inout-sign-verified/rocq/InoutDomain.v:1-2`, `inout-sign-verified/rocq/HcexprsSpec.v:1-2`). At the
  upstream commit the sign domain is `Simple_memory.Make_Domain` applied to `Sign_value` extended with
  `track_variable`, a join-based `widen` and no builtins (`upstream:plugins/eva/src/domains/sign_domain.ml:11-24`).
- [C2] The Rocq headers and the witness catalogue name Frama-C 34.0~beta
  (`inout-sign-verified/rocq/SignValue.v:1`, `inout-sign-verified/rocq/NegativeWitnesses.v:4-5`); the
  differential report records a run against `35.0~~dev (Bromine)` (`inout-sign-verified/diff/diff_report.json:4`).
  The catalogue's upstream line ranges point at the same functions at this commit, for example
  start_call/finalize_call (`upstream:plugins/eva/src/domains/inout_domain.ml:232-236`),
  finalize_recursive_call (`upstream:plugins/eva/src/domains/simple_memory.ml:271-276`) and logical_or
  (`upstream:src/kernel/services/abstract_interp/sign_val.ml:137-141`), though the catalogue gives the
  sign_val directory as `kernel_base/services/abstract_interp/` (`inout-sign-verified/rocq/NegativeWitnesses.v:13`).
- [C3] The sign value is `Record sign {s_pos; s_zero; s_neg}` of three booleans
  (`inout-sign-verified/rocq/SignValue.v:22-26`), field for field the OCaml record `signs = {pos; zero; neg}`
  (`upstream:src/kernel/services/abstract_interp/sign_val.ml:9-13`). The named constants s_top to
  s_non_zero (`inout-sign-verified/rocq/SignValue.v:28-34`) match top to non_zero
  (`upstream:src/kernel/services/abstract_interp/sign_val.ml:15-21`) and s_empty
  (`inout-sign-verified/rocq/SignValue.v:35`) matches `Sign_value.empty` (`upstream:plugins/eva/src/values/sign_value.ml:17`).
- [C4] The memory state is `state V := ptree V`, an HptmapVerified Patricia tree keyed by integers
  (`inout-sign-verified/rocq/SimpleMemory.v:191`), standing for `Hptmap.Make (Base.Base) (Value)`
  (`upstream:plugins/eva/src/domains/simple_memory.ml:38`); bases are integers. Top is the empty tree in both
  (`inout-sign-verified/rocq/SimpleMemory.v:206`, `upstream:plugins/eva/src/domains/simple_memory.ml:91`). The
  sign instance uses `sign_vops := mk_vops s_top s_join s_narrow s_is_included sign_eqb`
  (`inout-sign-verified/rocq/SimpleMemory.v:1333`).
- [C5] A location is `sloc {sl_addr; sl_size}` with `sl_addr` one of `ATopAll`, `ATopBases bs` or
  `AMap (list (Z * option (list Z)))`, where `None` offsets mean unknown offsets
  (`inout-sign-verified/rocq/SimpleMemory.v:113-123`). It stands for the imprecise location (address and
  size) that upstream folds over, `ATopAll` being the case where the fold raises `Abstract_interp.Error_Top`
  (`upstream:plugins/eva/src/domains/simple_memory.ml:118-138`, `upstream:plugins/eva/src/domains/simple_memory.ml:157-161`).
- [C6] Variables are `var_info {vi_size; vi_typ; vi_tracked; vi_volatile}` in an association list `env`,
  with C types reduced to integer identifiers (`inout-sign-verified/rocq/SimpleMemory.v:105-112`).
  `covers_base` (`inout-sign-verified/rocq/SimpleMemory.v:148-154`) follows upstream `covers_base`
  (`upstream:plugins/eva/src/domains/simple_memory.ml:102-114`) with `Typ.equal` replaced by equality of the
  integer identifiers, `Ival.is_zero o` by offsets equal to `Some [0]`
  (`inout-sign-verified/rocq/SimpleMemory.v:142-143`), `Z.equal size (Z.succ max)` by `size_eqb size (vi_size vi)`
  (`inout-sign-verified/rocq/SimpleMemory.v:145-146`), and `Value.track_variable` by the caller-supplied flag
  `vi_tracked` (the sign domain tracks integral variables, `upstream:plugins/eva/src/domains/sign_domain.ml:15`).
- [C7] The inout state is `Record inout` of four zones (`inout-sign-verified/rocq/InoutDomain.v:62-67`),
  field for field the OCaml record (`upstream:plugins/eva/src/domains/inout_domain.ml:10-21`). The zones are
  `ModelVerified.MemoryZone` zones imported from another stage (`inout-sign-verified/rocq/InoutDomain.v:19`);
  this stage proves nothing about their own operations.
- [C8] Expressions are the mutually inductive `exp` (7 constructors) and `lval` (`LVar`, `LMem`, `LIndex`)
  with constants `CInt n ik`, `CReal bits fk repr`, `COther tag` and binary operators `BPlus`, `BMinus`,
  `BMult`, `BOtherOp tag` (`inout-sign-verified/rocq/HcexprsSpec.v:27-46`). Against `Eva_ast_types`
  (`upstream:plugins/eva/src/ast/eva_ast_types.ml:43-79`) the model has no `typ` argument on `UnOp`/`BinOp`,
  no `SizeOfArray`, no `Field` offset, no source-text option on integer constants, and no constructor of its
  own for `CTopInt`, `CChr`, `CEnum`, only `COther tag`; cast types are integer tags.
- [C9] The sign transfer functions use their own operator types: `unop` (`UNeg`, `UBNot`, `ULNot`) and a
  `binop` with 18 named operators and `BOther` (`inout-sign-verified/rocq/SignValue.v:143-148`); the API maps
  integer codes 0 to 17 onto them and every other code onto `BOther`
  (`inout-sign-verified/rocq/InoutSignApi.v:44-53`).
- [C10] Left out of the sign model: the `Cell` memory model that `-eva-sign-memory-model` selects
  (`upstream:plugins/eva/src/domains/sign_domain.ml:25-30`; the default is `Simple`,
  `upstream:plugins/eva/src/parameters.ml:233-242`); no Rocq file of the stage names it
  (`inout-sign-verified/rocq/SimpleMemory.v:1-10`). Also left out: `Sign_val.bitwise_lsl`/`bitwise_lsr`
  (`upstream:src/kernel/services/abstract_interp/sign_val.ml:125-129`), the alarm functions other than
  `assume_non_zero` and `backward_unop`/`backward_cast` (`upstream:plugins/eva/src/values/sign_value.ml:71-76`,
  `upstream:plugins/eva/src/values/sign_value.ml:210-216`).
- [C11] Left out of the memory model: the persistent caches and widening hints of `Make_Memory`
  (`upstream:plugins/eva/src/domains/simple_memory.ml:42-43`, `upstream:plugins/eva/src/domains/simple_memory.ml:70-80`),
  the builtin table (`upstream:plugins/eva/src/domains/simple_memory.ml:167-173`), `show_expr` and printers.
  Hash-consing of tree nodes is replaced by `intern` callbacks and physical-equality shortcuts by
  `fast_eq`/`val_fast_eq` callbacks (`inout-sign-verified/rocq/SimpleMemory.v:5-10`).
- [C12] Left out of the inout model: computing zones from expressions and locations. `effects_assign` and
  `effects_assume` take their zones and the exactness flag as arguments
  (`inout-sign-verified/rocq/InoutDomain.v:110-118`), where upstream computes them with
  `PreciseDepsOf.zone_of_exp`, `indirect_zone_of_lval`, `enumerate_valid_bits` and `cardinal_zero_or_one`
  (`upstream:plugins/eva/src/domains/inout_domain.ml:152-178`) through `to_z`
  (`upstream:plugins/eva/src/domains/inout_domain.ml:217-220`).
- [C13] Left out of the Hcexprs model: the `HCEToZone` and `BaseToHCESet` maps
  (`upstream:plugins/eva/src/domains/hcexprs.ml:145-216`). The `State_builder.Hashcons` table
  (`upstream:plugins/eva/src/domains/hcexprs.ml:74-83`) is modelled by an explicit list that returns the first
  registered equal expression (`inout-sign-verified/rocq/HcexprsSpec.v:192-197`).

## 2. Concretisation

- [C14] `gamma s z` holds of a mathematical integer `z` when `0 < z` and `s_pos`, or `z = 0` and `s_zero`, or
  `z < 0` and `s_neg` (`inout-sign-verified/rocq/SignValue.v:37-38`); wrapping is not part of it
  (`inout-sign-verified/rocq/SignValue.v:5-9`). Each flag thus stands for one of three sign classes;
  `s_top` holds of every integer (`gamma_top`, `inout-sign-verified/rocq/SignValue.v:309`) and `s_empty` of none
  (`gamma_empty`, `inout-sign-verified/rocq/SignValue.v:312`).
- [C15] Sign bottom is outside the record, as upstream (`upstream:plugins/eva/src/values/sign_value.ml:14-17`):
  `s_narrow` returns `None` when the pointwise conjunction is `s_empty`
  (`inout-sign-verified/rocq/SignValue.v:53-56`), `forward_binop` returns `None` for a division by `s_zerov`
  (`inout-sign-verified/rocq/SignValue.v:170`), and `backward_comp_right` uses `None` for bottom
  (`inout-sign-verified/rocq/SignValue.v:221-224`).
- [C16] `api_sign_mem s z` is the boolean test of `gamma` (`inout-sign-verified/rocq/InoutSignApi.v:86-88`); its
  equivalence with `gamma` is the `Lemma api_sign_mem_iff` (`inout-sign-verified/rocq/InoutSignApi.v:248`), which
  the `Print Assumptions` list does not name (`inout-sign-verified/rocq/Extract.v:195-203`).
- [C17] The concrete memory is `cmem := Z -> option Z`, at most one integer per base
  (`inout-sign-verified/rocq/SimpleMemory.v:176`). `gamma_sm g st cm` requires `g v x` for every binding
  `b -> v` of `st` and every `cm b = Some x` (`inout-sign-verified/rocq/SimpleMemory.v:203-204`): an unbound base
  (top) and a base with `cm b = None` impose nothing.
- [C18] By that definition the memory that maps every base to `None` satisfies `gamma_sm` of every state
  (`inout-sign-verified/rocq/SimpleMemory.v:203-204`): no memory state has an empty concretisation, and the model
  has no bottom state; `sm_top` holds of every memory (`gamma_sm_top`,
  `inout-sign-verified/rocq/SimpleMemory.v:434`).
- [C19] A concrete write `write_rel e b o size typ x cm cm'` leaves every other base unchanged and, only when the
  access is precise, sets `cm' b = Some x`; a read `read_rel` requires `cm b = Some x` only when the access is
  precise (`inout-sign-verified/rocq/SimpleMemory.v:181-185`). Precise means a tracked, non-volatile variable of
  the same type identifier, offset 0 and size `Some vi_size` (`inout-sign-verified/rocq/SimpleMemory.v:156-158`).
  `loc_contains` is true of every pair for `ATopAll`, of every offset of the listed bases for `ATopBases`, and
  of the listed pairs (any offset when `None`) for `AMap` (`inout-sign-verified/rocq/SimpleMemory.v:125-133`).
- [C20] The inout concrete semantics is a trace of bit-level `Read b p` / `Write b p` events
  (`inout-sign-verified/rocq/InoutDomain.v:28-32`). `gamma_io c t` has four clauses: every write is in
  `over_outputs`, every read in `over_inputs`, every bit of `under_outputs` is written in `t`, and every bit read
  before any write to it (`op_in`) is in `operational_inputs` (`inout-sign-verified/rocq/InoutDomain.v:39-41`,
  `inout-sign-verified/rocq/InoutDomain.v:73-77`).
- [C21] `io_empty` (four bottom zones) is shown to describe the empty trace (`io_empty_sound`,
  `inout-sign-verified/rocq/InoutDomain.v:207`). `io_top` (top over-approximations and operational inputs, bottom
  sure outputs, as upstream) describes every trace whose bases are non-negative
  (`io_top_sound` with `trace_wf`, `inout-sign-verified/rocq/InoutDomain.v:36`,
  `inout-sign-verified/rocq/InoutDomain.v:216`, `upstream:plugins/eva/src/domains/inout_domain.ml:96-101`). There is
  no bottom inout value: upstream `narrow` always returns a value (`upstream:plugins/eva/src/domains/inout_domain.ml:115-121`).
- [C22] Expressions are given a concrete value `eval m e` over a memory `Z -> Z -> value`, with `VUndef` for
  every case the model does not define; integer operations are unbounded, a cast evaluates to its operand, and
  float multiplication and negation use CompCert `Float.mul` and `Float.neg` on binary64 bit patterns
  (`inout-sign-verified/rocq/HcexprsSpec.v:217-274`). Hash-consing is
  specified by `hashcons_spec`: the representative evaluates as the query in every memory
  (`inout-sign-verified/rocq/HcexprsSpec.v:278-279`).
- [C23] `deps m e` lists the cells read by evaluating `e` and `agree` compares two memories on cells
  (`inout-sign-verified/rocq/HcexprsSpec.v:290-306`); `hcexprs_deps_frame` states that memories agreeing on
  `deps m1 e` give `e` the same value (`inout-sign-verified/rocq/HcexprsSpec.v:343`). No theorem relates `deps` to
  the zones the inout model takes as arguments (`inout-sign-verified/rocq/InoutDomain.v:110-118`).

## 3. Well-formedness

- [C24] Sign values carry no invariant: every record of three booleans is a value
  (`inout-sign-verified/rocq/SignValue.v:22-26`). Integer ranges have `wf_irange r := 1 <= ir_bits r`
  (`inout-sign-verified/rocq/SignValue.v:131`), a premise of the wrap, rewrap and cast statements.
- [C25] The memory invariant is `wf_state st := wf_ptree st`, defined in HptmapVerified
  (`inout-sign-verified/rocq/SimpleMemory.v:192`). The callback conditions are `intern_ok` (intern is the
  identity), `feq_ok` (fast_eq true implies equal lookups), `vfeq_ok` (val_fast_eq true implies equality) and
  `veqb_ok` (v_eqb decides equality) (`inout-sign-verified/rocq/SimpleMemory.v:194-201`); shapes need `wf_pset`
  and substitutions `wf_subst`: no duplicate origins, no duplicate copies, origins disjoint from copies
  (`inout-sign-verified/rocq/SimpleMemory.v:1005-1007`).
- [C26] Audited theorems that memory operations preserve `wf_state`: `sm_top_wf`, `sm_of_list_hc_wf`,
  `sm_add_hc_wf`, `sm_remove_loc_fixed_hc_wf`, `sm_remove_variables_hc_wf`, `sm_join_hc_wf`, `sm_widen_hc_wf`,
  `sm_narrow_hc_wf`, `sm_start_recursive_call_hc_wf`, `sm_filter_shape_hc_wf`,
  `sm_finalize_recursive_call_shape_hc_wf`, `sm_overwrite_shape_hc_wf`, `sm_reuse_shape_hc_wf`
  (`inout-sign-verified/rocq/Extract.v:67-112`). All but `sm_top_wf` take `intern_ok`; the join, widen and
  narrow ones also take `feq_ok`, `vfeq_ok` and `veqb_ok` (`inout-sign-verified/rocq/SimpleMemory.v:705-707`,
  `inout-sign-verified/rocq/SimpleMemory.v:867-869`).
- [C27] `sm_add`, `sm_remove_loc_fixed` and `sm_remove_variables` are their `_hc` versions applied to the identity
  (`inout-sign-verified/rocq/SimpleMemory.v:253-254`, `inout-sign-verified/rocq/SimpleMemory.v:290-296`), so the
  `_hc` wf theorems cover them with the `Lemma intern_ok_id` (`inout-sign-verified/rocq/SimpleMemory.v:382`).
  `sm_join` and `sm_narrow` are separate definitions (`inout-sign-verified/rocq/SimpleMemory.v:315-320`,
  `inout-sign-verified/rocq/SimpleMemory.v:357-362`) and no theorem states that their result is `wf_state`, while
  their soundness theorems take `wf_state` of both inputs (`inout-sign-verified/rocq/SimpleMemory.v:775-789`,
  `inout-sign-verified/rocq/SimpleMemory.v:902-905`).
- [C28] The inout invariant `wf_io` is `wf_zone` of the four zones (`inout-sign-verified/rocq/InoutDomain.v:69-71`).
  Audited: `io_empty_wf`, `io_top_wf`, `effects_assign_wf`, `effects_assume_wf`, `io_remove_variables_wf`,
  `io_rename_wf` (`inout-sign-verified/rocq/Extract.v:149-172`). `io_join_wf`, `io_narrow_wf` and `catenate_wf` are
  proved as `Lemma`s not named in the `Print Assumptions` list (`inout-sign-verified/rocq/InoutDomain.v:178-195`);
  `io_assign`, `io_assume` and `io_finalize_call_fixed` have no wf statement of their own.
- [C29] The SignCexp orchestration functions have wf statements only: `sc_bind_loc_hc_wf`,
  `sc_bind_entries_hc_wf`, `sc_assign_hc_wf`, `sc_start_call_hc_wf` (premises `intern_ok`, `wf_state st`) and
  `sc_finalize_call_hc_wf` (premises `intern_ok`, `wf_state post`, nothing on `pre`)
  (`inout-sign-verified/rocq/SignCexp.v:141-143`, `inout-sign-verified/rocq/SignCexp.v:188-190`,
  `inout-sign-verified/rocq/SignCexp.v:204-206`, `inout-sign-verified/rocq/SignCexp.v:231-233`,
  `inout-sign-verified/rocq/SignCexp.v:261-264`).
- [C30] The memory soundness statements take `wf_state` of their inputs as a premise, except the read statements
  `sm_find_loc_sound`, `sign_find_sound` and `sc_find_hc_sound`, which do not
  (`inout-sign-verified/rocq/SimpleMemory.v:609-611`, `inout-sign-verified/rocq/SimpleMemory.v:1360-1362`,
  `inout-sign-verified/rocq/SignCexp.v:111-115`).

## 4. Top-level statements

- [C31] `api_sign` and `api_sign_flags` (constructor and projection of the record,
  `inout-sign-verified/rocq/InoutSignApi.v:22-23`): no statement; the harness uses them as conversions
  (`inout-sign-verified/diff/diff_probe.ml:58-59`).
- [C32] `api_sign_top` (`inout-sign-verified/rocq/InoutSignApi.v:24`): `gamma_top`, every integer is in `s_top`
  (`inout-sign-verified/rocq/SignValue.v:309`); exact.
- [C33] `api_sign_join` (`inout-sign-verified/rocq/InoutSignApi.v:25`): `s_join_sound_l` and `s_join_sound_r`,
  over-approximation of either argument (`inout-sign-verified/rocq/SignValue.v:315-319`); also `s_join_upper` and
  `s_join_comm` (`inout-sign-verified/rocq/SignValue.v:349-354`). No premise.
- [C34] `api_sign_narrow` (`inout-sign-verified/rocq/InoutSignApi.v:26`): `s_narrow_sound`, an integer in both
  arguments yields `Some r` containing it, so `None` only for disjoint arguments
  (`inout-sign-verified/rocq/SignValue.v:330-331`), and `s_narrow_reduce`, every integer of the result is in both
  (`inout-sign-verified/rocq/SignValue.v:338-339`); together an exact meet on concretisations.
- [C35] `api_sign_is_included` (`inout-sign-verified/rocq/InoutSignApi.v:27`): `s_is_included_sound`, true implies
  inclusion of concretisations (`inout-sign-verified/rocq/SignValue.v:321-322`), and `s_is_included_refl`
  (`inout-sign-verified/rocq/SignValue.v:346`); no statement for a false answer.
- [C36] `api_sign_eqb` (`inout-sign-verified/rocq/InoutSignApi.v:28`): no audited statement. Its specification is the
  `Lemma sign_eqb_eq` (`inout-sign-verified/rocq/SignValue.v:302`) and the `Lemma sign_eqb_iff`
  (`inout-sign-verified/rocq/SimpleMemory.v:1335`), neither named by `Print Assumptions`
  (`inout-sign-verified/rocq/Extract.v:18-64`).
- [C37] `api_inject_int` (`inout-sign-verified/rocq/InoutSignApi.v:29`): `inject_int_sound`, `i` is in
  `inject_int i`, and `inject_int_exact`, every integer of the result has the sign of `i`
  (`inout-sign-verified/rocq/SignValue.v:356-364`); exact.
- [C38] `api_neg_unop` (`inout-sign-verified/rocq/InoutSignApi.v:30`): `neg_unop_sound`, over-approximation of `- x`
  (`inout-sign-verified/rocq/SignValue.v:381`). No premise.
- [C39] `api_bitwise_not` (arguments `signed bits v`) is `bitwise_not (Some (mk_irange bits signed)) v`
  (`inout-sign-verified/rocq/InoutSignApi.v:31-32`). Signed: `forward_unop_sound_bnot_signed` (and
  `bitwise_not_signed_sound`) over-approximate `Z.lnot x` (`inout-sign-verified/rocq/SignValue.v:384`,
  `inout-sign-verified/rocq/SignValue.v:785-786`). Unsigned: `bitwise_not_unsigned_sound` over-approximates
  `ir_max r - x` under `wf_irange r` and `0 <= x <= ir_max r` (`inout-sign-verified/rocq/SignValue.v:388-390`).
- [C40] `api_logical_not` (`inout-sign-verified/rocq/InoutSignApi.v:33`): `logical_not_sound`, over-approximation of
  `1` if `x = 0` else `0` (`inout-sign-verified/rocq/SignValue.v:400-401`).
- [C41] `api_plus` (`inout-sign-verified/rocq/InoutSignApi.v:34`): `plus_sound` over-approximates `x + y`
  (`inout-sign-verified/rocq/SignValue.v:404`); `minus_sound` covers `plus v1 (neg_unop v2)` for `x - y`
  (`inout-sign-verified/rocq/SignValue.v:407-408`), the form `forward_binop` uses for subtraction
  (`inout-sign-verified/rocq/SignValue.v:168`).
- [C42] `api_mul` (`inout-sign-verified/rocq/InoutSignApi.v:35`): `mul_sound` over-approximates `x * y`
  (`inout-sign-verified/rocq/SignValue.v:420`). No premise.
- [C43] `api_cdiv` (`inout-sign-verified/rocq/InoutSignApi.v:36`): `cdiv_sound` over-approximates `Z.quot x y`
  (truncating division) under the premise `y <> 0` (`inout-sign-verified/rocq/SignValue.v:444-445`).
- [C44] `api_cmod` (`inout-sign-verified/rocq/InoutSignApi.v:37`): `cmod_sound` over-approximates `Z.rem x y` under
  `y <> 0` (`inout-sign-verified/rocq/SignValue.v:461-462`). `forward_binop` sends `BMod` to `s_top`
  (`inout-sign-verified/rocq/SignValue.v:165-177`), as upstream (`upstream:plugins/eva/src/values/sign_value.ml:110`),
  so `cmod` is reached only through `api_cmod`.
- [C45] `api_bitwise_and`, `api_bitwise_or`, `api_bitwise_xor` (`inout-sign-verified/rocq/InoutSignApi.v:38-40`):
  `bitwise_and_sound`, `bitwise_or_sound`, `bitwise_xor_sound` over-approximate `Z.land`, `Z.lor`, `Z.lxor` of
  mathematical integers, with no premise (`inout-sign-verified/rocq/SignValue.v:475-501`).
- [C46] `api_logical_and` (`inout-sign-verified/rocq/InoutSignApi.v:41`): `logical_and_sound`
  (`inout-sign-verified/rocq/SignValue.v:504-505`), over-approximation of the C value of `x && y`.
- [C47] `api_logical_or` (`inout-sign-verified/rocq/InoutSignApi.v:42`): `logical_or_sound`
  (`inout-sign-verified/rocq/SignValue.v:511-512`), over-approximation; `logical_or_zero_imprecise` records that
  the result keeps `zero` when the left operand may be zero (`inout-sign-verified/rocq/SignValue.v:518-521`).
- [C48] `api_forward_binop` (`inout-sign-verified/rocq/InoutSignApi.v:55`): `api_forward_binop_sound`, if `x`, `y`
  are in `a`, `b` and `api_math_binop code x y = Some z` then the result is `Some r` with `z` in `r`
  (`inout-sign-verified/rocq/InoutSignApi.v:255-257`); over-approximation. For codes mapped to `BOther`
  `math_binop` is `None` (`inout-sign-verified/rocq/SignValue.v:751`) and the statement says nothing;
  `forward_div_by_zero_bottom` states the `None` for a divisor `s_zerov` (`inout-sign-verified/rocq/SignValue.v:774`).
- [C49] `api_math_binop` (`inout-sign-verified/rocq/InoutSignApi.v:58`) is the reference semantics of the
  statement above, with no statement of its own: unbounded integers, `None` for division and remainder by zero,
  `Z.shiftl`/`Z.shiftr` for shifts, comparisons through `cmp_value` (`inout-sign-verified/rocq/SignValue.v:731-752`).
- [C50] `api_rewrap_integer` (`inout-sign-verified/rocq/InoutSignApi.v:60-61`): `api_rewrap_integer_sound`, premise
  `1 <= bits`, the result contains `api_wrap bits signed z` for every `z` of `v`
  (`inout-sign-verified/rocq/InoutSignApi.v:264-265`); over-approximation.
- [C51] `api_wrap` (`inout-sign-verified/rocq/InoutSignApi.v:62`): `wrap_range`, under `wf_irange` the result lies in
  `[ir_min, ir_max]` (`inout-sign-verified/rocq/SignValue.v:575`); `signed_repr_wrap` equates `wrap r32 z` with
  CompCert `Int.signed (Int.repr z)` (`inout-sign-verified/rocq/InoutSignCompCertBridge.v:53`). `wrap_in_range`
  (identity inside the range) is a `Lemma` (`inout-sign-verified/rocq/SignValue.v:558`).
- [C52] `api_forward_cast` (`inout-sign-verified/rocq/InoutSignApi.v:63-64`): `forward_cast_sound`, premises
  `wf_irange` of both ranges and `ir_min rs <= z <= ir_max rs`, the result contains `wrap rd z`
  (`inout-sign-verified/rocq/SignValue.v:587-589`). The API always builds `TSInt`, so
  `forward_cast_other_sound` (`inout-sign-verified/rocq/SignValue.v:604-605`) does not apply to it.
- [C53] `api_assume_non_zero` (`inout-sign-verified/rocq/InoutSignApi.v:66-72`): no statement on the wrapper, which
  encodes the three outcomes as codes 0, 1, 2. `assume_non_zero_sound` (a non-zero `z` of `v` excludes `STFalse`
  and stays in the `STUnknown` value) and `assume_non_zero_false_complete` (`STFalse` implies every `z` of `v` is
  0) are stated on the underlying function (`inout-sign-verified/rocq/SignValue.v:610-629`).
- [C54] `api_backward_comp_right` (`inout-sign-verified/rocq/InoutSignApi.v:77-78`): `backward_comp_right_sound`, when
  `x op y` holds the result is not bottom and a reduction keeps `y` (`inout-sign-verified/rocq/SignValue.v:633-642`);
  over-approximation. Codes 0 to 4 are `<`, `>`, `<=`, `>=`, `==`, every other code is `!=`
  (`inout-sign-verified/rocq/InoutSignApi.v:74-75`).
- [C55] `api_backward_binop` (`inout-sign-verified/rocq/InoutSignApi.v:79-80`): `backward_binop_sound`, premises
  `binop_rel op = Some r` and `cmp_value r x y` in `result`, the reductions keep `x` and `y`
  (`inout-sign-verified/rocq/SignValue.v:689-692`); `backward_binop_other`, non-comparison operators give
  `Some (None, None)` (`inout-sign-verified/rocq/SignValue.v:721-722`).
- [C56] `api_cmp_value` (`inout-sign-verified/rocq/InoutSignApi.v:81`): no audited statement; `cmp_value_iff` and
  `cmp_value_01` are `Lemma`s (`inout-sign-verified/rocq/SignValue.v:667-682`).
- [C57] `api_sign_of_ints` (`inout-sign-verified/rocq/InoutSignApi.v:83`) is `set_sign`: no statement names it;
  `sign_of_ival_sound` covers it through the `ISet` branch of `sign_of_ival`, relative to `gamma_ival_int`, which
  SignValue.v does not define and takes from its one imported sibling module, `CvalueVerified.CvalTypes`
  (`inout-sign-verified/rocq/SignValue.v:13`, `inout-sign-verified/rocq/SignValue.v:807-818`).
- [C58] `api_reduce_with_ints` (arguments `l s`) is `s_narrow s (set_sign l)` (`inout-sign-verified/rocq/InoutSignApi.v:84`): no
  statement on the wrapper; `reduce_product_sound`, `reduce_product_bottom` and `reduce_product_refines` state it
  for `reduce_product cv s = s_narrow s (sign_of_ival cv)`, which coincides for `cv = ISet l`
  (`inout-sign-verified/rocq/SignValue.v:847-866`).
- [C59] `api_sign_mem` (`inout-sign-verified/rocq/InoutSignApi.v:87-88`): no audited statement (see C16); it appears
  inside `api_forward_binop_sound` and `api_rewrap_integer_sound` (`inout-sign-verified/rocq/InoutSignApi.v:255-265`).
- [C60] Constructors with no statement: `api_var_info`, `api_loc_map`, `api_loc_garbled`, `api_loc_top`
  (`inout-sign-verified/rocq/InoutSignApi.v:94-98`), `api_ps_empty`, `api_ps_add` (HptmapVerified sets,
  `inout-sign-verified/rocq/InoutSignApi.v:101-102`) and `api_sm_bindings`, the bindings in key order
  (`inout-sign-verified/rocq/InoutSignApi.v:111-113`).
- [C61] `api_sm_binding` is `pt_find` (`inout-sign-verified/rocq/InoutSignApi.v:110`): `sm_find_sound` restates
  `gamma_sm` for one binding (`inout-sign-verified/rocq/SimpleMemory.v:437-438`).
- [C62] `api_sm_top` (`inout-sign-verified/rocq/InoutSignApi.v:100`): `sm_top_wf` and `gamma_sm_top`, every memory
  (`inout-sign-verified/rocq/SimpleMemory.v:368`, `inout-sign-verified/rocq/SimpleMemory.v:434`); exact.
- [C63] `api_sm_add` (`inout-sign-verified/rocq/InoutSignApi.v:103-104`): `api_sm_add_sound`, premises `wf_state st`,
  `gamma_sm st cm`, `loc_contains l b0 o0`, `gamma v x` and `write_rel e b0 o0 (sl_size l) typ x cm cm'`, the
  result holds of `cm'` (`inout-sign-verified/rocq/InoutSignApi.v:278-282`); over-approximation of one concrete
  write. `sign_add_exact`: a covered `AMap [(b, Some [0])]` location and a non-top `v` store `v` at `b`
  (`inout-sign-verified/rocq/SimpleMemory.v:1410-1412`).
- [C64] `api_sm_add_hc` (`inout-sign-verified/rocq/InoutSignApi.v:105-107`): the generic `sm_add_hc_sound`, same
  premises plus `intern_ok` and a `vsound` leaf lattice (`inout-sign-verified/rocq/SimpleMemory.v:560-565`),
  discharged for signs by `sign_vsound` (`inout-sign-verified/rocq/SimpleMemory.v:1340`); `sm_add_hc_wf`
  (`inout-sign-verified/rocq/SimpleMemory.v:509-510`). No sign-instantiated audited theorem names it.
- [C65] `api_sm_find` is `sm_find_loc` (`inout-sign-verified/rocq/InoutSignApi.v:108-109`): `sign_find_sound`,
  premises `gamma_sm st cm`, `loc_contains l b0 o0`, `read_rel ... x cm`, the result contains `x`
  (`inout-sign-verified/rocq/SimpleMemory.v:1360-1362`); over-approximation.
- [C66] `api_sm_of_list` and `api_sm_of_list_hc` (`inout-sign-verified/rocq/InoutSignApi.v:114-116`): only
  `sm_of_list_hc_wf` (`inout-sign-verified/rocq/SimpleMemory.v:371-372`); the lookup equations
  `find_sm_of_list_hc` and `find_sm_of_list` are `Lemma`s (`inout-sign-verified/rocq/SimpleMemory.v:375-386`).
- [C67] `api_sm_remove_upstream` is `sm_remove_loc` (`inout-sign-verified/rocq/InoutSignApi.v:117`):
  `sm_remove_loc_sound` when it returns `Some s`, under a frame outside `loc_bases l`
  (`inout-sign-verified/rocq/SimpleMemory.v:646-648`); `sm_remove_loc_top_raises`, `ATopAll` gives `None`
  (`inout-sign-verified/rocq/SimpleMemory.v:651-652`).
- [C68] `api_sm_remove` and `api_sm_remove_hc` (`inout-sign-verified/rocq/InoutSignApi.v:118-120`):
  `sm_remove_loc_fixed_sound` and `sm_remove_loc_fixed_hc_sound`, premise `forall b, ~ In b (loc_bases l) ->
  cm' b = cm b` (`inout-sign-verified/rocq/SimpleMemory.v:662-674`), and `sm_remove_loc_fixed_hc_wf`
  (`inout-sign-verified/rocq/SimpleMemory.v:655-656`).
- [C69] `loc_bases` of `ATopAll` is `[]` (`inout-sign-verified/rocq/SimpleMemory.v:628-629`), so for a top location the
  frame premise of C68 forces `cm' = cm` on every base: the statement covers no change of memory there, although
  the result is `sm_top` (`inout-sign-verified/rocq/SimpleMemory.v:289`). The same premise appears in
  `sc_bind_loc_hc_bottom_sound` (`inout-sign-verified/rocq/SignCexp.v:167-170`) and
  `fixed_sm_remove_top_satisfies_spec` (`inout-sign-verified/rocq/NegativeWitnesses.v:183-186`).
- [C70] `api_sm_remove_variables` and `api_sm_remove_variables_hc` (`inout-sign-verified/rocq/InoutSignApi.v:121-124`):
  `sm_remove_variables_sound` and `_hc_sound`, premise `cm' b = cm b` outside `vars`
  (`inout-sign-verified/rocq/SimpleMemory.v:681-689`), and `sm_remove_variables_hc_wf`
  (`inout-sign-verified/rocq/SimpleMemory.v:677-678`).
- [C71] `api_sm_join` (`inout-sign-verified/rocq/InoutSignApi.v:125`): `sign_join_sound`, premises `wf_state` of both
  inputs, a memory of either input is a memory of the result (`inout-sign-verified/rocq/SimpleMemory.v:1365-1367`);
  over-approximation.
- [C72] `api_sm_join_hc` (`inout-sign-verified/rocq/InoutSignApi.v:126-128`): `api_sm_join_hc_sound`, premises
  `forall t, intern t = t`, `fast_eq` true implies equal lookups, `val_fast_eq` true implies equality, `wf_state` of
  both (`inout-sign-verified/rocq/InoutSignApi.v:285-291`); `sm_join_hc_wf` also needs `veqb_ok`
  (`inout-sign-verified/rocq/SimpleMemory.v:705-707`).
- [C73] `api_sm_widen_hc` (`inout-sign-verified/rocq/InoutSignApi.v:129-131`) is `sm_join_hc`
  (`inout-sign-verified/rocq/SimpleMemory.v:310-313`): the generic `sm_widen_hc_sound_l`/`_r` and `sm_widen_hc_wf`
  (`inout-sign-verified/rocq/SimpleMemory.v:740-755`) need `vsound` and `veqb_ok`; no sign-instantiated audited
  theorem names it, and nothing is stated about termination.
- [C74] `api_sm_is_included` (`inout-sign-verified/rocq/InoutSignApi.v:132`): `sm_is_included_sound`, true implies
  every memory of `s1` is a memory of `s2` (`inout-sign-verified/rocq/SimpleMemory.v:811-813`);
  `sm_is_included_top` (`inout-sign-verified/rocq/SimpleMemory.v:831`).
- [C75] `api_sm_is_included_hc` (`inout-sign-verified/rocq/InoutSignApi.v:133-135`): `api_sm_is_included_hc_sound`,
  same shape with the `fast_eq`/`val_fast_eq` premises (`inout-sign-verified/rocq/InoutSignApi.v:294-299`).
- [C76] `api_sm_narrow` (`inout-sign-verified/rocq/InoutSignApi.v:136`): `sign_narrow_sound`, when the result is
  `Some r`, a memory of both inputs is a memory of `r` (`inout-sign-verified/rocq/SimpleMemory.v:1390-1392`). No
  statement covers a `None` (bottom) result, and by C18 no pair of states has an empty common concretisation.
- [C77] `api_sm_narrow_hc` (`inout-sign-verified/rocq/InoutSignApi.v:137-139`): `api_sm_narrow_hc_sound`, same shape
  with the callback premises (`inout-sign-verified/rocq/InoutSignApi.v:303-309`), and `sm_narrow_hc_wf`
  (`inout-sign-verified/rocq/SimpleMemory.v:867-869`).
- [C78] `api_sm_filter_shape_hc` (`inout-sign-verified/rocq/InoutSignApi.v:140-142`): `sm_filter_shape_hc_sound`, a
  memory of `st` is a memory of the restriction (`inout-sign-verified/rocq/SimpleMemory.v:1113-1116`), premises
  `intern_ok`, `wf_pset shape`, `wf_state st`; `sm_filter_shape_hc_wf` (`inout-sign-verified/rocq/SimpleMemory.v:1109-1110`).
- [C79] `api_sm_overwrite_shape_hc` (`inout-sign-verified/rocq/InoutSignApi.v:143-145`):
  `sm_overwrite_shape_hc_sound`, premises `gamma_sm cur cm_in`, `gamma_sm prev cm_out` and `cm_out = cm_in`
  outside the shape (`inout-sign-verified/rocq/SimpleMemory.v:1246-1250`); `sm_overwrite_shape_hc_wf`
  (`inout-sign-verified/rocq/SimpleMemory.v:1236-1238`).
- [C80] `api_sm_reuse` and `api_sm_reuse_shape_hc` (`inout-sign-verified/rocq/InoutSignApi.v:146-149`):
  `sm_reuse_sound` and `sm_reuse_shape_hc_sound` with the premises of C79, and `sm_reuse_shape_hc_wf`
  (`inout-sign-verified/rocq/SimpleMemory.v:1265-1286`).
- [C81] `api_sm_start_recursive_call` and `api_sm_start_recursive_call_hc` (`inout-sign-verified/rocq/InoutSignApi.v:150-154`):
  `sm_start_recursive_call_sound` and `_hc_sound` state that the result is `Some s` and sound for `cm'`, under
  `wf_subst sub`, copies unbound in `st`, `cm'` copies equal to `cm` originals and `cm' = cm` outside origins,
  copies and withdrawal (`inout-sign-verified/rocq/SimpleMemory.v:1049-1080`); `_hc_wf` for a `Some` result
  (`inout-sign-verified/rocq/SimpleMemory.v:1040-1042`).
- [C82] `api_sm_finalize_recursive_call` and `api_sm_finalize_recursive_call_shape_hc` (`inout-sign-verified/rocq/InoutSignApi.v:155-160`):
  `sm_finalize_recursive_call_sound` and `_shape_hc_sound` state `Some s` and soundness for `cmF` under
  `wf_subst`, withdrawal disjoint from the substitution, `post` binding no withdrawn base and no origin, and the
  `cmF` relations (`inout-sign-verified/rocq/SimpleMemory.v:1150-1207`); `sm_finalize_recursive_collision_aborts`
  gives `None` when `post` still binds a withdrawn base bound in `pre` (`inout-sign-verified/rocq/SimpleMemory.v:1219-1222`).
- [C83] Zone helpers `api_zone_bottom`, `api_zone_top`, `api_zone_var` (a whole-base zone), `api_zone_join`,
  `api_zone_mem_base`, `api_zone_is_included` (`inout-sign-verified/rocq/InoutSignApi.v:166-171`) wrap
  ModelVerified operations, and `IntIntervals.insert_itv`, `IntIntervals.itv_of_list` are extracted directly
  from OffsetmapVerified (`inout-sign-verified/rocq/Extract.v:7`, `inout-sign-verified/rocq/Extract.v:434-435`);
  no theorem in this stage's `Print Assumptions` list names them (`inout-sign-verified/rocq/Extract.v:148-178`).
- [C84] `api_io` and `api_io_view` (`inout-sign-verified/rocq/InoutSignApi.v:173-175`): constructor and projection,
  no statement.
- [C85] `api_io_empty` (`inout-sign-verified/rocq/InoutSignApi.v:176`): `io_empty_wf` and `io_empty_sound`
  (`inout-sign-verified/rocq/InoutDomain.v:197`, `inout-sign-verified/rocq/InoutDomain.v:207`).
- [C86] `api_io_top` (`inout-sign-verified/rocq/InoutSignApi.v:177`): `io_top_wf` and `io_top_sound`, premise
  `trace_wf t` (`inout-sign-verified/rocq/InoutDomain.v:200`, `inout-sign-verified/rocq/InoutDomain.v:216`).
- [C87] `api_io_join` (`inout-sign-verified/rocq/InoutSignApi.v:178`): `io_join_sound_l`/`_r`, premises `wf_io` of
  both, a trace of either argument is a trace of the join (`inout-sign-verified/rocq/InoutDomain.v:225-243`).
- [C88] `api_io_narrow` (`inout-sign-verified/rocq/InoutSignApi.v:179`): `io_narrow_sound`, a trace of both arguments
  is a trace of the result (`inout-sign-verified/rocq/InoutDomain.v:251-252`).
- [C89] `api_io_is_included` (`inout-sign-verified/rocq/InoutSignApi.v:180`): `io_is_included_sound`, true implies
  inclusion of trace sets (`inout-sign-verified/rocq/InoutDomain.v:262-263`).
- [C90] `api_catenate` (`inout-sign-verified/rocq/InoutSignApi.v:181`): `api_catenate_sound`, `t1` of `c1` and `t2` of
  `c2` give `t1 ++ t2` of the result (`inout-sign-verified/rocq/InoutSignApi.v:274-275`).
- [C91] `api_io_assign` (`inout-sign-verified/rocq/InoutSignApi.v:182`): `io_assign_sound`, premises `wf_io st`,
  `wf_zone` of both zones, `gamma_io st t`, the read bits in `inputs`, the written bits in `outputs`, and, when
  `exact`, every bit of `outputs` written; conclusion for `t ++ reads ++ writes`
  (`inout-sign-verified/rocq/InoutDomain.v:329-335`).
- [C92] `api_io_assume` (`inout-sign-verified/rocq/InoutSignApi.v:183`): `io_assume_sound`, for `t ++ reads` with the
  reads in `inputs` (`inout-sign-verified/rocq/InoutDomain.v:342-345`).
- [C93] `api_io_remove_variables` (`inout-sign-verified/rocq/InoutSignApi.v:184`): `io_remove_variables_sound`, the
  trace without the events of the removed variables, under the premise that `under_outputs` is not
  `ZTop BSTop _` (`inout-sign-verified/rocq/InoutDomain.v:375-379`), and `io_remove_variables_wf`
  (`inout-sign-verified/rocq/InoutDomain.v:392`).
- [C94] `api_io_finalize_call_upstream` (`inout-sign-verified/rocq/InoutSignApi.v:185`):
  `io_finalize_call_upstream_sound_without_args`, sound for `t_pre ++ t_callee`, a trace with no argument reads
  (`inout-sign-verified/rocq/InoutDomain.v:584-586`); `refute_inout_call_args` and `refute_inout_recursive_copies`
  state that it fails the stage's two call specifications (`inout-sign-verified/rocq/NegativeWitnesses.v:44-45`,
  `inout-sign-verified/rocq/NegativeWitnesses.v:82-83`).
- [C95] `api_io_finalize_call` (arguments `args sub pre post`) passes `None` for `sub = []` and `Some (subst_key sub)` otherwise
  (`inout-sign-verified/rocq/InoutSignApi.v:186-187`); no statement names the wrapper. `io_finalize_call_fixed_sound`
  (`None`), `io_finalize_call_fixed_rec_sound` (premise `ren_ok ren`) and `io_finalize_call_fixed_no_copies`
  are stated on `io_finalize_call_fixed` (`inout-sign-verified/rocq/InoutDomain.v:589-624`); no statement gives
  `ren_ok (subst_key sub)`.
- [C96] `api_io_entry_state_upstream` (`inout-sign-verified/rocq/InoutSignApi.v:188`): only
  `refute_inout_entry_initializers` (`inout-sign-verified/rocq/NegativeWitnesses.v:111`).
- [C97] `api_io_entry_state` (`inout-sign-verified/rocq/InoutSignApi.v:189`) ignores its argument and returns
  `io_empty` (`inout-sign-verified/rocq/InoutDomain.v:647`); `io_entry_state_fixed_sound`, it describes the empty
  trace (`inout-sign-verified/rocq/InoutDomain.v:649`).
- [C98] Expression builders `api_ecint`, `api_ecreal`, `api_evar`, `api_emul`, `api_eplus`, `api_eaddrof_var`,
  `api_eindex_var` (`inout-sign-verified/rocq/InoutSignApi.v:195-201`): no statement.
- [C99] `api_float_eq_upstream` (`inout-sign-verified/rocq/InoutSignApi.v:202`): `float_eq_upstream_zeros`, the two
  binary64 zeros compare equal (`inout-sign-verified/rocq/HcexprsSpec.v:185`); nothing else.
- [C100] `api_exp_eqb_upstream` (`inout-sign-verified/rocq/InoutSignApi.v:203`): no positive statement; it enters
  the refutation of C102 through `hashcons_upstream` (`inout-sign-verified/rocq/HcexprsSpec.v:199`).
- [C101] `api_exp_eqb` (`inout-sign-verified/rocq/InoutSignApi.v:204`): `exp_eqb_fixed_eq`, true implies equality, and
  `exp_eqb_fixed_refl` (`inout-sign-verified/rocq/HcexprsSpec.v:155`, `inout-sign-verified/rocq/HcexprsSpec.v:181`);
  together an exact decision of equality of model terms.
- [C102] `api_hashcons_upstream` (`inout-sign-verified/rocq/InoutSignApi.v:205`): `refute_hcexprs_signed_zero`, it
  fails `hashcons_spec`, with `companion_hcexprs_signed_zero_same_hce` and `_values` giving the representative
  and the two distinct values (`inout-sign-verified/rocq/NegativeWitnesses.v:130-145`).
- [C103] `api_hashcons` (`inout-sign-verified/rocq/InoutSignApi.v:206`): `api_hashcons_sound`
  (`inout-sign-verified/rocq/InoutSignApi.v:271`). `hashcons_fixed_same` shows the returned representative is the
  query itself (`inout-sign-verified/rocq/HcexprsSpec.v:202`), so the statement holds of any function returning
  its query; the only statement about the returned table, `hashcons_fixed_idempotent`, says that a second query
  on it again returns the query (`inout-sign-verified/rocq/HcexprsSpec.v:209-210`).
- [C104] `api_replace_upstream` (`inout-sign-verified/rocq/InoutSignApi.v:207-208`): no soundness statement;
  `replace_deleted_addrof` and `replace_keeps_inner_index` are stated for any lvalue equality
  (`inout-sign-verified/rocq/HcexprsSpec.v:481-491`).
- [C105] `api_replace` (`inout-sign-verified/rocq/InoutSignApi.v:209-210`), with `late` a variable `LVar late_var`:
  `replace_fixed_sound`, the rewritten term has after the change the value `e` had before, under three premises:
  `heir` after equals `late` before, `late`'s address is unchanged, and every other top-level lvalue of `e` keeps
  its value and address (`inout-sign-verified/rocq/HcexprsSpec.v:435-446`).
- [C106] `api_syntactic_read_count` and `api_syntactic_addr_count` (`inout-sign-verified/rocq/InoutSignApi.v:211-212`)
  are list lengths; `syntactic_lvalues_complete` states only that each top-level lvalue is in one of the two
  lists (`inout-sign-verified/rocq/HcexprsSpec.v:373-374`); nothing is stated about the counts.
- [C107] `api_sc_sign_code` and `api_sc_sign_cmp` (`inout-sign-verified/rocq/InoutSignApi.v:218-219`):
  `sc_sign_code_bound` (below 8), `sc_sign_code_inj`, `sc_sign_cmp_refl` and `sc_sign_cmp_eq`
  (`inout-sign-verified/rocq/SignCexp.v:30-45`).
- [C108] `api_sc_constant` (`inout-sign-verified/rocq/InoutSignApi.v:220`): `sc_constant_sound`, `Some i` contains
  `i` and `None` is top (`inout-sign-verified/rocq/SignCexp.v:54-55`).
- [C109] `api_sc_forward_unop` (`inout-sign-verified/rocq/InoutSignApi.v:221-222`): `sc_forward_unop_neg_sound`,
  `_lnot_sound` and `_bnot_signed_sound` (premise `ir_signed r = true`) (`inout-sign-verified/rocq/SignCexp.v:70-80`);
  no `sc_` statement for `UBNot` with an unsigned range or with `None`; that case unfolds to `bitwise_not ty v`
  (`inout-sign-verified/rocq/SignCexp.v:63-68`), covered for an unsigned range by the statement of C39.
- [C110] `api_sc_find_hc` (`inout-sign-verified/rocq/InoutSignApi.v:223-224`): `sc_find_hc_sound`, the premises of
  C65 (`inout-sign-verified/rocq/SignCexp.v:111-115`).
- [C111] `api_sc_bind_loc_hc` (`inout-sign-verified/rocq/InoutSignApi.v:225-227`): `sc_bind_loc_hc_wf`,
  `sc_bind_loc_hc_value_sound` (the premises of C63 plus `intern_ok`) and `sc_bind_loc_hc_bottom_sound` (the
  frame premise of C68) (`inout-sign-verified/rocq/SignCexp.v:141-175`).
- [C112] `api_sc_bind_entries_hc`, `api_sc_assign_hc`, `api_sc_start_call_hc`, `api_sc_finalize_call_hc`
  (`inout-sign-verified/rocq/InoutSignApi.v:228-242`): wf statements only (C29); no statement about concrete
  memories and none about the returned collision flag (`inout-sign-verified/rocq/SignCexp.v:212-259`).
- [C113] Premises that restrict inputs: `y <> 0` (C43, C44); `1 <= bits` or `wf_irange` (C50 to C52, C39); a source
  value inside the source range (C52); `0 <= x <= ir_max r` (C39); `trace_wf` (C86); `under_outputs` not the
  whole memory (C93); `ren_ok` (C95) (`inout-sign-verified/rocq/SignValue.v:388-390`,
  `inout-sign-verified/rocq/SignValue.v:587-589`, `inout-sign-verified/rocq/InoutDomain.v:449`).
- [C114] Premises on another component: `vsound o g` of the leaf lattice (`inout-sign-verified/rocq/SimpleMemory.v:93-99`)
  in the generic memory theorems; the narrow-refines hypothesis (`inout-sign-verified/rocq/SimpleMemory.v:881`,
  `inout-sign-verified/rocq/SimpleMemory.v:903`) discharged for signs by `sign_narrow_refines`
  (`inout-sign-verified/rocq/SimpleMemory.v:1345`); reflexivity of `v_is_included`
  (`inout-sign-verified/rocq/SimpleMemory.v:800`); the OCaml callbacks `intern`, `fast_eq`, `val_fast_eq`
  (`inout-sign-verified/rocq/InoutSignApi.v:285-309`); `gamma_ival_int` and `IvalSpec` of sibling theories
  (`inout-sign-verified/rocq/SignValue.v:12-13`).

## 5. Fidelity to upstream

- [C115] The `Sign_val` operators are transcriptions, flag formula for flag formula: `neg_unop`, the signed
  `bitwise_not`, `logical_not`, `plus`, `mul`, `cdiv`, `cmod`, `bitwise_and`, `bitwise_or`, `bitwise_xor`,
  `logical_and`, `logical_or` (`inout-sign-verified/rocq/SignValue.v:67-115`,
  `upstream:src/kernel/services/abstract_interp/sign_val.ml:48-141`). The harness compares them with the installed
  module on all 64 argument pairs (`inout-sign-verified/diff/diff_probe.ml:76-93`), recorded as matching
  (`inout-sign-verified/diff/diff_report.json:136`).
- [C116] The `Sign_value` functions are transcriptions: `is_included`, `join`, `narrow`, `bitwise_not typ`,
  `forward_unop`, `forward_binop`, `rewrap_integer`, `forward_cast`, `assume_non_zero`, `backward_comp_right`,
  `backward_binop` (`inout-sign-verified/rocq/SignValue.v:46-56`, `inout-sign-verified/rocq/SignValue.v:150-278`,
  `upstream:plugins/eva/src/values/sign_value.ml:25-45`, `upstream:plugins/eva/src/values/sign_value.ml:63-208`).
  `rel_opposite`/`rel_symmetric` (`inout-sign-verified/rocq/SignValue.v:211-219`) match
  `Logic_utils.opposite_relation`/`symmetric_relation` (`upstream:src/kernel/services/ast_queries/logic_utils.ml:16-30`).
- [C117] `range_inclusion` is a paraphrase: the model compares `ir_min`/`ir_max`
  (`inout-sign-verified/rocq/SignValue.v:133-134`), upstream compares bit widths by signedness
  (`upstream:plugins/eva/src/utils/eval_typ.ml:140-145`). No theorem relates the two; the harness compares
  `forward_cast` on widths 8, 16, 32 and 64 of both signednesses (`inout-sign-verified/diff/diff_probe.ml:151-160`).
- [C118] `scalar_typ` has `TSInt` and one catch-all `TSOther` (`inout-sign-verified/rocq/SignValue.v:182-183`) where
  upstream has `TSInt`, `TSPtr`, `TSFloat` (`upstream:plugins/eva/src/utils/eval_typ.ml:156-159`); both send every
  pair other than two `TSInt` to top (`upstream:plugins/eva/src/values/sign_value.ml:129-131`). Upstream
  `bitwise_not` reads `TInt`/`TEnum` kinds from the C type (`upstream:plugins/eva/src/values/sign_value.ml:85-91`);
  the model takes `option irange` (`inout-sign-verified/rocq/SignValue.v:150-156`).
- [C119] `add`, `find` and `remove` of `Make_Memory` are transcribed by cases of the address
  (`inout-sign-verified/rocq/SimpleMemory.v:228-285`, `upstream:plugins/eva/src/domains/simple_memory.ml:118-161`):
  `Error_Top` gives the top state in `add` and the top value in `find` in both. Upstream `remove` folds with
  `Addresses.Bits.fold_bases` and has no handler (`upstream:plugins/eva/src/domains/simple_memory.ml:144-146`);
  for `ATopAll` the model returns `None`, and the fixed variant returns `sm_top` (`inout-sign-verified/rocq/SimpleMemory.v:287-289`). The stage records this as witness
  `sm_remove_top` of class `design` (`inout-sign-verified/rocq/NegativeWitnesses.v:12`, `inout-sign-verified/rocq/NegativeWitnesses.v:180-181`).
- [C120] The exactness test is `exact_addr`, true for `AMap []` and a one-base, one-offset map
  (`inout-sign-verified/rocq/SimpleMemory.v:135-140`), in place of `Addresses.Bits.cardinal_zero_or_one`
  (`upstream:plugins/eva/src/domains/simple_memory.ml:122`); no theorem relates them.
- [C121] Lattice operations are paraphrases over HptmapVerified combinators. Join: upstream `inter` with a
  decide that drops a top result; the model uses `pt_inter_hc`, or `pt_generic_merge_hc` with `Empty` for
  one-sided keys, and the same top test (`inout-sign-verified/rocq/SimpleMemory.v:299-320`,
  `upstream:plugins/eva/src/domains/simple_memory.ml:62-68`). Inclusion: upstream `binary_predicate` with
  `decide_fst` true and `decide_snd` false; the model calls `pt_is_included` with the arguments swapped and the
  leaf test flipped (`inout-sign-verified/rocq/SimpleMemory.v:324-329`,
  `upstream:plugins/eva/src/domains/simple_memory.ml:82-89`). Narrow: upstream `join` whose decide raises on a
  bottom leaf; the model first runs a compatibility predicate, then merges with `v_narrow`, keeping `v1` where
  `v_narrow` fails (`inout-sign-verified/rocq/SimpleMemory.v:331-362`,
  `upstream:plugins/eva/src/domains/simple_memory.ml:50-60`).
- [C122] Candidate: `api_sm_narrow` and `api_sm_narrow_hc` can differ. The `_hc` compatibility test accepts a key
  whose two values are equal by `v_eqb` and keeps that value (`inout-sign-verified/rocq/SimpleMemory.v:331-343`);
  the plain test requires `v_narrow` to succeed (`inout-sign-verified/rocq/SimpleMemory.v:352-355`). For two states
  binding one base to `s_empty`, `s_narrow s_empty s_empty = None` (`inout-sign-verified/rocq/SignValue.v:54-56`),
  so the plain version returns `None` and the `_hc` version `Some`.
- [C123] Candidate: upstream `Make_Memory.widen` returns no binding when `Base.bits_sizeof` of the base is not
  known (`upstream:plugins/eva/src/domains/simple_memory.ml:73-78`); the model's widen is the join and reads no
  size (`inout-sign-verified/rocq/SimpleMemory.v:310-313`). `add` stores bindings only for bases of the form
  `Base.Var (vi, Base.Known _)` (`upstream:plugins/eva/src/domains/simple_memory.ml:104`), which bounds where this
  can arise.
- [C124] Recursion collisions: upstream passes `decide = assert false` to `replace_key` and `disjoint_union`
  (`upstream:plugins/eva/src/domains/simple_memory.ml:45-48`, `upstream:plugins/eva/src/domains/simple_memory.ml:252-276`);
  the model returns `None` (`inout-sign-verified/rocq/SimpleMemory.v:945-953`,
  `inout-sign-verified/rocq/SimpleMemory.v:970-983`), and SignCexp turns `None` into `sm_top` with a `true` flag
  (`inout-sign-verified/rocq/SignCexp.v:215-229`, `inout-sign-verified/rocq/SignCexp.v:247-259`). The stage records
  the finalize case as witness `sm_finalize_collision` of class `precond` (`inout-sign-verified/rocq/NegativeWitnesses.v:11`,
  `inout-sign-verified/rocq/NegativeWitnesses.v:152-160`); the start-call fallback has no witness.
- [C125] Candidate: the model's `replace_key_hc` flags a collision only when a renamed key is already bound and
  is not itself an origin (`inout-sign-verified/rocq/SimpleMemory.v:948-953`). Upstream joins the renamed part and
  the rest with the asserting `decide` (`upstream:src/lib/utils/hptmap.ml:1321-1337`), which also fires when two
  origins are renamed to one key; the model's `add_renamed_hc` then keeps one binding
  (`inout-sign-verified/rocq/SimpleMemory.v:213-215`). `wf_subst` excludes that case
  (`inout-sign-verified/rocq/SimpleMemory.v:1005-1007`), but `api_sm_start_recursive_call` takes any list
  (`inout-sign-verified/rocq/InoutSignApi.v:150-151`).
- [C126] The direction of the finalize substitution follows upstream: Eva passes `Recursion.revert` of the
  recursion to `finalize_call` (`upstream:plugins/eva/src/engine/transfer_stmt.ml:419`,
  `upstream:plugins/eva/src/engine/recursion.ml:123-125`), `sc_finalize_call_hc` reverts it back
  (`inout-sign-verified/rocq/SignCexp.v:253-255`) and `sm_finalize_recursive_call_shape_hc` applies `revert_subst`
  (`inout-sign-verified/rocq/SimpleMemory.v:977-983`). No theorem states that the two reversals cancel.
- [C127] `overwrite` and `reuse` are paraphrases: the model removes the shape from `on` and merges with `by`,
  preferring `by` (`inout-sign-verified/rocq/SimpleMemory.v:990-1003`); upstream merges with `decide_both = v2`,
  a traversing `decide_left` that drops keys in `bases`, and a neutral `decide_right`
  (`upstream:plugins/eva/src/domains/simple_memory.ml:315-326`).
- [C128] Domain orchestration: `sc_bind_entries_hc` binds every entry it is given
  (`inout-sign-verified/rocq/SignCexp.v:178-186`), while upstream `assume_exp` binds only lvalues whose location
  is found and has cardinal zero or one (`upstream:plugins/eva/src/domains/simple_memory.ml:216-226`); the filter is
  left to the caller. `sc_finalize_call_hc` has no builtin branch (`inout-sign-verified/rocq/SignCexp.v:247-259`,
  `upstream:plugins/eva/src/domains/simple_memory.ml:278-289`); the sign domain has no builtins
  (`upstream:plugins/eva/src/domains/sign_domain.ml:20`).
- [C129] The inout lattice, `catenate`, the effects and `remove_variables` transcribe upstream field by field
  (`inout-sign-verified/rocq/InoutDomain.v:79-146`, `upstream:plugins/eva/src/domains/inout_domain.ml:88-193`), with
  `Memory_zone.meet` in `join` modelled by `z_narrow` as the stage states (`inout-sign-verified/rocq/InoutDomain.v:82`,
  `upstream:plugins/eva/src/domains/inout_domain.ml:107`). `io_reuse` returns the previous output, as
  `Domain_builder.Complete` (`inout-sign-verified/rocq/InoutDomain.v:139-141`,
  `upstream:plugins/eva/src/domains/domain_builder.ml:79-80`).
- [C130] The stage records seven witnesses: four of class `bug` (`inout_call_args`, `inout_recursive_copies`,
  `inout_entry_initializers`, `hcexprs_signed_zero`), `sm_finalize_collision` (`precond`), `sm_remove_top`
  (`design`) and `logical_or_precision` (`cand`) (`inout-sign-verified/rocq/NegativeWitnesses.v:7-13`).
- [C131] `refute_inout_call_args` refutes, for upstream `catenate pre post`
  (`upstream:plugins/eva/src/domains/inout_domain.ml:235-236`), a specification in which the argument reads come
  between the caller's trace and the callee's (`inout-sign-verified/rocq/NegativeWitnesses.v:38-54`); the fixed
  version inserts `effects_assume args_reads` (`inout-sign-verified/rocq/InoutDomain.v:580-582`). The zone of the
  arguments is a parameter; how it is computed is not modelled (`inout-sign-verified/rocq/InoutDomain.v:576-579`).
- [C132] `refute_inout_recursive_copies` uses a renaming argument that upstream `finalize_call` ignores
  (`inout-sign-verified/rocq/NegativeWitnesses.v:72-95`, `upstream:plugins/eva/src/domains/inout_domain.ml:235-236`);
  `refute_inout_entry_initializers` refutes a fold of `catenate` over initializer effects, the stage's model of
  the entry state (`inout-sign-verified/rocq/InoutDomain.v:640-644`, `inout-sign-verified/rocq/NegativeWitnesses.v:109-115`);
  upstream starts from `Domain.empty ()` and applies a non-constant initializer through `Transfer_stmt.assign`
  (`upstream:plugins/eva/src/engine/initialization.ml:105-114`, `upstream:plugins/eva/src/engine/initialization.ml:392-396`).
- [C133] `refute_hcexprs_signed_zero` relies on `float_eq_upstream`, which the stage states models the derived
  float equality on binary64 bit patterns (`inout-sign-verified/rocq/HcexprsSpec.v:5-12`,
  `inout-sign-verified/rocq/HcexprsSpec.v:60-63`); upstream derives equality over `CReal of float * fkind * string
  option` (`upstream:plugins/eva/src/ast/eva_ast_types.ml:61`, `upstream:plugins/eva/src/ast/eva_ast_types.ml:79`).
- [C134] Candidate: upstream derived equality compares the `typ` of `UnOp`/`BinOp` and the source text of
  `CInt64` (`upstream:plugins/eva/src/ast/eva_ast_types.ml:48-49`, `upstream:plugins/eva/src/ast/eva_ast_types.ml:59`),
  while `equal_tag` ignores the tag's type (`upstream:plugins/eva/src/ast/eva_ast_types.ml:37`). The model has
  neither component (`inout-sign-verified/rocq/HcexprsSpec.v:27-46`), so `exp_eqb_fixed` equates terms that
  upstream `Exp.equal` can separate; `eval` ignores types (`inout-sign-verified/rocq/HcexprsSpec.v:256-264`), so
  `hashcons_spec` cannot observe it.
- [C135] Candidate: `api_replace` is the model of `E.replace` (`inout-sign-verified/rocq/HcexprsSpec.v:388-408`,
  `upstream:plugins/eva/src/domains/hcexprs.ml:58-71`) and does not apply the height limit of `HCE.replace`
  (`upstream:plugins/eva/src/domains/hcexprs.ml:108-114`); `hce_replace` models the limit
  (`inout-sign-verified/rocq/HcexprsSpec.v:417-430`) but is not exported (`inout-sign-verified/rocq/InoutSignApi.v:207-212`).
- [C136] Candidate: the `height` used by `hce_replace` counts a constant and any lvalue, address or start-of
  term as 1 (`inout-sign-verified/rocq/HcexprsSpec.v:410-415`), where upstream `height_exp` counts a constant as
  0 and an lvalue as its host and offset depth plus one (`upstream:plugins/eva/src/ast/eva_ast_utils.ml:147-166`),
  so the limit of 8 can cut at a different term size; `hce_replace_height_bound` is stated against the model's
  `height` (`inout-sign-verified/rocq/HcexprsSpec.v:495-497`).
- [C137] Candidate: `syntactic_lvalues` returns lists (`inout-sign-verified/rocq/HcexprsSpec.v:352-362`) where upstream
  gathers `HCESet` sets (`upstream:plugins/eva/src/domains/hcexprs.ml:124-142`), so `api_syntactic_read_count`
  counts a repeated lvalue once per occurrence.
- [C138] `replace` does not enter lvalues, as upstream returns an unequal `Lval` unchanged
  (`upstream:plugins/eva/src/domains/hcexprs.ml:62-63`); the stage records it with `replace_keeps_inner_index` and
  leaves the kill of dependent terms to the caller (`inout-sign-verified/rocq/HcexprsSpec.v:485-492`).

## 6. Limits of what is proved

- [C139] A caller must establish `wf_state`/`wf_io` of the inputs, including outputs of `sm_join`, `sm_narrow`,
  `io_join`, `io_narrow` and `catenate`, which no audited theorem states (C27, C28), and the callback
  properties `intern t = t`, sound `fast_eq`, sound `val_fast_eq` (`inout-sign-verified/rocq/InoutSignApi.v:285-309`).
- [C140] A caller must supply an `env` whose flags and sizes describe the real variables and integer type
  identifiers that are equal exactly for equal C types: the memory statements are relative to `write_rel`/`read_rel`
  over that `env` (`inout-sign-verified/rocq/SimpleMemory.v:148-185`).
- [C141] A caller of the inout functions must supply zones that contain the read and written bits and an `exact`
  flag only when every bit of `outputs` is written (`inout-sign-verified/rocq/InoutDomain.v:329-335`); no statement
  of the stage computes these zones.
- [C142] Integer codes are decoded without a failure case: unknown operator codes become `BOther` and unknown
  relation codes become `!=` (`inout-sign-verified/rocq/InoutSignApi.v:46-53`, `inout-sign-verified/rocq/InoutSignApi.v:74-75`).
- [C143] Extraction replaces `positive`, `Z` and `N` by `Zarith_shim.z`, `nat` by OCaml `int`, and `comparison` by
  `int` (0, -1, 1) (`inout-sign-verified/rocq/Extract.v:268-288`); 104 `Extract Inlined Constant` directives realise
  standard-library numeric constants by `Zarith_shim` functions, with `Z.div`/`Z.modulo` as floor and `Z.quot`/`Z.rem`
  as truncation (`inout-sign-verified/rocq/Extract.v:290-402`). `ExtractDiff.v` repeats the same directives verbatim
  (`inout-sign-verified/rocq/ExtractDiff.v:24-44`, `inout-sign-verified/rocq/ExtractDiff.v:46-158`). No stage
  definition is realised by an `Extract Constant`.
- [C144] Through these replacements `api_sc_sign_code`, `api_syntactic_read_count` and `api_syntactic_addr_count`
  return OCaml `int`, and `api_sc_sign_cmp` returns an `int` (`inout-sign-verified/rocq/InoutSignApi.v:211-219`,
  `inout-sign-verified/rocq/Extract.v:282-288`).
- [C145] Theorem counts in `Extract.v` comments disagree with its lists: line 11 says "212 theorems" (omitting
  SignCexp) for 228 `Print Assumptions` lines (`inout-sign-verified/rocq/Extract.v:18-259`), and the SignCexp header
  says 15 for 16 lines (`inout-sign-verified/rocq/Extract.v:11`, `inout-sign-verified/rocq/Extract.v:130-146`).
  Extraction is split across two files with accurate counts: `Extract.v` extracts 42 Frama-C-facing roots to
  `inout_sign_core_rocq.ml` (12 `SignValue` constants and functions, 2 `IntIntervals` functions and 28 `InoutSignApi`
  operations; `inout-sign-verified/rocq/Extract.v:404-463`), and `ExtractDiff.v` extracts 127 roots under the same
  directives to `inout_sign_diff_rocq.ml` (every root of `Extract.v` plus the remaining 85 `InoutSignApi` operations;
  `inout-sign-verified/rocq/ExtractDiff.v:160-290`, auditing no assumptions, `inout-sign-verified/rocq/ExtractDiff.v:6-7`).
- [C146] No statement relates the model to upstream OCaml: agreement is tested by the harness only
  (`inout-sign-verified/diff/diff_report.json:135-142`). The CompCert bridge states sign transfer at 32-bit signed
  `int` (`inout-sign-verified/rocq/InoutSignCompCertBridge.v:181-190`), sign memory against `Mem.load` at offset 0
  through an injective block map (`inout-sign-verified/rocq/InoutSignCompCertBridge.v:404-451`), and frame facts for
  inout; no bridge statement mentions `gamma_io` (`inout-sign-verified/rocq/InoutSignCompCertBridge.v:534-684`).
- [C147] Absent statements a reader would expect: none on a `None` result of memory narrowing (C76); none on the
  SignCexp assignment and call orchestration beyond wf (C112); none on termination of widening; no completeness
  or precision result beyond `inject_int_exact`, `s_narrow_reduce`, `reduce_product_refines` and `sign_add_exact`
  (`inout-sign-verified/rocq/SignValue.v:363-364`, `inout-sign-verified/rocq/SimpleMemory.v:1410-1412`).
