# Specification digest: `ival-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/ival-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `ival-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The abstract value is the record `itv` with fields `min : option Z`, `max : option Z`, `rem : Z` and
  `modu : Z`, field for field the OCaml record `itv` of `Int_interval` (`None` is an infinite bound in both).
  `ival-verified/rocq/IvalSpec.v:6-11` `upstream:src/kernel/services/abstract_interp/int_interval.ml:11-17`
- [C2] Bottom is not a value of `itv`: partial results use the inductive `or_bottom` with constructors
  `Bottom` and `Value`, where upstream uses the polymorphic variants `` `Bottom `` and `` `Value ``.
  `ival-verified/rocq/IvalSpec.v:13-18` `upstream:src/kernel/services/abstract_interp/int_interval.ml:128-131`
- [C3] Only the interval layer is modelled. Upstream `Int_val.t` is `Set of Int_set.t | Itv of Int_interval.t`
  and `Ival.t` is `Bottom | Int of Int_val.t | Float of Fval.t`; every operation named in the `Extraction`
  commands of `Extract.v` (34 operations linked by Frama-C) and `ExtractDiff.v` (46 operations linked by the
  differential harness, adding the 12 operations no Frama-C file calls) takes or returns `itv` values (alone
  or inside `or_bottom`, `option` or a pair), or a `truth` (`forward_comp` in `ExtractDiff.v`), and no Rocq
  definition models `Int_set`, `Fval` or the `Ival` sum.
  `ival-verified/rocq/Extract.v:303-342` `ival-verified/rocq/ExtractDiff.v:1-6`
  `ival-verified/rocq/ExtractDiff.v:120-166` `upstream:src/kernel/services/abstract_interp/int_val.ml:20-22`
  `upstream:src/kernel/services/abstract_interp/ival.ml:38-41`
- [C4] `relation` (`Lt | Le | Gt | Ge | Eq | Ne`) stands for the `Cil_types` relation that upstream
  `forward_comp` matches on (`Rle`, `Rge`, `Rlt`, `Rgt`, `Req`, `Rneq`), and `truth` (`True | False | Unknown`)
  for the three answers of the forward comparisons; the differential harness maps them one to one.
  `ival-verified/rocq/IvalSpec.v:20-24` `upstream:src/kernel/services/abstract_interp/int_val.ml:552-559`
  `ival-verified/diff/diff_probe.ml:171-182`
- [C5] Lattice functions modelled from `Int_interval`: `top`, `inject_singleton`, `inject_range`,
  `make_or_bottom`, `mem`, `cardinal`, `is_included`, `join`, `link`, `narrow` (= `meet`), `widen`,
  `intersects`, `cardinal_zero_or_one`, `complement_under`.
  `ival-verified/rocq/IvalSpec.v:360-392` `ival-verified/rocq/IvalLattice.v:89-94`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:112-131`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:159-219`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:306-402`
- [C6] Arithmetic modelled from `Int_interval`: `add_singleton_int`, `add`, `add_under`, `neg`, `abs`,
  `scale`, `scale_div`, `scale_div_under`, `scale_rem`, `c_rem`, `mul`, `div`, `ediv`, `cast`, `subdivide`,
  `reduce_sign`, `reduce_bit`. `ival-verified/rocq/IvalArith.v:7-12`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:464-824`
- [C7] Operations modelled from `Int_val`/`Ival` rather than `Int_interval`: `forward_comp`,
  `backward_comp_left` and its `diff_if_one`, `shift_left`, `shift_right`, `extract_bits`,
  `bitwise_signed_not`, `bitwise_unsigned_not`, `bitwise_and`/`or`/`xor`, and `backward_mult_int_left`
  (from `Ival`). `ival-verified/rocq/IvalBackward.v:62-70` `ival-verified/rocq/IvalBackward.v:362`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:273-298`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:499-573`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:637-644`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:974-1007`
  `upstream:src/kernel/services/abstract_interp/ival.ml:587-645`
- [C8] `wf_bool` is described as the computable counterpart of `Int_interval.check`, which upstream
  calls `Kernel.fatal` on failure instead of returning a boolean.
  `ival-verified/rocq/IvalExtended.v:6` `ival-verified/rocq/IvalExtended.v:20-35`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:86-106`
- [C9] `sub` is defined as `add t1 (neg t2)`; the `Int_interval` interface lists no `sub`, and the harness
  compares it with `Int_interval.add t1 (Int_interval.neg t2)`. `ival-verified/rocq/IvalArith.v:292-293`
  `upstream:src/kernel/services/abstract_interp/int_interval.mli:68-82` `ival-verified/diff/diff_probe.ml:210`
- [C10] Left out of the model: the sharing of small integer singletons in `Ival`, the datatype functions
  (`compare`, `hash`, `pretty`), `fold_int`/`to_seq`, and the `size` parameter of `widen` with its
  bit-size thresholds; Rocq `widen` takes only a `list Z` of hints.
  `upstream:src/kernel/services/abstract_interp/ival.ml:33-54`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:23-82`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:318-341`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:430-454` `ival-verified/rocq/IvalLattice.v:471`
- [C11] The concrete operations are over unbounded `Z` with Rocq stdlib bit functions (`Z.lnot`, `Z.land`,
  `Z.lor`, `Z.lxor`, `Z.shiftl`, `Z.shiftr`); casts are given by the arithmetic `z_cast` and bit fields by
  `z_extract_bits`. `ival-verified/rocq/IvalBitwise.v:5-13` `ival-verified/rocq/IvalSpec.v:108-114`

## 2. Concretisation

- [C12] `gamma t x` holds iff `bound_le t.(min) x`, `bound_ge t.(max) x` and `Z.modulo x t.(modu) = t.(rem)`.
  `ival-verified/rocq/IvalSpec.v:40-43`
- [C13] `bound_le None x` and `bound_ge None x` are `Logic.True`: these two branches hold of every concrete
  value, so an infinite bound constrains nothing. `ival-verified/rocq/IvalSpec.v:28-38`
- [C14] `top` is `mk_itv None None 0 1`, the same record as upstream `top`; `top_sound` states that every
  integer is in `gamma top` (its proof uses `Z.mod_1_r`, so the congruence clause with `modu = 1` and
  `rem = 0` holds of every value). `ival-verified/rocq/IvalSpec.v:360` `ival-verified/rocq/IvalSpec.v:401-405`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:19`
- [C15] There is no concretisation of `or_bottom`: `Bottom` appears in statements either as `Logic.False`
  in a match on the result or through a conclusion of the form `exists r, ... = Value r`, so the empty
  meaning of `Bottom` is a convention of each statement, not a definition.
  `ival-verified/rocq/IvalSpec.v:467-473` `ival-verified/rocq/IvalReduce.v:55-61`
  `ival-verified/rocq/IvalArith.v:958-961`
- [C16] Every well-formed `itv` has a member (`wf_nonempty`); a record that breaks clause 5 of `wf`, such
  as `min = Some 1`, `max = Some 0`, has an empty `gamma` by the definition of `gamma`.
  `ival-verified/rocq/IvalSpec.v:189-201` `ival-verified/rocq/IvalSpec.v:40-43`
- [C17] In `backward_mult_int_left_sound` the branch `Value None` is `Logic.True`, so it holds of every
  concrete left operand and means "no reduction". `ival-verified/rocq/IvalBackward.v:580-587`
- [C18] In `forward_comp_sound` only the answers `True` and `False` carry an obligation; `Unknown` holds of
  every pair of operands. `ival-verified/rocq/IvalBackward.v:127-131`
- [C19] The CompCert bridge lifts `gamma` to machine integers: `gamma_int_signed t x` is
  `gamma t (Int.signed x)` and `gamma_int_unsigned t x` is `gamma t (Int.unsigned x)`.
  `ival-verified/rocq/IvalCompCertBridge.v:452-456`
- [C20] `ediv_eucl a b` and `erem_eucl a b` are defined for every `b`; for `b = 0` they return `0` and `a`,
  and the specification `ediv_eucl_spec` is stated for `b <> 0` only. `ival-verified/rocq/IvalSpec.v:64-77`

## 3. Well-formedness

- [C21] `wf t` has five clauses: `0 < t.(modu)`; `0 <= t.(rem) < t.(modu)`; a finite `min` is congruent to
  `rem` modulo `modu`; a finite `max` likewise; and `a <= b` when both bounds are finite.
  `ival-verified/rocq/IvalSpec.v:45-50`
- [C22] The upstream interface states the same conditions for `make` (min <= max, 0 <= rem < modu, both
  bounds congruent to rem), but upstream `check` tests only `is_safe_modulo` and `is_safe_bound` and has no
  test of `min <= max`. `upstream:src/kernel/services/abstract_interp/int_interval.mli:34-38`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:94-106`
- [C23] `wf_bool` includes the ordering test and `wf_bool_iff` states `wf_bool t = true <-> wf t`.
  `ival-verified/rocq/IvalExtended.v:32-37`
- [C24] Unconditional preservation (wf inputs to wf output): `neg_wf`, `abs_wf`, `add_singleton_int_wf`,
  `add_wf`, `sub_wf`, `scale_wf` (any factor), `mul_wf`. `ival-verified/rocq/IvalArith.v:26`
  `ival-verified/rocq/IvalArith.v:112` `ival-verified/rocq/IvalArith.v:211-212`
  `ival-verified/rocq/IvalArith.v:261-262` `ival-verified/rocq/IvalArith.v:295-296`
  `ival-verified/rocq/IvalArith.v:353` `ival-verified/rocq/IvalArith.v:660-661`
- [C25] Further unconditional preservation: `join_wf`, `widen_wf`, `bitwise_signed_not_wf`, `bitwise_and_wf`,
  `bitwise_or_wf`, `bitwise_xor_wf`, `extract_bits_wf`, `link_wf`, `scale_div_wf`, `scale_rem_wf`.
  `ival-verified/rocq/IvalLattice.v:126-127` `ival-verified/rocq/IvalLattice.v:520-521`
  `ival-verified/rocq/IvalBitwise.v:375-376` `ival-verified/rocq/IvalBitwise.v:883-884`
  `ival-verified/rocq/IvalBitwise.v:987-988` `ival-verified/rocq/IvalBitwise.v:1187-1188`
  `ival-verified/rocq/IvalBitwise.v:1775-1776` `ival-verified/rocq/IvalExtended.v:328-329`
  `ival-verified/rocq/IvalExtended.v:844-845` `ival-verified/rocq/IvalExtended.v:1126-1127`
- [C26] Preservation under a size premise `1 <= size`: `cast_wf` and `bitwise_unsigned_not_wf`;
  `inject_range_wf` assumes `a <= b` when both bounds are finite; `make_or_bottom_wf` assumes `0 < m`,
  `0 <= r < m` and congruent bounds. `ival-verified/rocq/IvalArith.v:1283-1284`
  `ival-verified/rocq/IvalBitwise.v:397-398` `ival-verified/rocq/IvalSpec.v:420-422`
  `ival-verified/rocq/IvalExtended.v:47-53`
- [C27] Five statements derive `wf` of a `Value` result with no `wf` premise on the inputs: `make_wf`,
  `div_wf`, `ediv_wf`, `c_rem_wf`, `complement_under_wf`. `ival-verified/rocq/IvalSpec.v:436-437`
  `ival-verified/rocq/IvalArith.v:954-955` `ival-verified/rocq/IvalArith.v:1020-1021`
  `ival-verified/rocq/IvalArith.v:1059-1060` `ival-verified/rocq/IvalArith.v:1174-1175`
- [C28] Statements of the form "wf inputs and result `Value t` (or `Some`) imply `wf t`": `narrow_wf`,
  `diff_if_one_wf` (from `wf l` only), `backward_comp_left_wf`, `backward_mult_int_left_wf`,
  `shift_left_wf`, `shift_right_wf`, `add_under_wf`, `scale_div_under_wf`, `reduce_sign_wf`,
  `reduce_bit_wf`, `subdivide_wf`.
  `ival-verified/rocq/IvalLattice.v:223-224` `ival-verified/rocq/IvalBackward.v:189-190`
  `ival-verified/rocq/IvalBackward.v:288-289` `ival-verified/rocq/IvalBackward.v:517-520`
  `ival-verified/rocq/IvalBitwise.v:1368-1369` `ival-verified/rocq/IvalBitwise.v:1625-1626`
  `ival-verified/rocq/IvalExtended.v:437-440` `ival-verified/rocq/IvalExtended.v:922-925`
  `ival-verified/rocq/IvalReduce.v:37-40` `ival-verified/rocq/IvalReduce.v:344-347`
  `ival-verified/rocq/IvalExtended.v:1312-1315`
- [C29] The audited `*_sound` statements over `itv` inputs assume `wf` of those inputs (for example
  `add_sound`, `is_included_sound`); the exceptions read are `mem_iff` (audited, no `wf` premise) and the
  unaudited lemmas `forward_le_sound` and `div_range_sound`, which carry no `wf` premise either. No
  statement establishes `wf` of a record built outside the Rocq functions, such as one passed in from
  OCaml. `ival-verified/rocq/IvalArith.v:279-281` `ival-verified/rocq/IvalSpec.v:515-518`
  `ival-verified/rocq/IvalSpec.v:505-506` `ival-verified/rocq/IvalBackward.v:72-75`
  `ival-verified/rocq/IvalArith.v:816-821`
- [C30] Upstream also exports an unchecked `make` that builds the record without any test, with the comment
  that callers are expected to check; the harness's `to_fc_itv` converts a Rocq value to `Int_interval.t`
  through that `make`.
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:826-828`
  `ival-verified/diff/diff_probe.ml:144-145`

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C31] `top`: `top_wf` (well-formedness) and `top_sound` (every integer is in `gamma top`).
  `ival-verified/rocq/Extract.v:12-13` `ival-verified/rocq/IvalSpec.v:396-405`
- [C32] `inject_singleton`: `inject_singleton_wf`; `inject_singleton_sound` is exact (`gamma ... x <-> x = e`).
  `ival-verified/rocq/Extract.v:14-15` `ival-verified/rocq/IvalSpec.v:407-414`
- [C33] `inject_range`: `inject_range_wf` (premise: ordered finite bounds); `inject_range_sound` is exact
  (`gamma <-> bound_le mn x /\ bound_ge mx x`). `ival-verified/rocq/Extract.v:16-17`
  `ival-verified/rocq/IvalSpec.v:420-430`
- [C34] `make`: `make_wf` (`Value t -> wf t`); `make_sound` is an exact equivalence between "within the bounds
  and `x mod m = r mod m`" and membership in the result, under the premise `0 < m`; nothing is stated for
  `m <= 0`, where `make` returns `Bottom`. `ival-verified/rocq/Extract.v:18-19`
  `ival-verified/rocq/IvalSpec.v:373-379` `ival-verified/rocq/IvalSpec.v:436-473`
- [C35] `mem`: `mem_iff` is exact (`mem x t = true <-> gamma t x`), with no `wf` premise.
  `ival-verified/rocq/Extract.v:20` `ival-verified/rocq/IvalSpec.v:505-506`
- [C36] `is_included`: `is_included_sound` gives one direction only (a `true` answer implies inclusion of
  the concretisations); nothing is stated about a `false` answer. `ival-verified/rocq/Extract.v:21`
  `ival-verified/rocq/IvalSpec.v:515-518`
- [C37] `join`: `join_wf`; `join_sound` is an over-approximation of the union.
  `ival-verified/rocq/Extract.v:23-24` `ival-verified/rocq/IvalLattice.v:148-150`
- [C38] `narrow`: `narrow_wf`; `narrow_sound` (every common element yields a `Value` result containing it)
  and `narrow_complete` (every element of a `Value` result is in both operands) together make the
  result exact for the intersection. `ival-verified/rocq/Extract.v:25-27`
  `ival-verified/rocq/IvalLattice.v:283-286` `ival-verified/rocq/IvalLattice.v:342-345`
- [C39] `widen`: `widen_wf`; `widen_sound` is an over-approximation of the union of the two operands, for
  any hint list. `ival-verified/rocq/Extract.v:28-29` `ival-verified/rocq/IvalLattice.v:585-587`
- [C40] `neg`, `abs`, `add_singleton_int`: `*_wf` and an over-approximation of `- x`, `Z.abs x`, `i + x`.
  `ival-verified/rocq/Extract.v:31-36` `ival-verified/rocq/IvalArith.v:37-38`
  `ival-verified/rocq/IvalArith.v:150-151` `ival-verified/rocq/IvalArith.v:223-224`
- [C41] `add`, `sub`, `mul`: `*_wf` and an over-approximation of `x + y`, `x - y`, `x * y` with no range
  premise. `ival-verified/rocq/Extract.v:37-40` `ival-verified/rocq/Extract.v:43-44`
  `ival-verified/rocq/IvalArith.v:279-281` `ival-verified/rocq/IvalArith.v:301-303`
  `ival-verified/rocq/IvalArith.v:723-725`
- [C42] `scale`: `scale_wf`; `scale_sound` is an over-approximation of `f * x` for every `f`, including 0.
  `ival-verified/rocq/Extract.v:41-42` `ival-verified/rocq/IvalArith.v:375-376`
- [C43] `div`, `ediv`: `div_wf`, `ediv_wf`; `div_sound` and `ediv_sound` are over-approximations of
  `Z.quot xv yv` and `ediv_eucl xv yv` under the premise `yv <> 0`, and also assert the result is a
  `Value`. `ival-verified/rocq/Extract.v:45-48` `ival-verified/rocq/IvalArith.v:958-961`
  `ival-verified/rocq/IvalArith.v:1024-1027`
- [C44] `c_rem`: `c_rem_wf`; `c_rem_sound` is an over-approximation of `Z.rem x y` under `y <> 0`, with a
  `Value` result. `ival-verified/rocq/Extract.v:49-50` `ival-verified/rocq/IvalArith.v:1118-1121`
- [C45] `complement_under`: `complement_under_wf`; `complement_under_sound` is an under-approximation:
  every member of a `Value` result lies in `[lo, hi]` and outside `gamma t`.
  `ival-verified/rocq/Extract.v:51-52` `ival-verified/rocq/IvalArith.v:1191-1194`
- [C46] `cast`: `cast_wf` and `cast_sound`, both under `1 <= size`; the soundness is an over-approximation of
  `z_cast size signed x`. `ival-verified/rocq/Extract.v:53-54` `ival-verified/rocq/IvalArith.v:1334-1336`
- [C47] `forward_comp`: only `forward_comp_sound`, which states that `True` implies `eval_rel op x y` and
  `False` implies its negation (soundness of the definite answers); no `wf` statement is needed since the
  result is a `truth`. `ival-verified/rocq/Extract.v:56` `ival-verified/rocq/IvalBackward.v:127-131`
- [C48] `backward_comp_left` and `diff_if_one`: `backward_comp_left_wf` and `backward_comp_left_sound`
  (over-approximation of the left values `x` related by `op` to some `y` of the right operand, with a
  `Value` result); `diff_if_one_wf` (from `wf l` only) and `diff_if_one_sound` (over-approximation of
  the left values `x` distinct from some `y` of `r`, with a `Value` result).
  `ival-verified/rocq/Extract.v:57-58` `ival-verified/rocq/Extract.v:61-62`
  `ival-verified/rocq/IvalBackward.v:189-190` `ival-verified/rocq/IvalBackward.v:248-251`
  `ival-verified/rocq/IvalBackward.v:301-304`
- [C49] `backward_mult_int_left`: `backward_mult_int_left_wf` (for `Value (Some t)`);
  `backward_mult_int_left_sound` is an over-approximation of the `l` with `l * r` in `result` for some `r`
  in `right`, where `Bottom` is `False` and `Value None` is no information.
  `ival-verified/rocq/Extract.v:59-60` `ival-verified/rocq/IvalBackward.v:517-520`
  `ival-verified/rocq/IvalBackward.v:580-587`
- [C50] `bitwise_signed_not`: over-approximation of `Z.lnot x`; `bitwise_unsigned_not`: over-approximation of
  `z_cast size false (Z.lnot x)` under `1 <= size`. `ival-verified/rocq/Extract.v:64-67`
  `ival-verified/rocq/IvalBitwise.v:382-383` `ival-verified/rocq/IvalBitwise.v:404-407`
- [C51] `bitwise_and`, `bitwise_or`, `bitwise_xor`: `*_wf` and over-approximations of `Z.land`, `Z.lor`,
  `Z.lxor` on all of `Z`, with no sign or width premise. `ival-verified/rocq/Extract.v:68-73`
  `ival-verified/rocq/IvalBitwise.v:898-900` `ival-verified/rocq/IvalBitwise.v:994-996`
  `ival-verified/rocq/IvalBitwise.v:1202-1204`
- [C52] `shift_left`, `shift_right`: `*_wf` for `Value` results; `*_sound` are over-approximations of
  `Z.shiftl x y` and `Z.shiftr x y` under the premise `0 <= y`, with a `Value` result.
  `ival-verified/rocq/Extract.v:74-77` `ival-verified/rocq/IvalBitwise.v:1402-1405`
  `ival-verified/rocq/IvalBitwise.v:1681-1684`
- [C53] `extract_bits`: `extract_bits_wf`; `extract_bits_sound` is an over-approximation of
  `z_extract_bits start stop x` under `0 <= start` and `start <= stop`. `ival-verified/rocq/Extract.v:78-79`
  `ival-verified/rocq/IvalBitwise.v:1795-1798`
- [C54] `wf_bool`: `wf_bool_iff`, an exact characterisation of `wf`; it is the only exported operation whose
  only statement is about well-formedness. `ival-verified/rocq/Extract.v:81`
  `ival-verified/rocq/IvalExtended.v:37`
- [C55] `make_or_bottom`: `make_or_bottom_wf` and `make_or_bottom_sound` (exact equivalence), both under
  `0 < m`, `0 <= r < m` and bounds congruent to `r`. `ival-verified/rocq/Extract.v:82-83`
  `ival-verified/rocq/IvalExtended.v:47-78`
- [C56] `cardinal`: `cardinal_bounded_exact` (a `Some c` answer gives `1 <= c` and a duplicate-free list of
  length `c` whose members are exactly `gamma t`) and `cardinal_none_unbounded` (a `None` answer gives,
  for every `n`, `n` distinct members). `ival-verified/rocq/Extract.v:84-85`
  `ival-verified/rocq/IvalExtended.v:127-134` `ival-verified/rocq/IvalExtended.v:175-182`
- [C57] `cardinal_zero_or_one`: `cardinal_zero_or_one_spec` (exact: `true` iff any two members are equal) and
  `cardinal_zero_or_one_iff_cardinal_one`. `ival-verified/rocq/Extract.v:86-87`
  `ival-verified/rocq/IvalExtended.v:218-221` `ival-verified/rocq/IvalExtended.v:261-263`
- [C58] `intersects`: `intersects_iff`, exact (`true` iff a common member exists).
  `ival-verified/rocq/Extract.v:88` `ival-verified/rocq/IvalExtended.v:288-290`
- [C59] `link`: `link_wf`; `link_sound` is an under-approximation of the union (every member of the result
  is in one operand). `ival-verified/rocq/Extract.v:89-90` `ival-verified/rocq/IvalExtended.v:370-372`
- [C60] `add_under`: `add_under_wf`; `add_under_sound` is an under-approximation (every member `z` of a
  `Value` result is `x + y` for some members). `ival-verified/rocq/Extract.v:91-92`
  `ival-verified/rocq/IvalExtended.v:459-463`
- [C61] `scale_div`: `scale_div_wf` (no premise on `f`); `scale_div_sound` is an over-approximation of
  `div_op pos x f` under `f <> 0`. `ival-verified/rocq/Extract.v:93-94`
  `ival-verified/rocq/IvalExtended.v:891-893`
- [C62] `scale_div_under`: `scale_div_under_wf`; `scale_div_under_sound` is an under-approximation (every
  member of a `Value` result is `div_op pos x f` for a member `x`) under `f <> 0`; `scale_div_under_exact`
  states `scale_div_under pos f t = Value (scale_div pos f t)` under `f <> 0` and
  `scale_div_exact_cond pos f t = true` (no `wf` premise); and `scale_div_under_complete` gives a `Value`
  result covering every `div_op pos x f` under `wf t`, `f <> 0` and `scale_div_exact_cond pos f t = true`.
  `ival-verified/rocq/Extract.v:95-98` `ival-verified/rocq/IvalExtended.v:922-925`
  `ival-verified/rocq/IvalExtended.v:939-943` `ival-verified/rocq/IvalExtended.v:998-1022`
- [C63] `scale_rem`: `scale_rem_wf`; `scale_rem_sound` is an over-approximation of `rem_op pos x f` under
  `f <> 0`. `ival-verified/rocq/Extract.v:99-100` `ival-verified/rocq/IvalExtended.v:1223-1225`
- [C64] `subdivide`: `subdivide_wf`, `subdivide_cover` (exact: the two halves cover `gamma t`),
  `subdivide_disjoint`, and `subdivide_none_iff` (`None` iff unbounded or at most one member).
  `ival-verified/rocq/Extract.v:101-104` `ival-verified/rocq/IvalExtended.v:1336-1339`
  `ival-verified/rocq/IvalExtended.v:1364-1367` `ival-verified/rocq/IvalExtended.v:1382-1384`
- [C65] `reduce_sign`: `reduce_sign_wf`, `reduce_sign_exact` (exact: membership in the result iff member of
  `t` with `x < 0` for `b = true`, `0 <= x` for `b = false`), `reduce_sign_sound` and `reduce_sign_subset`.
  `ival-verified/rocq/Extract.v:106-109` `ival-verified/rocq/IvalReduce.v:55-61`
  `ival-verified/rocq/IvalReduce.v:118-134`
- [C66] `reduce_bit`: `reduce_bit_wf`; `reduce_bit_sound` is an over-approximation under the premise
  `Z.testbit x i = b`; `reduce_bit_subset` states only that the result is included in `t`.
  `ival-verified/rocq/Extract.v:110-112` `ival-verified/rocq/IvalReduce.v:361-368`
  `ival-verified/rocq/IvalReduce.v:473-476`
- [C67] Input-restricting premises: `yv <> 0` (div, ediv, c_rem); `f <> 0` (scale_div, scale_div_under,
  scale_rem); `1 <= size` (cast, bitwise_unsigned_not); `0 <= y` (shifts); `0 <= start <= stop`
  (extract_bits); `0 < m` (make); `Z.testbit x i = b` (reduce_bit). `ival-verified/rocq/IvalArith.v:960`
  `ival-verified/rocq/IvalExtended.v:892` `ival-verified/rocq/IvalArith.v:1335`
  `ival-verified/rocq/IvalBitwise.v:1404` `ival-verified/rocq/IvalBitwise.v:1796`
  `ival-verified/rocq/IvalSpec.v:468` `ival-verified/rocq/IvalReduce.v:364`
- [C68] No statement depends on a section assumption: a search of the `.v` files for `Section`,
  `Hypothesis`, `Variable`, `Context`, `Axiom`, `Parameter` and `Admitted` found no declaration (the only
  hit is the word "Axiom" in the comment of Extract.v), and Extract.v issues `Print Assumptions` on each
  audited statement (this digest did not run them). `ival-verified/rocq/Extract.v:9-197`
  `ival-verified/rocq/ExtractDiff.v:1-6`
- [C69] The one property of another component taken as a premise is `op_four_corners op` in
  `div_generic_sound`; `div_sound` and `ediv_sound` discharge it with `quot_four_corners` and
  `ediv_eucl_four_corners`. `ival-verified/rocq/IvalArith.v:800-805` `ival-verified/rocq/IvalArith.v:844-848`
  `ival-verified/rocq/IvalArith.v:958-964` `ival-verified/rocq/IvalArith.v:1024-1030`
- [C70] The CompCert bridge statements add premises that exclude C undefined or wrapping cases: no signed
  overflow for the `*_no_overflow_sound` forms, `~ (x = min_signed /\ y = -1)` for `divs`/`mods`, and a
  shift count below the word size. `ival-verified/rocq/IvalCompCertBridge.v:691-694`
  `ival-verified/rocq/IvalCompCertBridge.v:760-764` `ival-verified/rocq/IvalCompCertBridge.v:1096-1100`
- [C71] `compcert_int_backward_mult_unsigned_sound` assumes the unsigned product does not wrap
  (`Int.unsigned l * Int.unsigned r <= Int.max_unsigned`) and the signed form assumes no signed overflow,
  so neither covers a wrapped product. `ival-verified/rocq/IvalCompCertBridge.v:899-903`
  `ival-verified/rocq/IvalCompCertBridge.v:916-920`
- [C72] `c99_int64_bitwise_shift_sound` puts the premise `0 <= Int64.unsigned y < 64` on the whole
  conjunction, including its `not`/`and`/`or`/`xor` conjuncts that do not involve a shift.
  `ival-verified/rocq/IvalCompCertBridge.v:1318-1329`
- [C73] The bridge's unsigned left-shift statements conclude about `cast 32 false r` (resp. `cast 64 false r`)
  of the `shift_left` result, so the wrap to the word is a separate `cast` step the caller applies.
  `ival-verified/rocq/IvalCompCertBridge.v:1096-1100` `ival-verified/rocq/IvalCompCertBridge.v:1326-1327`

## 5. Fidelity to upstream

- [C74] Transcriptions (same formulas, `mk_itv` for upstream's checked `make`): `join`, `neg`,
  `add_singleton_int`, `add_under`, `mul` with `ext_mul`/`ext_min`/`ext_max`/`ext_proj` (the
  `Ninf | Pinf` case of `ext_mul` written out).
  `ival-verified/rocq/IvalLattice.v:89-94` `ival-verified/rocq/IvalArith.v:7-12`
  `ival-verified/rocq/IvalArith.v:192-197` `ival-verified/rocq/IvalArith.v:398-449`
  `ival-verified/rocq/IvalArith.v:554-567` `ival-verified/rocq/IvalExtended.v:427-435`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:202-207`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:464-469`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:486-508`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:524-550`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:662-684`
- [C75] Transcriptions of the predicates and helpers `mem`, `rem_is_included`, `is_included`,
  `min_is_lower`, `max_is_greater`, `min_min`, `max_max`, `cardinal`, `cardinal_zero_or_one`,
  `make_or_bottom` (Rocq drops upstream's `check` inside `make`).
  `ival-verified/rocq/IvalSpec.v:142-166` `ival-verified/rocq/IvalSpec.v:366-392`
  `ival-verified/rocq/IvalExtended.v:93-103`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:128-200`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:378-381`
- [C76] `round_up_to_r` and `round_down_to_r` have the arithmetic shape of upstream's
  (`(m - r - 1)` rounded down to a multiple of `modu`, plus `r + modu`), with `Z.div` where upstream uses
  `ediv`. `ival-verified/rocq/IvalSpec.v:183-187` `upstream:src/lib/zarith/z.ml:55-62`
- [C77] `div_range` and `div_generic` are transcriptions (with `bottom_join` for
  `Lattice_bounds.Bottom.join join`); Rocq `div` instantiates the operator with `Z.quot` where upstream `div`
  uses `Z.div` of the Frama-C `Z` module (which includes `Fc_internal_z`, not read here), and `ediv` uses
  `ediv_eucl` where upstream uses `Z.ediv`. `ival-verified/rocq/IvalArith.v:755-798`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:688-730` `upstream:src/lib/zarith/z.ml:9`
- [C78] The `div_range_sound` premise (divisor bounds of one non-zero sign) matches the upstream comment
  that `div_range` is sound only in that case. `ival-verified/rocq/IvalArith.v:816-821`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:686-687`
- [C79] `narrow` is a paraphrase of `meet`: Bezout coefficients come from the recursive `euclid_ext` instead of
  the imperative loop, and the remainder is reduced modulo `Z.lcm`; both then round the bounds with
  `compute_first_common`/`compute_last_common` and call `make_or_bottom`.
  `ival-verified/rocq/IvalLattice.v:17-32` `ival-verified/rocq/IvalLattice.v:187-213`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:223-314`
- [C80] `abs` is a paraphrase: the same three cases (min >= 0, max <= 0, otherwise modulus
  `gcd modu (rem + rem)` with the lower bound 0 rounded up to the new congruence) restructured as nested
  matches, with `round_up_to_r`/`round_down_to_r` written in place of `build_interval`.
  `ival-verified/rocq/IvalArith.v:50-80` `upstream:src/kernel/services/abstract_interp/int_interval.ml:510-522`
- [C81] `add` is a paraphrase: upstream rounds the summed bounds with `round_up_to_r`/`round_down_to_r`,
  Rocq uses the plain sums; `add_wf` shows the sums are already congruent for wf inputs.
  `ival-verified/rocq/IvalArith.v:236-241` `ival-verified/rocq/IvalArith.v:261-277`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:471-484`
- [C82] `scale` adds a case `f = 0` returning `inject_singleton 0`; upstream `Int_interval.scale` has no such
  case, while `Int_val.scale` returns `zero` for `f = 0`, and the harness reproduces that guard.
  `ival-verified/rocq/IvalArith.v:312-327`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:552-564`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:424-426` `ival-verified/diff/diff_probe.ml:212-214`
- [C83] `scale_div`/`scale_div_under` paraphrase `scale_div_common`: the condition is factored into
  `scale_div_exact_cond` using `all_negatives`/`all_positives` where upstream writes
  `max_is_greater (Some 0) t.max` and `min_is_lower (Some 0) t.min`; the division for `pos = false` is
  `Z.quot` (`div_op`) where upstream writes `Z.div`; for `f = 0` Rocq returns `top` (resp. `Bottom`) where
  upstream asserts `f <> 0`. `ival-verified/rocq/IvalExtended.v:536-582`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:566-605`
- [C84] `scale_rem` is a transcription except the `f = 0` case returning `top` (upstream asserts `f <> 0`)
  and the monotonicity test, which divides with `div_op` (`Z.quot` for `pos = false`) where upstream
  writes `Z.div`.
  `ival-verified/rocq/IvalExtended.v:1031-1056`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:607-635`
- [C85] `cast` is a paraphrase: the high-bits test is `Z.div (x + mask) factor` (resp. `Z.div x factor`)
  where upstream masks with `Z.logand ... (Z.neg factor)`; Rocq adds a `size <= 0` case returning `top`,
  and computes `factor` with `Z.pow 2 size` where upstream uses `Z.two_power size`, which raises
  `Z.Overflow` above `pow_exponent_limit` (candidate, not recorded, for very large sizes).
  `ival-verified/rocq/IvalArith.v:1220-1245`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:735-773` `upstream:src/lib/zarith/z.ml:33-40`
- [C86] The concrete cast `z_cast` is defined with `Z.modulo` and offsets, while upstream `Z.cast` is
  defined with `logand`/`logor`/`lognot`; no statement relates the two definitions.
  `ival-verified/rocq/IvalSpec.v:108-114` `upstream:src/lib/zarith/z.ml:168-178`
- [C87] `reduce_bit` is a transcription of upstream `reduce_bit` (same `power`, `mask` and bound formulas)
  with two additions: a test `i < 0` that returns `Bottom` for `b = true` and `t` for `b = false`, and the
  bit test `z_testbit`, proved equal to `Z.testbit`. Candidate (not recorded): Rocq computes `power` and
  `mask` with `Z.shiftl 1 i` on an unbounded `Z`, while upstream takes `i : int` and uses
  `Z.two_power_of_int`, which raises `Z.Overflow` above `pow_exponent_limit`; the two differ for such `i`.
  `ival-verified/rocq/IvalReduce.v:175-176` `upstream:src/kernel/services/abstract_interp/int_interval.ml:802-803`
  `upstream:src/kernel/services/abstract_interp/int_interval.mli:91` `upstream:src/lib/zarith/z.ml:33-37`
  `reduce_sign` is a different body: it has no
  `all_positives`/`all_negatives` fast paths and keeps a bound already on the retained side (a negative
  `max` for `b = true`, a non-negative `min` for `b = false`) where upstream replaces it by the rounded
  `-1` (resp. `0`); its meaning of `b` matches the `Set` branch of `Int_val.reduce_sign` (`On` keeps
  `x < 0`). `ival-verified/rocq/IvalReduce.v:145-203` `ival-verified/rocq/IvalReduce.v:17-35`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:784-824`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:790-801`
- [C88] `backward_mult_pos_left`, `backward_mult_neg_left` and the `Infty` helpers are transcriptions, and
  `backward_mult_int_left` transcribes the upstream case analysis with the `Some a, max` and `min, Some b`
  patterns split by whether the other bound is finite, except the case where `right` straddles 0: there
  Rocq passes `-1` to `backward_mult_neg_left` where upstream passes `Z.one` (recorded, see C98).
  `ival-verified/rocq/IvalBackward.v:329-406` `ival-verified/rocq/IvalBackward.v:383`
  `ival-verified/rocq/IvalBackward.v:394` `ival-verified/rocq/IvalBackward.v:405`
  `upstream:src/kernel/services/abstract_interp/ival.ml:587-645`
- [C89] `forward_le`/`forward_lt` paraphrase `forward_le_int`/`forward_lt_int`: `True` needs finite
  `t1.(max)` and `t2.(min)`, `False` needs finite `t1.(min)` and `t2.(max)`, as with
  `compare_max_min`/`compare_min_max` returning 1/-1 on `None`.
  `ival-verified/rocq/IvalBackward.v:14-44` `upstream:src/kernel/services/abstract_interp/int_val.ml:525-545`
- [C90] `backward_comp_left` is a transcription of `Int_val.backward_comp_left` (narrow against a half-line,
  `pred`/`succ` for strict relations, `narrow l r` for equality, `diff_if_one` for disequality).
  `ival-verified/rocq/IvalBackward.v:179-187` `upstream:src/kernel/services/abstract_interp/int_val.ml:561-573`
- [C91] `diff_if_one` is a paraphrase restricted to intervals: the removed value must be a singleton `itv`
  (`min = max`) where upstream requires a `Set` of cardinal 1, and the upstream branch that enumerates a
  small interval into a `Set` is absent. `ival-verified/rocq/IvalBackward.v:150-177`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:273-298`
- [C92] `bitwise_signed_not` (`add_singleton_int (-1) (neg t)`) and `bitwise_unsigned_not`
  (`cast size false` of it) follow the `Itv` branch of `Int_val` (`add (neg v) minus_one`, then
  `cast_int_to_int ~signed:false`). `ival-verified/rocq/IvalBitwise.v:372-395`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:1000-1007`
- [C93] `bitwise_and` and `bitwise_xor` are a different algorithm: singleton and `0`/`-1` shortcuts, a
  sign-quadrant split (`eval_quads`) of per-quadrant range formulas, then a congruence modulo a power of two
  (`pow2_factor`, `refine_with_mod`); upstream computes per-bit with the `On/Off/Both` bit lattice
  (`compute_modulo`, `compute_small_set`, `compute_bound`). `ival-verified/rocq/IvalBitwise.v:433-441`
  `ival-verified/rocq/IvalBitwise.v:668-680` `ival-verified/rocq/IvalBitwise.v:845-869`
  `ival-verified/rocq/IvalBitwise.v:1161-1185` `upstream:src/kernel/services/abstract_interp/int_val.ml:654`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:830-995`
- [C94] `bitwise_or` is defined by De Morgan from `bitwise_and` and `bitwise_signed_not`; upstream has a
  separate `Or` instance of the bit-lattice functor. `ival-verified/rocq/IvalBitwise.v:976-977`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:725`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:993-995`
- [C95] `shift_left`/`shift_right` are a different algorithm: after narrowing the count to `[0..+oo]`, Rocq
  uses `shift_cap = 1024`, `scale` for a single count, `mul` by `[2^ymin..2^ymax], 0 % 2^ymin`, and direct
  `Z.shiftr` bounds for right shifts; upstream `shift_aux` builds the factor interval and calls `mul` or
  `ediv`, falling back to sign information on `Z.Overflow`. `ival-verified/rocq/IvalBitwise.v:17`
  `ival-verified/rocq/IvalBitwise.v:1296-1333` `ival-verified/rocq/IvalBitwise.v:1474-1515`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:499-521`
- [C96] `extract_bits` is a different algorithm: Rocq applies `shift_right` by `start` then `cast width false`
  (or a sign-based range when the width exceeds `shift_cap`); upstream applies
  `scale_div ~pos:true (2^start)` then `scale_rem ~pos:true (2^(length start stop))`, with `top` on
  `Z.Overflow`. `ival-verified/rocq/IvalBitwise.v:1755-1773`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:637-644`
- [C97] `make` follows no single upstream function: it returns `Bottom` for `m <= 0`, reduces `r` modulo `m`,
  rounds both bounds and returns `Bottom` when they cross, whereas upstream `make` checks and fails
  (or, exported, builds the record unchecked) and `Int_val.inject_interval` asserts `0 <= r < modu` before
  rounding. `ival-verified/rocq/IvalSpec.v:373-379`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:108-110`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:91-99`
- [C98] Recorded negative witnesses, each refuting a Rocq transcription `buggy_*` of the upstream code:
  `refute_buggy_complement_under` (unclamped bounds), `refute_buggy_c_rem` (test of `max2 = 0` only),
  `refute_buggy_backward_mult_int_left` (`1` in place of `-1`), `refute_buggy_reduce_sign`,
  `refute_buggy_reduce_sign_neg_false`, `refute_buggy_reduce_sign_zero_false`,
  `refute_buggy_reduce_sign_expands`, `refute_buggy_link` (no gap check), `refute_buggy_subdivide`
  (no `min < max` test). `ival-verified/rocq/NegativeWitnesses.v:45-187`
  `ival-verified/rocq/NegativeWitnesses.v:204-340`
- [C99] The `buggy_*` definitions follow the upstream text read, with `mk_itv`, `min_min`/`max_max` and the
  rounding helpers in place of `make` and `build_interval`: `complement_under`, `c_rem` (`Z.is_zero max2`),
  `backward_mult_int_left` (`backward_mult_neg_left min Z.one result`), `reduce_sign` (fast paths on
  `all_positives`/`all_negatives`), `link`, `subdivide`.
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:209-219`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:387-402`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:637-660`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:775-798`
  `upstream:src/kernel/services/abstract_interp/ival.ml:643-645`
- [C100] The negative witnesses are statements about the Rocq `buggy_*` definitions only; no statement ties a
  `buggy_*` definition to the OCaml text, and `refute_buggy_subdivide` refutes a well-formedness property
  (`wf_subdivide_spec`), not a concretisation property. `ival-verified/rocq/NegativeWitnesses.v:310-340`
- [C101] Upstream documents `link` as an under-approximation of union, which is the property
  `sound_link`/`link_sound` states. `upstream:src/kernel/services/abstract_interp/eva_lattice_type.ml:30-31`
  `ival-verified/rocq/NegativeWitnesses.v:277-284`
- [C102] Candidate (reach): the witnesses use small `itv` values (a singleton for `subdivide`, `[-5..0]` for
  `c_rem`, `[1..10]` for `reduce_sign`), while `Int_val.make` and `inject_itv` turn a value of at most
  `small_cardinal` elements into a `Set`, and `Int_val.c_rem` with a `Set` divisor does not call
  `Int_interval.c_rem`; whether such inputs reach the `Int_interval` functions depends on `small_cardinal`,
  not read here. `ival-verified/rocq/NegativeWitnesses.v:109-110` `ival-verified/rocq/NegativeWitnesses.v:222`
  `ival-verified/rocq/NegativeWitnesses.v:333`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:74-85`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:113-121`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:484-494`
- [C103] Candidate (not recorded): upstream `forward_eq_int` answers `Unknown` when `intersects i2 i2` holds
  (the second operand with itself), while Rocq `forward_eq` answers `False` whenever `narrow t1 t2` is
  `Bottom`; the `buggy_*` definitions of the stage cover other functions only.
  `upstream:src/kernel/services/abstract_interp/int_val.ml:547-550` `ival-verified/rocq/IvalBackward.v:46-60`
  `ival-verified/rocq/NegativeWitnesses.v:45` `ival-verified/rocq/NegativeWitnesses.v:80`
  `ival-verified/rocq/NegativeWitnesses.v:124` `ival-verified/rocq/NegativeWitnesses.v:204`
  `ival-verified/rocq/NegativeWitnesses.v:286` `ival-verified/rocq/NegativeWitnesses.v:317`
- [C104] Candidate (not recorded): Rocq `widen` compares `t1.(min)` with `min_min t1.(min) t2.(min)` and
  widens from that minimum, while upstream compares `t1.min` with `t2.min` and widens from `t2.min` (and
  symmetrically for `max`); the two choices coincide when `t2.min <= t1.min` with `None` read as minus
  infinity, and differ for example when `t1.min = None` and `t2.min = Some _`. The interface describes
  `widen` as an over-approximation of `join t1 t2`. `ival-verified/rocq/IvalLattice.v:476-500`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:344-363`
  `upstream:src/kernel/services/abstract_interp/int_interval.mli:24-27`
- [C105] Candidate (not recorded): `Int_val.widen` returns `t2` when `t1` has at most one element, a shortcut
  absent from Rocq `widen`; the harness calls `Int_interval.widen` with no `~size`, so its thresholds are
  the hints alone. `upstream:src/kernel/services/abstract_interp/int_val.ml:365-372`
  `ival-verified/rocq/IvalLattice.v:472` `ival-verified/diff/diff_probe.ml:202-204`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:318-330`
- [C106] Candidate (not recorded): the shifts switch to a coarse result once the least shift count exceeds
  `shift_cap = 1024` (sign-only for `shift_left`, bounds shifted by `shift_cap` for `shift_right`), while
  upstream's sign-only fallback is on `Z.Overflow`, which `two_power_of_int` raises above
  `pow_exponent_limit` (99999 by default); shift counts in between give different precision.
  `ival-verified/rocq/IvalBitwise.v:17` `ival-verified/rocq/IvalBitwise.v:1305-1317`
  `ival-verified/rocq/IvalBitwise.v:1492-1495`
  `upstream:src/lib/zarith/z.ml:24-40` `upstream:src/kernel/services/abstract_interp/int_val.ml:510-515`
- [C107] Candidate (not recorded): `subdivide` returns `None` on an unbounded interval where upstream raises
  `Can_not_subdiv`, and `wf_bool` returns `false` on `min > max` where upstream `check` accepts it.
  Upstream `intersects` also answers `true` at once when its two arguments are physically equal
  (`v1 == v2`), a shortcut Rocq `intersects` lacks; the two can differ only on a value with no member.
  `ival-verified/rocq/IvalExtended.v:1297-1310`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:775-782` `ival-verified/rocq/IvalExtended.v:32-35`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:102-106`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:366-367` `ival-verified/rocq/IvalExtended.v:282-286`
- [C108] Candidate (harness): the harness's `make` returns `Bottom` when `rem` is outside `[0, modu)`, while
  Rocq `make` reduces `r` modulo `m` and may return a `Value`, so the two are compared only on in-range
  remainders. `ival-verified/diff/diff_probe.ml:188-195` `ival-verified/rocq/IvalSpec.v:373-376`

## 6. Limits of what is proved

- [C109] A caller must establish `wf` of every `itv` it passes; values coming from OCaml are not covered by
  any statement, and upstream's exported `make` and `check` do not enforce clause 5 of `wf`.
  `ival-verified/rocq/IvalSpec.v:45-50`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:102-106`
  `upstream:src/kernel/services/abstract_interp/int_interval.ml:826-828`
- [C110] A caller must also establish the input premises listed in C67 to use a soundness statement. For
  a factor `f = 0`, `size <= 0` or `start > stop` the functions return a value (`top` or `Bottom`) to which
  no soundness statement applies; `scale_div_wf`, `scale_rem_wf` and `extract_bits_wf` still give `wf` there,
  as they have no premise on `f`, `start` or `stop`. The divisor premise `yv <> 0` is on the concrete divisor
  only: `div_sound`, `ediv_sound` and `c_rem_sound` still cover the non-zero members of a divisor interval
  that contains 0. `ival-verified/rocq/IvalArith.v:1221` `ival-verified/rocq/IvalExtended.v:556`
  `ival-verified/rocq/IvalExtended.v:572` `ival-verified/rocq/IvalBitwise.v:1756`
  `ival-verified/rocq/IvalExtended.v:844-845` `ival-verified/rocq/IvalExtended.v:1126-1127`
  `ival-verified/rocq/IvalBitwise.v:1775-1776` `ival-verified/rocq/IvalArith.v:958-961`
- [C111] The `Extract Inductive` directives of `Extract.v` (duplicated verbatim in `ExtractDiff.v`) map
  `positive`, `Z` and `N` to `Zarith_shim.z`, `nat` to OCaml `int`, and `comparison` to `int`; both files
  also import `ExtrOcamlBasic` (not read here). No directive of `Extract.v` or `ExtractDiff.v` names `itv`,
  `or_bottom`, `relation` or `truth` (the latter two appear in `ExtractDiff.v`'s output only), so the
  extracted files declare their own types for them, which an adapter must convert to and from the upstream
  types. `ival-verified/rocq/Extract.v:2` `ival-verified/rocq/Extract.v:204-224`
  `ival-verified/rocq/ExtractDiff.v:9` `ival-verified/rocq/ExtractDiff.v:21-41`
- [C112] `Z` arithmetic, division, remainder, gcd/lcm, power, bit operations and comparisons are realised by
  inlined `Zarith_shim` functions, among them `Z.div` as `z_fdiv`, `Z.modulo` as `z_fmod`, `Z.quot` as
  `z_quot` and `Z.rem` as `z_rem`. `ival-verified/rocq/Extract.v:226-253`
  `ival-verified/rocq/ExtractDiff.v:43-70`
- [C113] `ediv_eucl` and `erem_eucl` are realised as `Zarith_shim.z_ediv` and `z_erem`, so the extracted code
  does not run the Rocq bodies; agreement with them, including the divisor-zero case where the Rocq
  definitions return `0` and `a`, is not established by any statement in the `.v` files.
  `ival-verified/rocq/Extract.v:254-255` `ival-verified/rocq/ExtractDiff.v:71-72`
  `ival-verified/rocq/IvalSpec.v:64-72`
- [C114] Stdlib helpers on `positive`, `N` and `Z` are realised by OCaml expressions over the shim, for
  example `Pos.sub` as `max 1 (a - b)`, `N.sub` as `max 0 (a - b)` and `Z.of_N` as the identity; no
  statement in the `.v` files relates these expressions to the Rocq definitions.
  `ival-verified/rocq/Extract.v:260-301` `ival-verified/rocq/ExtractDiff.v:77-118`
- [C115] The extracted functions apply `Z.modulo`/`Z.div` to `t.(modu)` (for example `mem`, `round_up_to_r`);
  on a non-wf record with `modu = 0` the behaviour is that of `z_fmod`/`z_fdiv`, which no statement covers.
  `ival-verified/rocq/IvalSpec.v:381-384` `ival-verified/rocq/IvalSpec.v:183-184`
  `ival-verified/rocq/Extract.v:240-241` `ival-verified/rocq/ExtractDiff.v:57-58`
- [C116] Absent statement: `join` is introduced as the least upper bound, but only `join_sound`
  (over-approximation) is stated; no minimality statement. `ival-verified/rocq/IvalLattice.v:87`
  `ival-verified/rocq/IvalLattice.v:148-150`
- [C117] Absent statements: no termination or stabilisation statement for `widen`, no completeness statement
  for `is_included` (a `false` answer), and no statement that `forward_comp` answers `Unknown` only when
  both outcomes are possible. `ival-verified/rocq/IvalLattice.v:585-587` `ival-verified/rocq/IvalSpec.v:515-518`
  `ival-verified/rocq/IvalBackward.v:127-131`
- [C118] Absent statements: nothing states when `complement_under` or `add_under` return `Bottom`, and
  `link` returns `t1` unchanged when its conditions fail, so their under-approximation statements hold also
  of results smaller than the exact sets. For `scale_div_under`, `scale_div_under_exact` and
  `scale_div_under_complete` now rule out `Bottom` whenever `f <> 0` and
  `scale_div_exact_cond pos f t = true`, leaving only the `scale_div_exact_cond = false` case unconstrained.
  `ival-verified/rocq/IvalArith.v:1191-1194` `ival-verified/rocq/IvalExtended.v:315-326`
  `ival-verified/rocq/IvalExtended.v:427-435` `ival-verified/rocq/IvalExtended.v:571-582`
  `ival-verified/rocq/IvalExtended.v:998-1022`
- [C119] Absent statement: `reduce_bit_subset` states inclusion in `t` but not that the result excludes
  values whose bit `i` differs from `b`. `ival-verified/rocq/IvalReduce.v:473-476`
- [C120] No statement relates any Rocq function to the upstream OCaml text; fidelity rests on reading and on
  the differential harness, which links the 46-operation `ival_diff_rocq.ml` (`ExtractDiff.v`; Frama-C links
  the 34-operation `ival_core_rocq.ml` of `Extract.v`). Its `FC` module binds 32 operations (`top` through
  `extract_bits`) and has no binding for `diff_if_one`, `wf_bool` (called only in `run_conversion_round_trips`),
  `make_or_bottom`, `cardinal`, `cardinal_zero_or_one`, `intersects`, `link`, `add_under`, `scale_div`,
  `scale_div_under`, `scale_rem`, `subdivide`, `reduce_sign` or `reduce_bit`.
  `ival-verified/diff/diff_probe.ml:184-256` `ival-verified/diff/diff_probe.ml:2002-2046`
  `ival-verified/rocq/Extract.v:303-342` `ival-verified/rocq/ExtractDiff.v:120-166`
- [C121] The harness calls upstream `extract_bits` with `~size:64` (the Rocq `extract_bits` has no size
  argument) and converts singleton `Ival` results to `rem = 0`, `modu = 1`, so these normalisations sit
  between the extracted code and upstream in the comparisons that go through `of_fc_ival`.
  `ival-verified/diff/diff_probe.ml:158-169` `ival-verified/diff/diff_probe.ml:254-255`
  `ival-verified/rocq/ExtractDiff.v:153` `ival-verified/rocq/IvalBitwise.v:1755`
- [C122] Premises that the proof text does not mention after introducing them: `wf t` in
  `complement_under_sound` (introduced as `_`), `wf r` in `diff_if_one_sound` (introduced as `_`),
  `Hwf1`/`Hwf2` in `c_rem_sound`, and `0 <= i < 32` in `compcert_int_reduce_bit_unsigned_sound`.
  `ival-verified/rocq/IvalArith.v:1196` `ival-verified/rocq/IvalBackward.v:253`
  `ival-verified/rocq/IvalArith.v:1123-1154` `ival-verified/rocq/IvalCompCertBridge.v:1657-1668`
