# Specification digest: `cvalue-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/cvalue-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `cvalue-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The abstract scalar `ival` has four constructors: `ISet` (a list of integers), `IFloat32` and
  `IFloat64` (float intervals of the Fval stage at precision/emax 24/128 and 53/1024) and `ITop` (an
  `IvalSpec.itv` congruence interval of the Ival stage). Upstream `Ival.t` has three constructors,
  `Bottom`, `Int of Int_val.t` and `Float of Fval.t`, and `Int_val.t` is `Set of Int_set.t | Itv of
  Int_interval.t`; the Rocq type merges the two upstream levels into one and splits floats by format.
  `cvalue-verified/rocq/CvalTypes.v:176-180` `upstream:src/kernel/services/abstract_interp/ival.ml:38-41`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:20-22`
- [C2] There is no bottom constructor: the comment above `ival` names `ISet []` the canonical bottom, and
  `iv_bottom` is defined as `ISet []`. `cvalue-verified/rocq/CvalTypes.v:171-172`
  `cvalue-verified/rocq/IvalUnified.v:112`
- [C3] An `int_set` is `list Z`; the small-cardinal bound is a parameter `sc` of well-formedness and of
  most operations, `default_small_cardinal` is 8, and the API of `CvalApi.v` fixes `sc_default` to it.
  `cvalue-verified/rocq/CvalTypes.v:161-163` `cvalue-verified/rocq/CvalApi.v:18`
- [C4] The operations of `CvalApiExt.v` take `sc` as an argument instead of fixing it (for example
  `api_iv_join_v2 (sc : Z)` and `api_cv_backward_comp_int_left_v2 (sc : Z)`).
  `cvalue-verified/rocq/CvalApiExt.v:19-20` `cvalue-verified/rocq/CvalApiExt.v:159-160`
- [C5] A Cvalue.V value `cval` is `CVTop (bs : base_set) (org : origin)` or `CVMap (m : list (base_id *
  ival))`; `base_id` and `origin` are `Z`, `base_null` is 0, and `base_set` is `BSTop | BSFin (list
  base_id)`. Upstream `Cvalue.V` includes `Addresses.Bytes`, whose lattice is
  `Map_lattice.Make_MapSet_Lattice` over `Base.Base`, `Base.SetLattice` and `Ival`.
  `cvalue-verified/rocq/CvalTypes.v:233-239` `cvalue-verified/rocq/CvalTypes.v:256-260`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:47-49`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:59-61`
- [C6] Concrete values are `cval_conc` (`CCInt`, `CCFloat32`, `CCFloat64`, `CCPtr b ofs`, `CCGarbled bs`)
  for `cval`, and `cscalar` (`CSInt`, `CSFloat32`, `CSFloat64`) for `ival`.
  `cvalue-verified/rocq/CvalTypes.v:202-205` `cvalue-verified/rocq/CvalTypes.v:285-290`
- [C7] In `CvalTypes.v`, base validity appears only as `base_env := base_id -> TrOffset.base_validity`; among the
  definitions of `CvalApi.v`, only `api_assume_comparable` takes a `base_env`.
  `cvalue-verified/rocq/CvalTypes.v:235` `cvalue-verified/rocq/CvalApi.v:179-181`
- [C8] Upstream relies on physical sharing of small integers and of top (`small_nums`, `is_bottom = (==)
  bottom`, `is_zero = (==) zero`); the Rocq predicates `iv_is_bottom` and `iv_is_zero` are structural
  matches on `ISet []`, `ISet [0]` and an `ITop` with bounds 0..0.
  `upstream:src/kernel/services/abstract_interp/ival.ml:33-36`
  `upstream:src/kernel/services/abstract_interp/ival.ml:117-118`
  `cvalue-verified/rocq/IvalUnified.v:143-158`
- [C9] Upstream widening hints for `Ival.widen` are a pair of an integer set and a float set, with an
  optional size; `IvalUnified.iv_widen` takes a `list Z` of hints and widens float intervals with the
  empty hint list. `upstream:src/kernel/services/abstract_interp/ival.ml:81`
  `upstream:src/kernel/services/abstract_interp/ival.ml:286`
  `cvalue-verified/rocq/IvalUnified.v:778` `cvalue-verified/rocq/IvalUnified.v:791-794`
- [C10] The extracted surface is one `Extraction "cvalue_core_rocq.ml"` command listing the `CvalApi`
  Ival group, the `CvalApi` Cvalue.V group, the `CvalApi` forward/backward group, and three `CvalApiExt`
  groups (Int_val, Ival, Cvalue.V extensions). `cvalue-verified/rocq/Extract.v:847-1018`
- [C11] The forward/backward group models functions of Eva's `cvalue_forward.ml` (`assume_non_zero`,
  `assume_not_nan`, `assume_pointer`, `assume_aligned`, `assume_bounded`, `rewrap_integer`,
  `forward_binop_int`, `forward_binop_float`, `forward_unop`, `reinterpret`, `forward_cast`) and
  `cvalue_backward.ml` (`backward_binop`, `backward_unop`, `backward_cast`), with the same names in
  `CvalApi.v`. `cvalue-verified/rocq/CvalApi.v:172-204`
  `upstream:plugins/eva/src/values/cvalue_forward.ml:213` `upstream:plugins/eva/src/values/cvalue_forward.ml:258`
  `upstream:plugins/eva/src/values/cvalue_forward.ml:414` `upstream:plugins/eva/src/values/cvalue_forward.ml:534`
  `upstream:plugins/eva/src/values/cvalue_backward.ml:245` `upstream:plugins/eva/src/values/cvalue_backward.ml:365`
- [C12] Two ival lattices coexist. `CvalLattice.v` does not import `IvalUnified` and defines its own
  `iv_is_included`, `iv_join`, `iv_narrow` and `iv_widen`, which `cv_join` and `cv_widen` use; the
  exported `api_iv_join` etc. use `IvalUnified`'s. On two `ISet`s, `CvalLattice.iv_join` keeps the union
  while its length is at most `sc` and otherwise joins plain range hulls (`int_set_to_itv`), while
  `IvalUnified.iv_join` applies `is_promote_or_set` to the union.
  `cvalue-verified/rocq/CvalLattice.v:3-5` `cvalue-verified/rocq/CvalLattice.v:44-58`
  `cvalue-verified/rocq/CvalLattice.v:934` `cvalue-verified/rocq/IvalUnified.v:510-521`
  `cvalue-verified/rocq/CvalApi.v:49`
- [C13] Two families of Cvalue.V operations are exported side by side: `CvalApi` operations (for
  example `api_cv_add_untyped`, `api_cv_cast_int_to_int`) and `CvalApiExt` "v2" operations of the same
  upstream functions (`api_cv_add_untyped_v2`, `api_cv_cast_int_to_int_v2`) with different definitions.
  `cvalue-verified/rocq/CvalApi.v:138` `cvalue-verified/rocq/CvalApi.v:141-142`
  `cvalue-verified/rocq/CvalApiExt.v:162-172`
- [C14] `Cvalue.V_Or_Uninitialized` (the uninitialized/escaping layer of `cvalue.ml`) has no counterpart
  among the extracted identifiers, all of which are `api_*` names of `CvalApi` and `CvalApiExt`.
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:667` `cvalue-verified/rocq/Extract.v:847-1018`

## 2. Concretisation

- [C15] `gamma_ival` relates an `ival` to a `cscalar`. `ISet s` with `CSInt z` holds iff `In z s`.
  `cvalue-verified/rocq/CvalTypes.v:207-209`
- [C16] `ISet s` with `CSFloat32 f` or `CSFloat64 f` holds iff `0` is in `s` and `f` is positive zero:
  an integer set containing 0 also stands for `+0.0`, never for `-0.0`.
  `cvalue-verified/rocq/CvalTypes.v:210-211`
- [C17] `IFloat32 fv` with `CSFloat32 f` is `FvalSpec.gamma fv f`, likewise for `IFloat64`; the
  catch-all branch makes every other pair `False`, so a float ival never stands for an integer and an
  `IFloat32` never stands for a binary64 value. `cvalue-verified/rocq/CvalTypes.v:212-213`
  `cvalue-verified/rocq/CvalTypes.v:217`
- [C18] `ITop iv` with `CSInt z` is `IvalSpec.gamma iv z`; with a float it requires `0` in `iv` and the
  float equal to `+0.0`. Hence `iv_top = ITop IvalSpec.top` contains every integer but, among floats, only
  `+0.0`; no `ISet` or `ITop` value stands for any float other than `+0.0`. `cvalue-verified/rocq/CvalTypes.v:214-216`
  `cvalue-verified/rocq/IvalUnified.v:118`
- [C19] `gamma_ival_int`, `gamma_ival_f32` and `gamma_ival_f64` are `gamma_ival` at `CSInt`,
  `CSFloat32` and `CSFloat64`. `cvalue-verified/rocq/CvalTypes.v:220-227`
- [C20] `gamma_cval (CVTop bs _)` holds of every `CCInt`, every `CCFloat32` and every `CCFloat64`
  whatever `bs` is: these three branches are `True`. `cvalue-verified/rocq/CvalTypes.v:294-298`
- [C21] `gamma_cval (CVTop bs _)` holds of `CCPtr b _` iff `0 < b` and `base_set_mem b bs`, and of
  `CCGarbled bs'` iff `base_set_subset bs' bs`; `base_set_mem b BSTop` is `0 < b`.
  `cvalue-verified/rocq/CvalTypes.v:247-254` `cvalue-verified/rocq/CvalTypes.v:299-300`
- [C22] `gamma_cval (CVMap m)` on `CCInt`, `CCFloat32`, `CCFloat64` looks up `base_null` in `m` and
  applies `gamma_ival` there; with no `base_null` entry these branches are `False`.
  `cvalue-verified/rocq/CvalTypes.v:302-318`
- [C23] `gamma_cval (CVMap m)` on `CCPtr b ofs` requires `0 < b` and an entry at `b` whose
  `gamma_ival` holds of `CSInt ofs`; on `CCGarbled` it is `False`. No `cval` stands for a `CCPtr` with
  base 0: the null pointer is only the integer `CCInt 0`. `cvalue-verified/rocq/CvalTypes.v:319-325`
  `cvalue-verified/rocq/CvalTypes.v:299`
- [C24] Bottom: `iv_bottom = ISet []` and `iv_bottom_sound` states that no scalar is in it; `cv_bottom =
  CVMap []` and `cv_bottom_sound` states that no concrete value is in it.
  `cvalue-verified/rocq/IvalUnified.v:112` `cvalue-verified/rocq/IvalUnified.v:223`
  `cvalue-verified/rocq/CvalSpec.v:961` `cvalue-verified/rocq/CvalSpec.v:1093`
- [C25] `cv_is_bottom` answers `true` only on `CVMap []`; a value `CVTop (BSFin []) org` is not bottom,
  and by the `CVTop` branches its concretisation holds every integer and float.
  `cvalue-verified/rocq/CvalSpec.v:988-992` `cvalue-verified/rocq/CvalTypes.v:294-298`
- [C26] Top: `cv_top = CVTop BSTop 0`; `cv_top_sound` states it contains every integer, float, pointer
  with positive base, and garbled mix with a well-formed base set. `cv_top_int` is `CVMap [(base_null,
  ITop IvalSpec.top)]`. `cvalue-verified/rocq/CvalSpec.v:963-965`
  `cvalue-verified/rocq/CvalSpec.v:1099-1105`
- [C27] `atruth_sound wf gamma P v res` reads: `TTrue` means every concretisation of `v` satisfies `P`;
  `TFalse` means none does; `TUnknown r` means `r` is well formed and keeps every concretisation of `v`
  that satisfies `P`. `cvalue-verified/rocq/CvalTypes.v:106-113`
- [C28] Forward comparisons return `ctruth`; their statements read `CTTrue` as "the relation holds for
  every pair of integer members", `CTFalse` as "for none", and give `CTUnknown` no content.
  `cvalue-verified/rocq/CvalPointerArith.v:997-1004` `cvalue-verified/rocq/IvalUnified.v:1322-1326`

## 3. Well-formedness

- [C29] `wf_int_set sc s` is `sorted_strict s` and `length s <= sc`.
  `cvalue-verified/rocq/CvalTypes.v:165-166`
- [C30] `wf_ival` is per constructor: `ISet s` needs `wf_int_set`, `IFloat32`/`IFloat64` need
  `FvalSpec.wf`, `ITop iv` needs `IvalSpec.wf`. No clause forces a small or singleton interval to be an
  `ISet`; `assume_pointer` itself builds `ITop (IvalSpec.inject_singleton 0)` as a result that
  `assume_pointer_sound` must show well formed. `cvalue-verified/rocq/CvalTypes.v:182-188`
  `cvalue-verified/rocq/CvalForwardBackward.v:774`
- [C31] `wf_base_set` puts no condition on `BSTop` and requires `BSFin l` to be strictly sorted with
  every member positive; `BSFin []` is well formed and `base_null` is never a member.
  `cvalue-verified/rocq/CvalTypes.v:241-245`
- [C32] Upstream documents the invariant that a `Top (s, _)` set contains NULL and at least one other
  base and that `Top ({Null}, _)` is replaced by `Top_int`; `wf_cval` has no such clause, and
  `cv_topify_with_origin` builds `CVTop (cv_map_bases m) org`, where `cv_map_bases` keeps only keys
  `> 0` (possibly none). `upstream:src/kernel/services/abstract_interp/addresses.ml:66-69`
  `cvalue-verified/rocq/CvalSpec.v:554-563` `cvalue-verified/rocq/CvalSpec.v:1047-1052`
- [C33] `wf_cval_entry sc (k, v)` has four clauses: `0 <= k`; `wf_ival sc v`; `v` is not `ISet []`
  (`ival_non_bottom`); and `0 < k` implies `v` is `ISet` or `ITop` (`ival_is_int_only`). Floats can
  therefore only sit at `base_null`. The non-bottom clause matches upstream's "no binding to
  `Ival.bottom`". `cvalue-verified/rocq/CvalTypes.v:271-275` `cvalue-verified/rocq/CvalTypes.v:190-200`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:70`
- [C34] `wf_cval sc` on `CVTop bs _` is `wf_base_set bs` (the origin is unconstrained); on `CVMap m` it
  is strict sorting of the keys and `wf_cval_entry` for every entry.
  `cvalue-verified/rocq/CvalTypes.v:277-283`
- [C35] Some well-formedness theorems need a bound on `sc`: `iv_bottom_wf` needs `0 <= sc`;
  `iv_zero_wf`, `cv_singleton_zero_wf` and `cv_inject_int_wf` need `1 <= sc`; `iv_narrow_wf` needs
  `0 <= sc`. `sc_default_nonneg` discharges `0 <= sc_default`.
  `cvalue-verified/rocq/IvalUnified.v:220` `cvalue-verified/rocq/IvalUnified.v:226`
  `cvalue-verified/rocq/CvalSpec.v:1127` `cvalue-verified/rocq/CvalSpec.v:1141`
  `cvalue-verified/rocq/IvalUnified.v:628-630` `cvalue-verified/rocq/CvalApi.v:20-21`
- [C36] Several preservation statements hold only on one branch of an optional result: `iv_join_wf` and
  `iv_widen_wf` assume `= Some v`, and `cv_backward_mult_int_left_wf` assumes `= CVVal (Some cv)`.
  `cvalue-verified/rocq/IvalUnified.v:523-525` `cvalue-verified/rocq/IvalUnified.v:798-800`
  `cvalue-verified/rocq/CvalPointerArith.v:1253-1256`
- [C37] Soundness statements about operations on abstract inputs mostly assume well-formed inputs;
  examples with no `wf` premise on their input are `iv_is_zero_sound`,
  `iv_cardinal_zero_or_one_sound_int`, `cv_is_bottom_sound`, `cv_contains_non_zero_sound_ptr`,
  `cv_cardinal_zero_or_one_sound_int` and `cv_anisotropic_cast_v2_sound_int`. `cvalue-verified/rocq/IvalUnified.v:345-346`
  `cvalue-verified/rocq/IvalUnified.v:379-381` `cvalue-verified/rocq/CvalSpec.v:1254-1255`
  `cvalue-verified/rocq/CvalSpec.v:1336-1337` `cvalue-verified/rocq/CvalSpec.v:1347-1351`
  `cvalue-verified/rocq/CvalExt.v:1917-1919`
- [C38] The `wf_cval` used by the `CvalApi` corollaries is `wf_cval sc_default`, taken as a hypothesis
  on every input; no theorem shows that a value built outside the extracted code satisfies it.
  `cvalue-verified/rocq/CvalApi.v:210-212` `cvalue-verified/rocq/CvalApi.v:226-231`

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C39] Every `api_*` name of `CvalApi.v` is an alias whose body applies one underlying definition, with
  `sc_default` applied where the definition takes `sc`; the audited statements are about the underlying
  definition (for example `api_iv_join` is `IvalUnified.iv_join sc_default`, audited as `iv_join_wf` and
  `iv_join_sound`). `cvalue-verified/rocq/CvalApi.v:18` `cvalue-verified/rocq/CvalApi.v:49`
  `cvalue-verified/rocq/Extract.v:86-87`
- [C40] `api_iv_bottom`: `iv_bottom_wf`, `iv_bottom_sound` (exact: empty concretisation).
  `api_iv_zero`, `api_iv_one`: `iv_zero_wf`/`iv_zero_sound_int` and the `iv_one` pair, exact on integers
  (`gamma_ival_int iv_zero z <-> z = 0`). `api_iv_top`: `iv_top_wf`, `iv_top_sound_int` (every integer).
  `cvalue-verified/rocq/Extract.v:61-68` `cvalue-verified/rocq/IvalUnified.v:229`
  `cvalue-verified/rocq/IvalUnified.v:241`
- [C41] `api_iv_inject_singleton`: `iv_inject_singleton_wf`/`_sound`, exact on integers (`x = z`).
  `api_iv_inject_set`: `iv_inject_set_wf`/`_sound`, over-approximation (`In z l` implies membership).
  `api_iv_inject_range`: `iv_inject_range_wf`/`_sound`, over-approximation under `bound_le`/`bound_ge`.
  `cvalue-verified/rocq/Extract.v:69-74` `cvalue-verified/rocq/IvalUnified.v:247-248`
  `cvalue-verified/rocq/IvalUnified.v:259-260` `cvalue-verified/rocq/IvalUnified.v:279-281`
- [C42] `api_iv_inject_interval`: `iv_inject_interval_wf`/`_sound`, over-approximation with premises
  `0 < m` and `z mod m = r mod m`. `cvalue-verified/rocq/Extract.v:75-76`
  `cvalue-verified/rocq/IvalUnified.v:303-308`
- [C43] `api_iv_inject_float32`, `api_iv_inject_float64`: only `iv_inject_float32_wf` and
  `iv_inject_float64_wf` are audited; shape well-formedness only.
  `cvalue-verified/rocq/Extract.v:77-78` `cvalue-verified/rocq/IvalUnified.v:137-141`
- [C44] `api_iv_is_bottom`: `iv_is_bottom_spec`, exact (`true` iff empty concretisation, under `wf`).
  `api_iv_is_zero`: `iv_is_zero_sound`, one direction on integers (`true` implies every integer member is
  0). `cvalue-verified/rocq/Extract.v:79-80` `cvalue-verified/rocq/IvalUnified.v:327-329`
  `cvalue-verified/rocq/IvalUnified.v:345-346`
- [C45] `api_iv_is_int` and `api_iv_is_float`: no `Print Assumptions` line names a statement about
  `iv_is_int` or `iv_is_float`; shape none. `cvalue-verified/rocq/CvalApi.v:41-42`
  `cvalue-verified/rocq/Extract.v:61-153`
- [C46] `api_iv_contains_zero`, `api_iv_contains_non_zero`: `iv_contains_zero_sound_int` and
  `iv_contains_non_zero_sound_int` (if 0, resp. some `z <> 0`, is an integer member, the answer is
  `true`); float members are not covered. `api_iv_cardinal_zero_or_one`:
  `iv_cardinal_zero_or_one_sound_int` (`true` implies two integer members are equal).
  `cvalue-verified/rocq/Extract.v:81-83` `cvalue-verified/rocq/IvalUnified.v:356-359`
  `cvalue-verified/rocq/IvalUnified.v:367-370` `cvalue-verified/rocq/IvalUnified.v:379-381`
- [C47] `api_iv_project_small_set`: `iv_project_small_set_sound`, exact on integers when the result is
  `Some s`. `cvalue-verified/rocq/Extract.v:84` `cvalue-verified/rocq/IvalUnified.v:395-397`
- [C48] `api_iv_is_included`: `iv_is_included_sound` covers only the answer `true` (inclusion of
  concretisations over all scalars); `false` carries no statement.
  `cvalue-verified/rocq/Extract.v:85` `cvalue-verified/rocq/IvalUnified.v:451-454`
- [C49] `api_iv_join`, `api_iv_widen`: `iv_join_wf`/`iv_join_sound` and `iv_widen_wf`/`iv_widen_sound`,
  over-approximation of the union, stated only when the result is `Some v`; the `None` result (mixed
  kinds) has no statement. `cvalue-verified/rocq/Extract.v:86-87` `cvalue-verified/rocq/Extract.v:90-91`
  `cvalue-verified/rocq/IvalUnified.v:542-545` `cvalue-verified/rocq/IvalUnified.v:825-828`
- [C50] `api_iv_narrow`: `iv_narrow_wf` (premise `0 <= sc`) and `iv_narrow_sound`, over-approximation
  of the intersection over all scalars. `cvalue-verified/rocq/Extract.v:88-89`
  `cvalue-verified/rocq/IvalUnified.v:664-667`
- [C51] `api_iv_add_int`, `api_iv_sub_int`, `api_iv_mul`, `api_iv_bitwise_and`, `api_iv_bitwise_or`,
  `api_iv_bitwise_xor`: a `_wf` and a `_sound` statement each, over-approximation on integers (members
  `x`, `y` give `x+y`, `x-y`, `x*y`, `land`, `lor`, `lxor` in the result). The six are instances of
  `iv_binop_int`. `cvalue-verified/rocq/Extract.v:92-97` `cvalue-verified/rocq/Extract.v:104-109`
  `cvalue-verified/rocq/IvalUnified.v:946-953` `cvalue-verified/rocq/IvalUnified.v:976-983`
- [C52] `api_iv_div`, `api_iv_c_rem`: `iv_div_sound` and `iv_c_rem_sound`, over-approximation on
  integers with premise `y <> 0`, for `Z.quot` and `Z.rem`. `cvalue-verified/rocq/Extract.v:98-101`
  `cvalue-verified/rocq/IvalUnified.v:1120-1123` `cvalue-verified/rocq/IvalUnified.v:1146-1149`
- [C53] `api_iv_cast_int_to_int`: `iv_cast_int_to_int_sound`, over-approximation on integers with
  premise `1 <= size`, for `IvalSpec.z_cast size signed`. `cvalue-verified/rocq/Extract.v:102-103`
  `cvalue-verified/rocq/IvalUnified.v:1173-1176`
- [C54] `api_iv_bitwise_not`: `iv_bitwise_not_signed_sound` (`Z.lnot x`) and
  `iv_bitwise_not_unsigned_sound` (premise `1 <= size`, `(lnot x) mod 2^size`).
  `cvalue-verified/rocq/Extract.v:110-112` `cvalue-verified/rocq/IvalUnified.v:1239-1242`
  `cvalue-verified/rocq/IvalUnified.v:1253-1256`
- [C55] `api_iv_shift_left`, `api_iv_shift_right`: `_wf` and `_sound` statements, over-approximation on
  integers with premise `0 <= y`. `cvalue-verified/rocq/Extract.v:113-116`
  `cvalue-verified/rocq/IvalUnified.v:1279-1282`
- [C56] `api_iv_forward_comp_int`: `iv_forward_comp_int_sound` (shape of [C28], integers only).
  `api_iv_backward_comp_int_left`: `iv_backward_comp_int_left_wf`/`_sound`, over-approximation (a member
  `x` related to some member `y` stays), premise `0 <= sc`. `cvalue-verified/rocq/Extract.v:117-119`
  `cvalue-verified/rocq/IvalUnified.v:1411-1414`
- [C57] `api_iv_backward_mult_int_left`: `iv_backward_mult_int_left_wf`/`_sound`: when `y` is in
  `right` and `x*y` in `result`, `CVBot` is excluded, `CVVal None` says nothing and `CVVal (Some v)`
  contains `x`. `cvalue-verified/rocq/Extract.v:120-121` `cvalue-verified/rocq/IvalUnified.v:1463-1470`
- [C58] `api_iv_reinterpret_as_float`: `_wf` and one soundness statement per format: an integer member
  `z` gives `flt32_of_bits (z_cast 32 false z)` (resp. 64) in the result.
  `cvalue-verified/rocq/Extract.v:136-138` `cvalue-verified/rocq/IvalUnified.v:2272-2274`
- [C59] `api_iv_reinterpret_as_int`: `_wf`, `_sound_f32`, `_sound_f64`, with premises `0 <= sc`,
  `1 <= size`, `0 <= b < f32_mod_bits` and `flt32_of_bits b = f` (the bit pattern is chosen by the
  caller of the statement among those decoding to `f`). `cvalue-verified/rocq/Extract.v:139-141`
  `cvalue-verified/rocq/IvalUnified.v:2626-2631`
- [C60] `api_iv_cast_float_to_int`: `_wf`, `_sound_f32`, `_sound_f64`: premises `0 < size`, truncation
  of `f` defined (`flt_trunc_to_Z ... = Some z`) and `z` within the target type's range; the result then
  contains `z`. `cvalue-verified/rocq/Extract.v:142-144` `cvalue-verified/rocq/IvalUnified.v:2716-2721`
- [C61] `api_iv_cast_int_to_float`: `_wf`, `_sound_f32`, `_sound_f64`, over-approximation for
  round-to-nearest-even only (`mode_NE`). `cvalue-verified/rocq/Extract.v:145-147`
  `cvalue-verified/rocq/IvalUnified.v:2781-2783`
- [C62] `api_iv_cast_float_to_int_inverse`, `api_iv_cast_int_to_float_inverse`: `_wf` and per-format
  `_sound` statements of shape "exists `res`, the function returns `Some res` and `res` contains the
  witness" (for a float truncating to a member `z`, resp. an integer whose `mode_NE` image is a member).
  `cvalue-verified/rocq/Extract.v:148-153` `cvalue-verified/rocq/IvalUnified.v:2954-2958`
  `cvalue-verified/rocq/IvalUnified.v:3250-3253`
- [C63] `api_cv_bottom`, `api_cv_top`, `api_cv_top_int`, `api_cv_singleton_zero`, `api_cv_inject_int`,
  `api_cv_inject_ival`, `api_cv_inject_float32`, `api_cv_inject_float64`, `api_cv_inject_ptr`: a `_wf`
  and a soundness statement each (`cv_inject_ival` has three: int, f32, f64; `cv_singleton_zero` has an
  int one only); `cv_inject_ptr_sound` has premise `0 < b` and states membership of
  `CCPtr b z` for an integer member `z` of the offset (over-approximation).
  `cvalue-verified/rocq/Extract.v:170-189` `cvalue-verified/rocq/CvalSpec.v:1241-1244`
- [C64] `api_cv_is_bottom`: `cv_is_bottom_sound`, one direction (`true` implies empty).
  `api_cv_is_arithmetic`: `cv_is_arithmetic_sound` (`true` excludes pointers and garbled mixes).
  `api_cv_is_isotropic`: `cv_is_isotropic_spec`. `cvalue-verified/rocq/Extract.v:190-192`
  `cvalue-verified/rocq/CvalSpec.v:1254-1264`
- [C65] `cv_is_isotropic_spec` concludes a disjunction whose first disjunct (`v` is some `CVTop`)
  holds by construction for every `CVTop`; for `CVTop` values the statement gives no content.
  `cvalue-verified/rocq/CvalSpec.v:1276-1281` `cvalue-verified/rocq/CvalSpec.v:1002-1004`
- [C66] `api_cv_contains_zero`: `cv_contains_zero_sound_int` (`CCInt 0` member implies `true`).
  `api_cv_contains_non_zero`: `_sound_int` and `_sound_ptr`. `api_cv_cardinal_zero_or_one`: `_sound_int`
  and `_sound_ptr`. `api_cv_may_reach`: `cv_may_reach_sound_ptr` (a pointer member at `b` implies
  `true`). All are one-direction statements. `cvalue-verified/rocq/Extract.v:193-198`
  `cvalue-verified/rocq/CvalSpec.v:1307-1309` `cvalue-verified/rocq/CvalSpec.v:1381-1384`
- [C67] `api_cv_topify_with_origin`: `_wf`, `_isotropic`, `_sound` (every member stays, an
  over-approximation of the identity). `api_cv_filter_base`: `_wf`, `_sound_ptr` (pointers at kept bases
  stay), `_sound_int`. `api_cv_remove_escaping_locals`: three statements, the pointer one requiring
  `is_local b = false`. `cvalue-verified/rocq/Extract.v:199-207`
  `cvalue-verified/rocq/CvalSpec.v:1409-1412` `cvalue-verified/rocq/CvalSpec.v:1437-1441`
  `cvalue-verified/rocq/CvalSpec.v:1476-1480`
- [C68] `api_cv_replace_base`: `cv_replace_base_wf` and `cv_replace_base_sound_ptr` with premises
  `0 < b_old` and `0 < b_new`; a pointer at `b_old` reappears at `b_new`. No integer or float statement
  is audited. `cvalue-verified/rocq/Extract.v:208-209` `cvalue-verified/rocq/CvalSpec.v:1525-1530`
- [C69] `api_cv_is_included`: `cv_is_included_sound` (the `true` answer only). `api_cv_join`:
  `cv_join_wf`/`cv_join_sound` (over-approximation of the union, total). `api_cv_narrow`:
  `cv_narrow_wf` (premise `0 <= sc`)/`cv_narrow_sound` (over-approximation of the intersection).
  `api_cv_widen`: `cv_widen_wf`/`cv_widen_sound` (over-approximation of the union, total).
  `cvalue-verified/rocq/Extract.v:212-218` `cvalue-verified/rocq/CvalLattice.v:965-968`
  `cvalue-verified/rocq/CvalLattice.v:1051-1053` `cvalue-verified/rocq/CvalLattice.v:1142-1143`
  `cvalue-verified/rocq/CvalLattice.v:1155-1157` `cvalue-verified/rocq/CvalLattice.v:1234-1236`
- [C70] `api_cv_anisotropic_cast`: `_wf`, `_isotropic`, `_sound`; the sound statement says every member
  of `v` is a member of the result, the shape of an identity over-approximation.
  `cvalue-verified/rocq/Extract.v:219-221` `cvalue-verified/rocq/CvalLattice.v:1414-1417`
- [C71] `api_cv_extract_bits`: `_wf`, `_isotropic`, and `cv_extract_bits_sound_int`, which is stated
  for `cv_extract_bits true ...` only, with premise `0 <= start <= stop` (value
  `IvalBitwise.z_extract_bits`); calls with `le = false` have no soundness statement. `cvalue-verified/rocq/Extract.v:222-224`
  `cvalue-verified/rocq/CvalLattice.v:1458-1463`
- [C72] `api_cv_shift_bits`: `_wf`, `_isotropic`, `cv_shift_bits_sound_int` with premise `0 <= shift`
  (value `Z.shiftl`). `cvalue-verified/rocq/Extract.v:225-227`
  `cvalue-verified/rocq/CvalLattice.v:1514-1518`
- [C73] `api_cv_merge_neutral_element`: `cv_merge_neutral_element_wf`, `_isotropic`, and the
  `cv_merge_distinct_bits_neutral_l`/`_r` statements; it is defined as `cv_singleton_zero`.
  `api_cv_merge_distinct_bits`: `_wf` and `_sound_int` (members `z1`, `z2` give `Z.lor z1 z2`).
  `cvalue-verified/rocq/Extract.v:228-233` `cvalue-verified/rocq/CvalLattice.v:1377`
  `cvalue-verified/rocq/CvalLattice.v:1612-1615`
- [C74] `api_cv_add_untyped`: `_wf`, `_sound_int` (`z1 + factor*z2`), `_sound_ptr_int` (`ofs +
  factor*z`), `_sound_int_ptr` (factor fixed to 1). No statement covers two pointer operands.
  `cvalue-verified/rocq/Extract.v:236-239` `cvalue-verified/rocq/CvalPointerArith.v:448-451`
  `cvalue-verified/rocq/CvalPointerArith.v:511-514` `cvalue-verified/rocq/CvalPointerArith.v:555-558`
- [C75] `api_cv_sub_untyped_pointwise`: `_wf`, `_sound_same_ptr` (`Z.quot (o1 - o2) factor`),
  `_sound_int` (`Z.quot (z1 - z2) factor`), `_sound_ptr_int` (`CCPtr b (o1 - factor*z2)`), each with
  premise `factor <> 0`. `cvalue-verified/rocq/Extract.v:240-243`
  `cvalue-verified/rocq/CvalPointerArith.v:641-645` `cvalue-verified/rocq/CvalPointerArith.v:676-680`
  `cvalue-verified/rocq/CvalPointerArith.v:710-714`
- [C76] `api_cv_cast_int_to_int`: `_wf`, `_sound_int` (premise `1 <= size`, value `z_cast`) and
  `_sound_ptr` (premise `1 <= size`: a pointer member stays unchanged in the result).
  `cvalue-verified/rocq/Extract.v:244-246` `cvalue-verified/rocq/CvalPointerArith.v:757-761`
  `cvalue-verified/rocq/CvalPointerArith.v:775-779`
- [C77] `api_cv_mul`, `api_cv_div`, `api_cv_c_rem`, `api_cv_shift_left`, `api_cv_shift_right`,
  `api_cv_bitwise_and`, `api_cv_bitwise_or`, `api_cv_bitwise_xor`, `api_cv_bitwise_not`: a `_wf` and a
  `_sound_int` statement each, over-approximation on `CCInt` members only; `div`/`c_rem` need `z2 <> 0`,
  shifts need `0 <= z2`; `cv_bitwise_not_sound_int` is for `Z.lnot`.
  `cvalue-verified/rocq/Extract.v:247-264` `cvalue-verified/rocq/CvalPointerArith.v:807-810`
  `cvalue-verified/rocq/CvalPointerArith.v:816-819` `cvalue-verified/rocq/CvalPointerArith.v:834-837`
  `cvalue-verified/rocq/CvalPointerArith.v:879-882`
- [C78] `api_cv_forward_comp_int`: `cv_forward_comp_int_sound` (shape of [C28], `CCInt` members only).
  `api_cv_backward_comp_int_left`: `_wf`/`_sound` (`x` stays when `r x y` holds for some members).
  `cvalue-verified/rocq/Extract.v:265-267` `cvalue-verified/rocq/CvalPointerArith.v:997-1004`
  `cvalue-verified/rocq/CvalPointerArith.v:1049-1053`
- [C79] `api_cv_backward_comp_float32_left_true`, `api_cv_backward_comp_float32_left_false`,
  `api_cv_backward_comp_float64_left_true`, `api_cv_backward_comp_float64_left_false`: `_wf` and `_sound`
  each; the `true` variant keeps `f1` when `flt_rel_eval ... f1 f2 = true`.
  `cvalue-verified/rocq/Extract.v:268-275` `cvalue-verified/rocq/CvalPointerArith.v:1098-1102`
- [C80] `api_cv_backward_mult_int_left`: `_wf` (on `CVVal (Some cv)`) and `_sound` (same three-way
  shape as [C57]). `cvalue-verified/rocq/Extract.v:276-277`
  `cvalue-verified/rocq/CvalPointerArith.v:1277-1284`
- [C81] `api_assume_non_zero`, `api_assume_bounded`, `api_assume_not_nan`, `api_assume_pointer`,
  `api_assume_aligned`, `api_assume_comparable`: one `_sound` statement each, `atruth_sound` with
  predicates `P_non_zero`, `P_bounded lo hi`, `P_not_nan p`, `P_pointer`, `P_aligned align`,
  `P_comparable env r`; four of them also assume `0 <= sc`. `cvalue-verified/rocq/Extract.v:280-285`
  `cvalue-verified/rocq/CvalTypes.v:106-113` `cvalue-verified/rocq/CvalForwardBackward.v:417-419`
  `cvalue-verified/rocq/CvalForwardBackward.v:576-578` `cvalue-verified/rocq/CvalForwardBackward.v:652-654`
  `cvalue-verified/rocq/CvalForwardBackward.v:784-786` `cvalue-verified/rocq/CvalForwardBackward.v:994-996`
  `cvalue-verified/rocq/CvalForwardBackward.v:1236-1239`
- [C82] The assume predicates fix what "valid" means: `P_pointer` is `True` for every `CCPtr` and
  requires `0` (resp. `+0.0`) of integers and floats; `P_bounded` is `False` for pointers and garbled
  mixes; `P_aligned` requires `0 < align` and an offset multiple of `align` for every pointer, whatever
  the base. `cvalue-verified/rocq/CvalForwardBackward.v:535-542`
  `cvalue-verified/rocq/CvalForwardBackward.v:748-755` `cvalue-verified/rocq/CvalForwardBackward.v:867-875`
- [C83] `P_comparable env r` admits a pair of pointers when both offsets are within the base's valid
  range or one past it and, for different bases or a weak base, `r` is an equality; integer/pointer pairs
  require the integer 0, an equality relation and a valid offset.
  `cvalue-verified/rocq/CvalForwardBackward.v:1092-1109`
- [C84] `api_rewrap_integer`: `_wf`, `_sound_int`, `_sound_ptr`. `api_forward_unop`: `_wf` and five
  statements (`neg_int`, `neg_f32`, `neg_f64`, `bnot_int`, `lnot_int`).
  `cvalue-verified/rocq/Extract.v:286-294` `cvalue-verified/rocq/CvalForwardBackward.v:1580-1581`
- [C85] `api_forward_binop_int`: `_wf`, `_sound_int`, `_sound_plus_pi`, `_sound_minus_pi`,
  `_sound_minus_pp`; the int statement needs `1 <= ik_size` and `eval_binop_int_cond` (divisor non-zero,
  shift amount `>= 0`, `factor <> 0` for `BMinusPP`). `cvalue-verified/rocq/Extract.v:295-299`
  `cvalue-verified/rocq/CvalForwardBackward.v:1777-1783` `cvalue-verified/rocq/CvalApi.v:226-231`
- [C86] `api_forward_binop_float`: `_wf`, `_sound_f32`, `_sound_f64` (add/sub/mul/div under `mode_NE`)
  and `_comp_sound_f32`/`_comp_sound_f64` (comparison results as `CCInt 1` or `CCInt 0` from
  `flt_rel_eval`). `cvalue-verified/rocq/Extract.v:300-304`
  `cvalue-verified/rocq/CvalForwardBackward.v:1982-1993` `cvalue-verified/rocq/CvalForwardBackward.v:2040-2045`
- [C87] `api_forward_cast`: `_wf` (premise `0 <= sc`) and seven direction statements (`int_to_int`,
  `s2d`, `d2s`, `int_to_f32`, `int_to_f64`, `f32_to_int`, `f64_to_int`); the float-to-int ones need
  `0 < size`, defined truncation and the value within range. No statement covers casts to or from
  `CTPtr`. `cvalue-verified/rocq/Extract.v:305-312` `cvalue-verified/rocq/CvalForwardBackward.v:2284-2289`
- [C88] `api_reinterpret`: `_wf`, `int_to_f32`, `int_to_f64`, `f32_to_int`, `f64_to_int`, `sound_ptr`;
  the float-to-int ones carry the bit-pattern premises of [C59].
  `cvalue-verified/rocq/Extract.v:313-318` `cvalue-verified/rocq/CvalForwardBackward.v:2407-2412`
- [C89] `api_backward_unop`, `api_backward_binop`, `api_backward_cast`: `_wf` plus direction statements
  of shape "exists a `Some` result containing the witness" (backward_unop: `neg_int`, `neg_f32`,
  `neg_f64`, `bnot_int`, `lnot_int`; backward_binop: `int`, `add_f32`, `sub_f32`, `add_f64`, `sub_f64`,
  `comp_f32`, `comp_f64`; backward_cast: seven directions). `cvalue-verified/rocq/Extract.v:319-340`
  `cvalue-verified/rocq/CvalApi.v:241-250`
- [C90] `backward_binop_sound_int` needs `1 <= ik_size` and, for `BShiftlt`, `0 <= z2 < ik_size`; the
  result value must contain `eval_binop_int op ik z1 z2`. `cvalue-verified/rocq/CvalForwardBackward.v:2973-2981`
  `cvalue-verified/rocq/CvalApi.v:243-246`
- [C91] `CvalApi.v` restates eight of these statements at `sc_default` (`api_assume_non_zero_sound`,
  `api_assume_bounded_sound`, `api_assume_comparable_sound`, `api_forward_binop_int_sound`,
  `api_reinterpret_sound_f32`, `api_backward_binop_sound_int`, `api_backward_cast_sound_f32_to_int`,
  `api_backward_cast_sound_int_to_f32`), audited together. `cvalue-verified/rocq/Extract.v:343-350`
  `cvalue-verified/rocq/CvalApi.v:210-267`
- [C92] `api_iv_join_v2`: `iv_join_v2_wf`/`_sound` on `Some`. `api_iv_join_int_v2`:
  `iv_join_int_v2_wf`/`_sound` (total: the `None` case becomes `iv_top`).
  `cvalue-verified/rocq/Extract.v:499-502` `cvalue-verified/rocq/IntValExt.v:431-434`
  `cvalue-verified/rocq/IntValExt.v:485-489`
- [C93] `api_iv_diff_if_one` and `api_iv_diff`: `iv_diff_if_one_wf` (premise `0 <= sc`) and
  `iv_diff_if_one_sound` (a member of `val` not in `rem` stays: over-approximation of the difference);
  `iv_diff` is defined as `iv_diff_if_one`, and no audited statement names `iv_diff`.
  `cvalue-verified/rocq/Extract.v:503-504` `cvalue-verified/rocq/IntValExt.v:576-577`
  `cvalue-verified/rocq/IntValExt.v:626-630`
- [C94] `api_iv_backward_comp_int_left_full`: `_wf`/`_sound`. `api_iv_widen_full`: `_wf`/`_sound` on
  `Some`. `cvalue-verified/rocq/Extract.v:505-508` `cvalue-verified/rocq/IntValExt.v:722-726`
  `cvalue-verified/rocq/IntValExt.v:861-864`
- [C95] `api_iv_cardinal`: `iv_cardinal_int_exact`, exact for integer-only values (`Some c` gives a
  duplicate-free list of length `c` equal to the members). `api_ival_cardinal` is defined as
  `iv_cardinal` and has no audited statement under its own name.
  `cvalue-verified/rocq/Extract.v:509` `cvalue-verified/rocq/IntValExt.v:913-920`
  `cvalue-verified/rocq/IvalExt.v:805` `cvalue-verified/rocq/CvalApiExt.v:135-136`
- [C96] `api_iv_intersects`: `iv_intersects_iff`, exact, but only under the premises that both
  operands are integer-only (`ival_is_int_only`). `cvalue-verified/rocq/Extract.v:510`
  `cvalue-verified/rocq/IntValExt.v:938-941`
- [C97] `api_iv_link`: `iv_link_wf`/`iv_link_sound`; the sound statement says every member of the result
  is a member of `v1` or `v2`, an under-approximation of the join.
  `cvalue-verified/rocq/Extract.v:511-512` `cvalue-verified/rocq/IntValExt.v:1147-1150`
- [C98] `api_iv_add_under`: `_wf`/`_sound`, under-approximation (every member `z` of the result is
  `x + y` for members `x`, `y`). `api_iv_scale_div_under`: `_wf`/`_sound`, under-approximation.
  `cvalue-verified/rocq/Extract.v:513-514` `cvalue-verified/rocq/Extract.v:525-526`
  `cvalue-verified/rocq/IntValExt.v:1230-1233` `cvalue-verified/rocq/IntValExt.v:1446-1449`
- [C99] `api_iv_add_singleton`, `api_iv_neg`, `api_iv_abs`, `api_iv_scale`: `_wf`/`_sound` each,
  over-approximation on integers. `api_iv_scale_div`, `api_iv_scale_rem`: same with premise `f <> 0`.
  `cvalue-verified/rocq/Extract.v:515-524` `cvalue-verified/rocq/Extract.v:527-528`
  `cvalue-verified/rocq/IntValExt.v:1413-1415` `cvalue-verified/rocq/IntValExt.v:1479-1481`
- [C100] `api_iv_subdivide`: `iv_subdivide_spec`, exact (on `Some (v1, v2)`, the two parts are well
  formed, cover `v`'s integer members and are disjoint). `cvalue-verified/rocq/Extract.v:529`
  `cvalue-verified/rocq/IntValExt.v:1508-1513`
- [C101] `api_iv_extract_bits`: `_wf`/`_sound` (premises `0 <= sc` and `0 <= start <= stop`).
  `api_iv_create_all_values`: `_wf`/`_sound` (premise `0 < size`, value in the type's range). `api_iv_all_values`: `iv_all_values_sound` (on `true`, every `size`-bit pattern is the
  unsigned cast of a member). `cvalue-verified/rocq/Extract.v:530-534`
  `cvalue-verified/rocq/IntValExt.v:1561-1565` `cvalue-verified/rocq/IntValExt.v:1633-1638`
- [C102] `api_iv_complement_under`: `_wf`/`_sound`, under-approximation: every member of the result lies
  in the range of the type, is not a member of `v`, and its existence forces `1 <= size <= 4096`.
  `cvalue-verified/rocq/Extract.v:535-536` `cvalue-verified/rocq/IntValExt.v:1818-1824`
- [C103] `api_iv_add_int_v2`, `api_iv_sub_int_v2`, `api_iv_mul_v2`: `_wf`/`_sound`, over-approximation
  on integers. `api_iv_div_v2` and `api_iv_ediv_v2` are both covered only by
  `iv_div_generic_v2_wf`/`_sound` (premise `y <> 0`), through their definitions as `iv_div_generic_v2`.
  `api_iv_c_rem_v2`: `_wf`/`_sound` (premise `y <> 0`, `Z.rem`). `cvalue-verified/rocq/Extract.v:537-546`
  `cvalue-verified/rocq/IntValExt.v:2064-2065` `cvalue-verified/rocq/IntValExt.v:2085-2089`
  `cvalue-verified/rocq/IntValExt.v:2156-2160`
- [C104] `api_iv_shift_left_v2`, `api_iv_shift_right_v2`: one shared `iv_shift_aux_v2_wf` and one
  `_sound` each, premise `0 <= y`. `cvalue-verified/rocq/Extract.v:547-549`
  `cvalue-verified/rocq/IntValExt.v:2348-2352` `cvalue-verified/rocq/IntValExt.v:2407-2411`
- [C105] `api_iv_bitwise_and_precise`, `api_iv_bitwise_or_precise`, `api_iv_bitwise_xor_precise`:
  `_wf`/`_sound` each, over-approximation on integers. `cvalue-verified/rocq/Extract.v:558-563`
  `cvalue-verified/rocq/IntValBitwise.v:1716-1746`
- [C106] `api_ival_narrow_full`: `_wf` (premise `0 <= sc`)/`_sound` (over-approximation of the
  intersection). `api_ival_intersects_v2`: `ival_intersects_v2_exact`, an iff over all scalars.
  `cvalue-verified/rocq/Extract.v:572-574` `cvalue-verified/rocq/IvalExt.v:141-144`
  `cvalue-verified/rocq/IvalExt.v:261-264`
- [C107] `api_ival_reinterpret_as_int_v2`: `_wf`, `_sound_int` (premise `1 <= size`), `_sound_f32`,
  `_sound_f64`. `api_ival_extract_bits_v2`: `_wf`, `_sound_int`, `_sound_f32`, `_sound_f64`.
  `api_ival_subdivide`: `ival_subdivide_spec`. `api_ival_cardinal_zero_or_one`: three iff statements
  (int, f32, f64). `cvalue-verified/rocq/Extract.v:575-590` `cvalue-verified/rocq/IvalExt.v:815-818`
- [C108] `api_cv_contains_zero_v2`: `_sound_int` and `_sound_oob_ptr`; the pointer one concludes `true`
  only under the premise that the caller-supplied callback answers `false` on that base and offset.
  `cvalue-verified/rocq/Extract.v:593-594` `cvalue-verified/rocq/CvalExt.v:92-97`
- [C109] `api_cv_cardinal_zero_or_one_v2`: no `Print Assumptions` line names a statement about
  `cv_cardinal_zero_or_one_v2`; shape none. `cvalue-verified/rocq/Extract.v:593-628`
  `cvalue-verified/rocq/CvalExt.v:158-164`
- [C110] `api_cv_intersects_v2`: `cv_intersects_v2_exact`, iff over all concrete values.
  `api_cv_forward_comp_int_v2`: `_sound_int` and `_sound_same_ptr`; no statement covers an integer
  compared with a pointer, the case of the unsigned NULL branch.
  `cvalue-verified/rocq/Extract.v:595-597` `cvalue-verified/rocq/CvalExt.v:205-208`
  `cvalue-verified/rocq/CvalExt.v:362-369`
- [C111] `api_cv_diff_if_one`: `_wf`, `_sound_int`, `_sound_ptr`. `api_cv_backward_comp_int_left_v2`:
  `_wf` and `_sound_int` with premise `1 <= sc`. `cvalue-verified/rocq/Extract.v:598-602`
  `cvalue-verified/rocq/CvalExt.v:780-784`
- [C112] `api_cv_cast_int_to_int_v2`: `_wf`, `_sound_int` (premise `1 <= size`), `_sound_ptr` (a pointer
  member stays a member, also when the result is topified). `api_cv_reinterpret_as_int_v2`: `_wf`,
  `_sound_int`. `cvalue-verified/rocq/Extract.v:603-607` `cvalue-verified/rocq/CvalExt.v:953-956`
- [C113] `api_cv_add_untyped_v2`: `_wf`, `_sound_int` (`z1 + factor*z2`), `_sound_ptr_int`.
  `api_cv_add_untyped_under`: only `cv_add_untyped_under_wf`; shape well-formedness only.
  `cvalue-verified/rocq/Extract.v:608-611` `cvalue-verified/rocq/CvalExt.v:1407-1409`
- [C114] `api_cv_sub_untyped_pointwise_v2`: `_wf` and `_sound_same_ptr` (two pointers on one base give
  `o1 - o2`, with no factor argument); no integer-integer statement is audited.
  `cvalue-verified/rocq/Extract.v:612-613` `cvalue-verified/rocq/CvalExt.v:1523-1526`
- [C115] `api_cv_bitwise_or_v2`, `api_cv_bitwise_and_v2`, `api_cv_bitwise_xor_v2`: `_wf`/`_sound_int`
  each (`Z.lor`, `Z.land`, `Z.lxor`). `cvalue-verified/rocq/Extract.v:614-619`
  `cvalue-verified/rocq/CvalExt.v:1640-1643`
- [C116] `api_cv_extract_bits_v2`: `_wf`/`_sound_int` with premises `0 <= s0 <= e0` (indices adjusted
  for endianness) and `0 <= z < 2^size`, about the second component of the returned pair; the boolean
  component has no statement. `cvalue-verified/rocq/Extract.v:620-621`
  `cvalue-verified/rocq/CvalExt.v:1750-1758`
- [C117] `api_cv_shift_bits_v2`: `_wf`/`_sound_int` with premises `0 < size`, `0 <= z < 2^size`,
  `0 <= offset`. `api_cv_merge_distinct_bits_v2`: `_wf`/`_sound_int` (`z1 + z2`).
  `cvalue-verified/rocq/Extract.v:622-625` `cvalue-verified/rocq/CvalExt.v:1820-1824`
  `cvalue-verified/rocq/CvalExt.v:1867-1870`
- [C118] `api_cv_all_values_v2`: `cv_all_values_v2_sound` (on `true` with `0 < size`, every `size`-bit
  pattern is the unsigned cast of an integer member). `api_cv_anisotropic_cast_v2`: `_wf` and
  `_sound_int`, the latter without a `wf` premise and only for integer members.
  `cvalue-verified/rocq/Extract.v:626-628` `cvalue-verified/rocq/CvalExt.v:1890-1895`
  `cvalue-verified/rocq/CvalExt.v:1917-1919`
- [C119] A search of `cvalue-verified/rocq/*.v` for lines starting (after blanks) with `Section`,
  `Hypothesis`, `Variable`, `Context`, `Axiom`, `Parameter`, `Admitted` or `Conjecture` finds none; the
  statements rest on no section assumption of this stage. The audit comment of `Extract.v` expects the
  discrete theorems to print "Closed under the global context" and allows float theorems the Stdlib
  `Reals` axioms; this digest did not run `Print Assumptions`. `cvalue-verified/rocq/Extract.v:14-21`

## 5. Fidelity to upstream

- [C120] `cv_forward_comp_int_v2` and `cv_forward_eq_int_v2` have the same case split as upstream
  `forward_comp_int`, `forward_eq_int` and `forward_rel_int` (equality via equality-and-cardinal, then
  intersects; relations on lonely keys of the same base via the ival comparison; unsigned comparisons
  between distinct bases decided only when one side is the singleton zero). The parts it calls differ:
  `cv_cardinal_zero_or_one_v2` has no weak-base test ([C141]) and `iv_forward_comp_int` answers
  `CTUnknown` on bottom ([C148]). `cvalue-verified/rocq/CvalExt.v:350-379`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:362-398`
- [C121] `cv_add_untyped_v2` follows the case split of upstream `add_untyped`: factor `-1` on two
  lonely keys of one base subtracts offsets; factor `1` shifts by the integer side, trying the right then
  the left operand; any other factor scales the right integer operand; otherwise the join is topified.
  Exception: the Rocq function first returns `cv_bottom` when either operand is bottom, a guard that the
  upstream function does not have.
  `cvalue-verified/rocq/CvalExt.v:1103-1141` `upstream:src/kernel/services/abstract_interp/cvalue.ml:488-516`
- [C122] `cv_merge_distinct_bits_v2`, `cv_all_values_v2` and `cv_anisotropic_cast_v2` have the shape of
  upstream `merge_distinct_bits`, `all_values` and `anisotropic_cast` (bottom handling by
  `conflate_bottom`, then `add_untyped` with factor 1; size 0 gives `true`; `top_int` when all values).
  `cvalue-verified/rocq/CvalExt.v:1849-1855` `cvalue-verified/rocq/CvalExt.v:1882-1888`
  `cvalue-verified/rocq/CvalExt.v:1907-1908` `upstream:src/kernel/services/abstract_interp/cvalue.ml:624-646`
- [C123] `cv_to_int_v2` has the shape of upstream `to_int` (split at `base_null`, transform the integer
  part, topify unless no garbled mix is created); among the differences: `no_garble` is `ptr_size <= size
  || ptr_part = []`, without upstream's `is_imprecise pointer_part` disjunct, and the pointer size and
  origin are arguments instead of `Bit_utils.sizeofpointer ()` and `Origin.Arith`.
  `cvalue-verified/rocq/CvalExt.v:873-884` `upstream:src/kernel/services/abstract_interp/cvalue.ml:419-431`
- [C124] `iv_forward_comp_int` on two `ISet`s answers `CEq`/`CNe` with `is_intersects s1 s2`, and its
  comment says it "Fixes Frama-C [int_val.ml:549]"; upstream `forward_eq_int` at that line tests
  `intersects i2 i2`. `NegativeWitnesses.refute_buggy_int_val_forward_comp` refutes a stage-written
  model `buggy_iv_forward_comp_int` against the stage's `forward_comp_int_spec`.
  `cvalue-verified/rocq/IvalUnified.v:1009-1010` `cvalue-verified/rocq/IvalUnified.v:1024-1033`
  `upstream:src/kernel/services/abstract_interp/int_val.ml:547-550`
  `cvalue-verified/rocq/NegativeWitnesses.v:146` `cvalue-verified/rocq/NegativeWitnesses.v:182-194`
- [C125] Every `buggy_*` definition of `NegativeWitnesses.v` is a Rocq function written by the stage;
  its relation to upstream is asserted by comments ("Faithful model of Frama-C 34.0~beta ..."), not by a
  proof, and each `refute_*` theorem shows that model fails a specification also written by the stage.
  `cvalue-verified/rocq/NegativeWitnesses.v:143-146` `cvalue-verified/rocq/NegativeWitnesses.v:222-225`
  `cvalue-verified/rocq/NegativeWitnesses.v:472-475`
- [C126] Recorded witness on `Ival.narrow`: `refute_buggy_ival_narrow_zero_neg_zero` refutes
  `buggy_iv_narrow`, a model in which `{0}` narrowed with `{-0.0}` keeps `{-0.0}`;
  `fixed_ival_narrow_zero_neg_zero_satisfies_spec` shows `IvalUnified.iv_narrow` satisfies
  `iv_narrow_spec`. `cvalue-verified/rocq/NegativeWitnesses.v:225-231`
  `cvalue-verified/rocq/NegativeWitnesses.v:250-269`
- [C127] Recorded witnesses on casts and bit merging: `refute_buggy_cast_int_to_float_inverse_int`,
  `refute_buggy_merge_distinct_bits_float` and `refute_buggy_cast_int_to_int_float`, each paired with a
  `fixed_*_satisfies_spec` theorem; the merge spec expects `CVTop (BSFin []) 0` and the cast spec an
  `ITop` of `[0..255]` on a float operand. `cvalue-verified/rocq/NegativeWitnesses.v:304-325`
  `cvalue-verified/rocq/NegativeWitnesses.v:343-376` `cvalue-verified/rocq/NegativeWitnesses.v:394-427`
- [C128] Recorded witnesses on Eva transfer functions: `refute_buggy_assume_pointer_float`,
  `refute_buggy_forward_binop_int_float` and `refute_buggy_backward_binop_float`; the latter two refute a
  model that returns a crash outcome, and their specs fix exact results on a float operand
  (`CVTop (BSFin []) 0` for `BPlusA`, `BwdSome (cv_0_10, cv_0_10)` for `CEq`).
  `cvalue-verified/rocq/NegativeWitnesses.v:447-461` `cvalue-verified/rocq/NegativeWitnesses.v:489-512`
  `cvalue-verified/rocq/NegativeWitnesses.v:555-577`
- [C129] Recorded witnesses on `Ival.widen` and `Ival.intersects`: `refute_buggy_ival_widen_int_float`
  (its spec requires `iv_widen` to return `None` on an integer interval against a float),
  `refute_buggy_ival_intersects_bottom`, `refute_buggy_ival_intersects_nan_unsound` and
  `refute_buggy_ival_intersects_signed_zeros`, with `fixed_ival_intersects_satisfies_spec`.
  `cvalue-verified/rocq/NegativeWitnesses.v:688-725` `cvalue-verified/rocq/NegativeWitnesses.v:767-790`
  `cvalue-verified/rocq/NegativeWitnesses.v:806` `cvalue-verified/rocq/NegativeWitnesses.v:826`
- [C130] Candidate: `cv_is_isotropic` answers `true` on a map only for `CVMap []` or a single null entry
  that is zero, so it answers `false` on `cv_top_int`; upstream `is_isotropic` answers `true` on a `Map`
  that `is_topint`. `cvalue-verified/rocq/CvalSpec.v:1002-1008` `cvalue-verified/rocq/CvalSpec.v:965`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:80-83`
- [C131] Candidate: `cv_topify_with_origin` turns every non-empty `CVMap` (including `cv_singleton_zero`
  and integer-only maps) into a `CVTop`, and re-labels the origin of a `CVTop`; upstream returns `v`
  unchanged when it is top, zero or bottom, and gives `top_int` when the bases are empty or only NULL.
  `cvalue-verified/rocq/CvalSpec.v:1047-1052` `upstream:src/kernel/services/abstract_interp/addresses.ml:178-185`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:201-206`
- [C132] Candidate: `cv_may_reach base_null (CVMap m)` answers `false` when `m` has no null entry;
  upstream `may_reach` answers `true` for the null base unconditionally.
  `cvalue-verified/rocq/CvalSpec.v:1037-1045` `upstream:src/kernel/services/abstract_interp/addresses.ml:220-221`
- [C133] Candidate: `cv_contains_zero` (v1) reads only the null entry; upstream `contains_zero` also
  answers `true` when a non-null base's offset is not a valid offset (an invalid pointer may be 0). The v2
  variant takes this as a caller callback, applied to the offset unscaled, whereas upstream scales to
  bits first. `cvalue-verified/rocq/CvalSpec.v:1010-1018` `cvalue-verified/rocq/CvalExt.v:65-74`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:85-93`
- [C134] Candidate: v1 `cv_cast_int_to_int` casts only the null entry and leaves pointer entries
  untouched for any positive size, while upstream `to_int` topifies into a garbled mix when the size is
  below the pointer size and a pointer part exists. `cvalue-verified/rocq/CvalPointerArith.v:385-396`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:419-431`
- [C135] Candidate: v1 `cv_sub_untyped_pointwise` divides the same-base offset difference by `factor`
  and returns a `cval`; upstream `sub_untyped_pointwise` returns an `Ival.t` computed as `i1 +
  scale(-factor) i2` joined over shared bases. `cvalue-verified/rocq/CvalPointerArith.v:362-383`
  `upstream:src/kernel/services/abstract_interp/cvalue.mli:112`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:117-128`
- [C136] Candidate: v2 `cv_sub_untyped_pointwise_v2` returns `iv_top` whenever either side is a `CVTop`;
  upstream returns `Ival.bottom` for a `Top (Set s)` against a map with no base of `s` or NULL.
  `cvalue-verified/rocq/CvalExt.v:1443-1447` `upstream:src/kernel/services/abstract_interp/addresses.ml:130-141`
- [C137] Candidate: v1 `cv_merge_distinct_bits` combines two integer operands with
  `IvalBitwise.bitwise_or` and its soundness statement is about `Z.lor`; upstream `merge_distinct_bits`
  uses `add_untyped ~factor:Z.one`. The v2 variant uses addition. `cvalue-verified/rocq/CvalLattice.v:1379-1393`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:631`
- [C138] Candidate: v1 `cv_anisotropic_cast` keeps or topifies by kind and size, while upstream returns
  `top_int` when `all_values ~size v` holds and `v` otherwise. `cvalue-verified/rocq/CvalLattice.v:1335-1347`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:645-646`
- [C139] Candidate: `cv_bitwise_not` (v1, and `api_cv_bitwise_not`) is always the signed complement and
  takes no size; upstream `bitwise_not` takes `~size ~signed`. `forward_unop` on `CTInt` composes the
  signed complement with `rewrap_integer`. `cvalue-verified/rocq/CvalPointerArith.v:802`
  `cvalue-verified/rocq/CvalApi.v:151` `cvalue-verified/rocq/CvalForwardBackward.v:1628`
  `upstream:src/kernel/services/abstract_interp/cvalue.ml:579-583`
- [C140] Candidate: `cv_replace_base` replaces one base pair and, on collision, joins the two offsets as
  an `ITop` of their range hulls (`ival_to_itv_over`); upstream `replace_base` takes a substitution, joins
  with `Ival.join`, and returns a `bool` with the value. `cv_remove_escaping_locals` likewise drops
  upstream's `bool`. `cvalue-verified/rocq/CvalSpec.v:1063-1084` `cvalue-verified/rocq/CvalSpec.v:1060-1061`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:272-283`
  `upstream:src/kernel/services/abstract_interp/addresses.ml:240-255`
- [C141] Candidate: `cv_cardinal_zero_or_one_v2` has no weak-base test; upstream
  `cardinal_zero_or_one` requires `not (Base.is_weak b)` for a singleton map.
  `cvalue-verified/rocq/CvalExt.v:158-164` `upstream:src/kernel/services/abstract_interp/addresses.ml:157-162`
- [C142] Candidate: `cv_widen` widens every base with the same hint list; upstream uses the size and
  hints only for NULL and validity-based hints for other bases, and returns `m2` when `m2` is `Top`.
  `cvalue-verified/rocq/CvalLattice.v:951-963` `upstream:src/kernel/services/abstract_interp/addresses.ml:324-344`
- [C143] Candidate: `IvalUnified.iv_widen` on two `ISet`s keeps `s1` when `s2` is a subset of `s1` and otherwise
  widens range hulls, with no "equal or cardinal at most one" shortcut; upstream `Int_val.widen` and
  `Ival.widen` return `t2` when `t1` equals `t2` or has at most one element. `iv_widen_full` has that
  shortcut. `cvalue-verified/rocq/IvalUnified.v:782-784` `upstream:src/kernel/services/abstract_interp/int_val.ml:365-366`
  `upstream:src/kernel/services/abstract_interp/ival.ml:287` `cvalue-verified/rocq/IntValExt.v:763-790`
- [C144] Candidate: `IvalUnified.iv_widen v1 (ISet [])` returns `Some v1`; upstream `Ival.widen t1
  Bottom` returns `Bottom`. `cvalue-verified/rocq/IvalUnified.v:781`
  `upstream:src/kernel/services/abstract_interp/ival.ml:287-290`
- [C145] Candidate: `IvalUnified.iv_is_included` on a float against `ITop t` requires `0` in `t` and the
  float to be `+0.0` only, and answers `false` for a non-bottom integer value against a float; upstream
  answers
  `equal t2 top` for a float against an integer value and `is_zero i && contains_plus_zero f` for an
  integer against a float. `cvalue-verified/rocq/IvalUnified.v:444-448`
  `upstream:src/kernel/services/abstract_interp/ival.ml:413-414`
- [C146] Candidate: `IvalUnified.iv_join` returns `None` on any mix of a non-bottom integer value and a
  float; upstream `Ival.join`
  joins integer zero with a float as `Fval.join Fval.plus_zero f` and gives `top` otherwise.
  `cvalue-verified/rocq/IvalUnified.v:510-521` `upstream:src/kernel/services/abstract_interp/ival.ml:372-376`
- [C147] Candidate: `iv_is_float` answers `false` on `ISet []` and on `ISet [0]`; upstream `is_float`
  answers `true` on `Bottom` and on integer zero. `cvalue-verified/rocq/IvalUnified.v:166-170`
  `upstream:src/kernel/services/abstract_interp/ival.ml:142-144`
- [C148] Candidate: `iv_forward_comp_int` answers `CTUnknown` on a bottom operand; upstream
  `Ival.forward_comp_int` raises `Error_Bottom`. `cvalue-verified/rocq/IvalUnified.v:1021`
  `upstream:src/kernel/services/abstract_interp/ival.ml:729-731`
- [C149] Candidate: `iv_binop_int` (and so `iv_mul`, the bitwise operations) and `iv_shift_left`/`right`
  return `iv_bottom` when an operand is a float; upstream `Ival.mul`, the shifts and `bitwise_int` return
  `top` on a float operand. `cvalue-verified/rocq/IvalUnified.v:900-904`
  `cvalue-verified/rocq/IvalUnified.v:997-1007` `upstream:src/kernel/services/abstract_interp/ival.ml:563`
  `upstream:src/kernel/services/abstract_interp/ival.ml:566-576` `upstream:src/kernel/services/abstract_interp/ival.ml:968-971`
- [C150] Candidate: `IvalUnified.iv_narrow` on a float against `ITop t` returns the `+0.0` singleton or
  bottom even when `t` is top; upstream `Ival.narrow` returns the float unchanged against `top`.
  `ival_narrow_full` keeps the float in that case. `cvalue-verified/rocq/IvalUnified.v:613-616`
  `upstream:src/kernel/services/abstract_interp/ival.ml:350-351` `cvalue-verified/rocq/IvalExt.v:62-63`
- [C151] Candidate: `ival_narrow_full` on a float against integer zero returns the integer singleton
  `{0}` when the float contains `+0.0` and bottom otherwise; upstream returns `inject_float` of
  `Fval.narrow f Fval.zeros`, a float value. On a float32 against a float64 it returns `iv_top`.
  `cvalue-verified/rocq/IvalExt.v:60-66` `upstream:src/kernel/services/abstract_interp/ival.ml:353-357`
- [C152] Candidate: `iv_cardinal_zero_or_one` answers `false` on an `FNaN` float while
  `ival_cardinal_zero_or_one_b`, used by `cv_cardinal_zero_or_one`, answers `true` on it; and an `ITop`
  with equal bounds answers `true` where upstream answers `false` on every `Itv`.
  `cvalue-verified/rocq/IvalUnified.v:192-210` `cvalue-verified/rocq/CvalSpec.v:866-885`
  `cvalue-verified/rocq/CvalSpec.v:1033` `upstream:src/kernel/services/abstract_interp/int_val.ml:246-248`
- [C153] Candidate: `forward_binop_float` returns `cv_bottom` when an operand is a `CVMap` with no float
  reading at null of the requested format (no null entry, an integer null entry without 0, or a float of
  the other format), and `cv_top` for a non-arithmetic
  operator; upstream topifies the join on `Not_based_on_null` and has `assert false` for other operators.
  `cvalue-verified/rocq/CvalForwardBackward.v:1911-1951` `cvalue-verified/rocq/CvalForwardBackward.v:179-193`
  `upstream:plugins/eva/src/values/cvalue_forward.ml:444-460`
- [C154] Candidate: `forward_cast` applies `rewrap_integer` for int or pointer to int; upstream
  `forward_cast` returns `v` for every integer/pointer to integer/pointer pair.
  `cvalue-verified/rocq/CvalForwardBackward.v:2104-2106` `upstream:plugins/eva/src/values/cvalue_forward.ml:540`
- [C155] Candidate: `forward_binop_int` evaluates `BMinusA` with v1 `cv_sub_untyped_pointwise 1` and
  ignores signedness in comparisons; upstream uses `add_untyped ~factor:Z.minus_one` and passes
  `~signed` to `forward_comp_int`. `cvalue-verified/rocq/CvalForwardBackward.v:1736`
  `cvalue-verified/rocq/CvalForwardBackward.v:1745-1750` `upstream:plugins/eva/src/values/cvalue_forward.ml:419`
  `upstream:plugins/eva/src/values/cvalue_forward.ml:439-442`
- [C156] Candidate: `assume_pointer` answers `TTrue` on any map without a null entry and leaves a
  `CVTop` unchanged, with no base validity; upstream reduces every base to its nearly valid offsets.
  `assume_aligned` narrows by `align` alone, where upstream consults `Base.alignof` of each base and
  narrows by the gcd when the base alignment is not a multiple of `align`.
  `cvalue-verified/rocq/CvalForwardBackward.v:757-782` `cvalue-verified/rocq/CvalForwardBackward.v:977-992`
  `upstream:plugins/eva/src/values/cvalue_forward.ml:258-274` `upstream:plugins/eva/src/values/cvalue_forward.ml:276-290`
- [C157] Candidate: `cv_extract_bits_v2` takes an endianness flag `le` and moves the bit indices when it
  is `false`; upstream `extract_bits` has no endianness argument.
  `cvalue-verified/rocq/CvalExt.v:1715-1723` `upstream:src/kernel/services/abstract_interp/cvalue.ml:585`
- [C158] Candidate: `cv_shift_bits_v2` scales only for `0 <= offset <= 4096` and otherwise returns
  `cv_top_int`; upstream catches `Z.Overflow` to return `top_int`.
  `cvalue-verified/rocq/CvalExt.v:1788-1800` `upstream:src/kernel/services/abstract_interp/cvalue.ml:604-613`
- [C159] The comparison of `backward_unop`, `backward_binop` and `backward_cast` with
  `cvalue_backward.ml` was not done branch by branch in this digest; only the definition list of that
  file was read. `upstream:plugins/eva/src/values/cvalue_backward.ml:245`
  `cvalue-verified/rocq/CvalForwardBackward.v:2707`

## 6. Limits of what is proved

- [C160] A caller must establish `wf_cval sc` (or `wf_ival sc`) of every input with the same `sc` the
  operation uses; for `CvalApiExt` operations the caller also chooses `sc`, and statements such as
  `cv_backward_comp_int_left_v2_sound_int` hold only for `1 <= sc`.
  `cvalue-verified/rocq/CvalApiExt.v:159-160` `cvalue-verified/rocq/CvalExt.v:780-781`
- [C161] Most arithmetic statements are stated on integer members only (`gamma_ival_int`, `CCInt`).
  Since `gamma_ival_int` of a float ival is `False`, these statements say nothing about float operands,
  for which `iv_binop_int` returns `iv_bottom`. `cvalue-verified/rocq/IvalUnified.v:922-929`
  `cvalue-verified/rocq/CvalTypes.v:217` `cvalue-verified/rocq/IvalUnified.v:903`
- [C162] For the v1 Cvalue.V operations `cv_mul` to `cv_bitwise_not`, no statement covers pointer or
  garbled members; when such members are present the results come from `cv_topify_pair` or
  `cv_topify_with_origin`. `cvalue-verified/rocq/CvalPointerArith.v:147-185`
  `cvalue-verified/rocq/CvalPointerArith.v:794-802`
- [C163] Operations returning `option` or `cval_or_bottom` leave the other branch to the caller: a
  `None` from `api_iv_join`/`api_iv_widen` and `CVVal None` from the backward multiplications carry no
  information, and the caller must fall back to some top value.
  `cvalue-verified/rocq/IvalUnified.v:542-545` `cvalue-verified/rocq/CvalPointerArith.v:1280-1283`
- [C164] Predicates are stated in one direction only: for `is_included`, `is_bottom` on `cval` and
  `cardinal_zero_or_one` the `false` answer carries no statement, and for `contains_*` and `may_reach`
  (stated as "a member implies `true`") the `true` answer carries none, so no statement bounds the
  precision of these answers. Exceptions
  with an iff are `iv_is_bottom_spec`, `iv_intersects_iff`, `ival_intersects_v2_exact`,
  `cv_intersects_v2_exact` and `ival_cardinal_zero_or_one_*_iff`.
  `cvalue-verified/rocq/CvalLattice.v:965-968` `cvalue-verified/rocq/IvalUnified.v:327-329`
  `cvalue-verified/rocq/CvalExt.v:205-208`
- [C165] Among the statements named in section 4, none relates results to their upstream counterparts
  (no refinement or equality with an OCaml model), and none bounds precision except the exact ones
  listed above; for example `cv_join_sound` would also hold of a function returning `cv_top`.
  `cvalue-verified/rocq/CvalLattice.v:1051-1053` `cvalue-verified/rocq/CvalSpec.v:1099-1105`
- [C166] Float conversions and arithmetic are proved for round-to-nearest-even only (`mode_NE`); other
  rounding modes have no statement. `cvalue-verified/rocq/IvalUnified.v:2781-2783`
  `cvalue-verified/rocq/CvalForwardBackward.v:1982-1993`
- [C167] Callbacks are trusted: the meaning of the `base_is_valid_zero_offset` argument of
  `api_cv_contains_zero_v2`, the `is_local` argument of `api_cv_remove_escaping_locals`, the predicate of
  `api_cv_filter_base` and the `base_env` of `api_assume_comparable` is fixed by the caller, and the
  statements are relative to whatever they return. `cvalue-verified/rocq/CvalApiExt.v:143-145`
  `cvalue-verified/rocq/CvalApi.v:115-118` `cvalue-verified/rocq/CvalApi.v:179-181`
- [C168] Extraction maps `positive`, `Z` and `N` to `Zarith_shim.z`, `nat` to OCaml `int` and
  `comparison` to `int`, and realizes `Z` arithmetic by inlined constants (for example `Z.div` as
  `z_fdiv`, `Z.modulo` as `z_fmod`). `cvalue-verified/rocq/Extract.v:647-667`
  `cvalue-verified/rocq/Extract.v:683-686`
- [C169] Extraction maps Flocq `binary_float` to OCaml `float` (NaN constructor to `Float_shim.f_nan`),
  rounding `mode` to `Float_shim.rmode`, and the `FvalFloat.flt_*` operations to `Float_shim` functions;
  their agreement with the Rocq definitions is outside the proofs of this stage.
  `cvalue-verified/rocq/Extract.v:780-792` `cvalue-verified/rocq/Extract.v:798-826`
- [C170] `IvalUnified.flt32_to_bits` and `flt64_to_bits` are realized with `Int32.bits_of_float` /
  `Int64.bits_of_float` and their inverses, while the Rocq definitions map every NaN to one canonical
  payload (`b32_canon_nan`, `b64_canon_nan`); the extracted functions may give other NaN bit patterns.
  `cvalue-verified/rocq/Extract.v:830-837` `cvalue-verified/rocq/IvalUnified.v:1488-1504`
- [C171] `flt_floor_to_Z`, `flt_ceil_to_Z` and `FvalBits.fb_flt32_to_bits`/`fb_flt64_to_bits` are also
  realized by OCaml code rather than extracted. `cvalue-verified/rocq/Extract.v:838-845`
- [C172] Absent: no soundness statement for `api_iv_is_int`, `api_iv_is_float`,
  `api_cv_cardinal_zero_or_one_v2` and `api_cv_add_untyped_under`, and only well-formedness for
  `api_iv_inject_float32`/`api_iv_inject_float64`; an under-approximation statement for
  `cv_add_untyped_under`, mirroring `iv_add_under_sound`, is not present.
  `cvalue-verified/rocq/Extract.v:611` `cvalue-verified/rocq/IntValExt.v:1230-1233`
- [C173] Absent: no statement covers `CCGarbled` members for the arithmetic and cast operations, and
  none covers the float side (`+0.0`) of integer sets for `iv_add_int` and its siblings, although
  `gamma_ival` gives `ISet` and `ITop` values float members. `cvalue-verified/rocq/CvalTypes.v:210-216`
  `cvalue-verified/rocq/IvalUnified.v:922-929`
