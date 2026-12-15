# Specification digest: `fval-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/fval-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `fval-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage models the floating-point interval functor `Float_interval.Make` as `Fval` instantiates
  it with `Fc_float`; the upstream abstract type is `FRange.t = Itv of F.t * F.t * bool | NaN` with the
  invariant "bounds not NaN, b <= e" written as a comment.
  `upstream:src/kernel/services/abstract_interp/fval.ml:135` `upstream:src/kernel/services/abstract_interp/float_interval.ml:113-120`
- [C2] The Rocq abstract value is `fval prec emax` with constructors `FNaN` (for `NaN`) and
  `FItv lo hi has_nan` (for `Itv (b, e, nan)`), the bounds having type `flt prec emax`.
  `fval-verified/rocq/FvalSpec.v:11-13`
- [C3] `flt prec emax` is Flocq `BinarySingleNaN.binary_float prec emax`, whose NaN constructor carries no
  sign and no payload; the upstream bound type is OCaml `float`.
  `fval-verified/rocq/FvalFloat.v:38` `fval-verified/rocq/FvalFloat.v:204-205` `fval-verified/rocq/Extract.v:371-376` `upstream:src/kernel/services/abstract_interp/fc_float.ml:65-68`
- [C4] The precision is `fprec = Single | Double` with `prec_of` 24/53 and `emax_of` 128/1024; upstream
  also has `Long_Double` and `Real` (non-exact), which are not constructors here, and the `FvalApi` header
  comment says they fall back to native Frama-C.
  `fval-verified/rocq/FvalFloat.v:8-22` `fval-verified/rocq/FvalApi.v:14-20` `upstream:src/kernel/services/abstract_interp/fc_float.ml:39-41`
- [C5] Bottom is a separate wrapper `or_bottom A = Bottom | Value A`, and the three-valued answer type is
  `truth = True | False | Unknown`.
  `fval-verified/rocq/FvalSpec.v:18-28`
- [C6] The exported surface is the 54 `FvalApi` identifiers named in the `Extraction "fval_core_rocq.ml"`
  command. Most instantiate a generic definition at `prec_of p` / `emax_of p` or at the fixed Double
  precision `default_prec` / `default_emax`; the exceptions are `bits_of_float32_list` (typed at Single),
  `bits_of_float64_list` (typed at Double), and `forward_cast` / `backward_cast`, which match on
  `(src, dst)` and pick one of four cast functions.
  `fval-verified/rocq/Extract.v:481-535` `fval-verified/rocq/FvalApi.v:22-23` `fval-verified/rocq/FvalApi.v:29-336`
- [C7] Upstream functions with a same-named Rocq counterpart: `nan`, `inject`, `singleton`,
  `pos_infinity`, `neg_infinity`, `top`, `top_finite`, `is_included`, `join`, `widen`, `narrow`, the
  `contains_*` tests, `is_singleton`, `is_not_nan`, `is_infinite`, `is_finite`, `is_negative`,
  `backward_is_*`, `has_greater_min_bound`, `has_smaller_max_bound`, `forward_comp`,
  `backward_comp_left_true/false`, `floor`, `ceil`, `trunc`, `round`, `neg`, `abs`, `add`, `sub`, `mul`,
  `div`, `backward_add`, `backward_sub`, `sqrt`, `forward_cast`, `backward_cast`, `cast_int_to_float`,
  `bits_of_float64_list`, `bits_of_float32_list`, `subdivide`.
  `upstream:src/kernel/services/abstract_interp/float_interval.ml:213-244` `upstream:src/kernel/services/abstract_interp/float_interval.ml:297-344` `upstream:src/kernel/services/abstract_interp/float_interval.ml:350-492` `upstream:src/kernel/services/abstract_interp/float_interval.ml:516-534` `upstream:src/kernel/services/abstract_interp/float_interval.ml:635-646` `upstream:src/kernel/services/abstract_interp/float_interval.ml:663-771` `upstream:src/kernel/services/abstract_interp/float_interval.ml:809-817` `upstream:src/kernel/services/abstract_interp/float_interval.ml:850-860` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1081-1156` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1194-1227`
- [C8] `next_float_frama` / `prev_float_frama` are `flt_next_frama` / `flt_prev_frama`, whose comment names
  `Fval.F.next_float` / `prev_float` (the module-local `F` of `fval.ml`), not `Fc_float.next_float`.
  `fval-verified/rocq/FvalApi.v:310-318` `fval-verified/rocq/FvalExt.v:149-164` `upstream:src/kernel/services/abstract_interp/fval.ml:112-132`
- [C9] `cast_float_to_int` corresponds to `Ival.cast_float_to_int_non_nan`; the Rocq function takes an
  `fval` plus `signed` and `size` and returns `or_bottom (Z * Z)`, while upstream takes and returns an
  `Ival.t`.
  `fval-verified/rocq/FvalCast.v:652-670` `upstream:src/kernel/services/abstract_interp/ival.ml:766-799`
- [C10] Left out: the transcendental and other operations of `Float_interval` (for example `exp`, `log`,
  `log10`) have no exported counterpart.
  `upstream:src/kernel/services/abstract_interp/float_interval.ml:827-846` `fval-verified/rocq/Extract.v:481-535`
- [C11] Left out: the `Kernel.fatal` checks of `FRange.inject` and of `Fval.check_representability`; Rocq
  `inject` returns `Bottom` on a NaN bound or `lo > hi` and has no representability check.
  `fval-verified/rocq/FvalSpec.v:73-77` `upstream:src/kernel/services/abstract_interp/float_interval.ml:124-128` `upstream:src/kernel/services/abstract_interp/fval.ml:148-158`
- [C12] Widening hints are a Rocq `list` searched by `nearest_le_flt` / `nearest_ge_flt` (NaN hints
  skipped), where upstream uses a `Datatype.Float.Set.t` searched with `find_last_opt` / `find_first_opt`.
  `fval-verified/rocq/FvalLattice.v:225-263` `upstream:src/kernel/services/abstract_interp/fc_float.ml:108-120`
- [C13] The Rocq `relation = Lt | Le | Gt | Ge | Eq | Ne` stands for the Cil relations matched by
  upstream `forward_comp`.
  `fval-verified/rocq/FvalFloat.v:42-43` `upstream:src/kernel/services/abstract_interp/float_interval.ml:516-527`

## 2. Concretisation

- [C14] `gamma v x` is a match: for `FNaN` it is `flt_is_nan x = true`; for `FItv lo hi has_nan` it is
  `has_nan = true` when x is NaN and `flt_le lo x /\ flt_le x hi` otherwise.
  `fval-verified/rocq/FvalSpec.v:38-44`
- [C15] `flt_le x y` requires both operands non-NaN and `flt_total_compare x y <> Gt`.
  `fval-verified/rocq/FvalFloat.v:376-379`
- [C16] `flt_total_compare` puts NaN below everything, then `-inf`, negative finites, `-0`, `+0`,
  positive finites, `+inf`; `-0 < +0`, so `FItv +0 +0 _` does not contain `-0`.
  `fval-verified/rocq/FvalFloat.v:313-350`
- [C17] `flt` has one NaN value (`B754_nan` takes no argument), so `gamma FNaN` holds of exactly one
  concrete value.
  `fval-verified/rocq/FvalFloat.v:204-205` `fval-verified/rocq/FvalSpec.v:40`
- [C18] A search of the `.v` files for definitions whose name contains `gamma` found `gamma` on `fval`
  and the bridge's `gamma_cc64` / `gamma_cc32`, which are `gamma` composed with `Binary.B2BSN`; none
  takes an `or_bottom`. `Bottom` is read only through statement shapes such as
  `exists v, narrow ... = Value v /\ gamma v x`, which make it stand for an empty set of results. The
  bit-pattern lists have their own membership predicate `in_z_ranges`.
  `fval-verified/rocq/FvalSpec.v:18-20` `fval-verified/rocq/FvalSpec.v:38-44` `fval-verified/rocq/FvalCompCertBridge.v:32-36` `fval-verified/rocq/FvalLattice.v:164-168` `fval-verified/rocq/FvalBits.v:126-127`
- [C19] Top is `FvalSpec.top = FItv -inf +inf true`; `top_sound` states `gamma top x` for every x under
  `1 < prec < emax`.
  `fval-verified/rocq/FvalSpec.v:79-80` `fval-verified/rocq/FvalSpec.v:325-326`
- [C20] `top_finite` is `FItv min_fin max_fin false`, and `top_finite_sound` is an iff with
  `flt_is_finite x = true`.
  `fval-verified/rocq/FvalSpec.v:82-84` `fval-verified/rocq/FvalSpec.v:345-346`
- [C21] Branches that hold of every input: the `Unknown => Logic.True` branch of `is_finite_sound`,
  `is_infinite_sound`, `is_not_nan_sound`, `is_negative_sound` and `forward_comp_sound`.
  `fval-verified/rocq/FvalSpec.v:412-418` `fval-verified/rocq/FvalSpec.v:458-464` `fval-verified/rocq/FvalSpec.v:495-500` `fval-verified/rocq/FvalSpec.v:508-514` `fval-verified/rocq/FvalBackward.v:458-465`
- [C22] `wf_nonempty` (a wf value has some x in its concretisation, under `1 < prec < emax`) is a Lemma
  and is not in the `Print Assumptions` list.
  `fval-verified/rocq/FvalSpec.v:46-48` `fval-verified/rocq/Extract.v:18-50`
- [C23] The constants are pinned by iff statements: `nan_sound` (x is NaN), `pos_infinity_sound`
  (`x = +inf`), `neg_infinity_sound` (`x = -inf`), `singleton_sound` (`y = x`).
  `fval-verified/rocq/FvalSpec.v:195-196` `fval-verified/rocq/FvalSpec.v:206-208` `fval-verified/rocq/FvalSpec.v:226-228` `fval-verified/rocq/FvalSpec.v:248-250`
- [C24] `singleton` of a NaN returns `FNaN` rather than an interval.
  `fval-verified/rocq/FvalSpec.v:69-71`

## 3. Well-formedness

- [C25] `wf FNaN` is `True`; `wf (FItv lo hi _)` is `flt_le lo hi`, which unfolds to three clauses: lo is
  not NaN, hi is not NaN, and `flt_total_compare lo hi <> Gt`.
  `fval-verified/rocq/FvalSpec.v:32-36` `fval-verified/rocq/FvalFloat.v:376-379`
- [C26] `wf` puts no constraint on `has_nan`, and none on the bounds beyond the three clauses; the
  precision is carried by the Rocq type of the bounds only, which extraction maps to `float` for every
  precision.
  `fval-verified/rocq/FvalSpec.v:32-36` `fval-verified/rocq/Extract.v:371`
- [C27] Preservation is proved for the constructors: `nan_wf`, `pos_infinity_wf`, `neg_infinity_wf`,
  `singleton_wf`, `inject_wf` (on a `Value`), `top_wf`, `top_finite_wf`, and for the helpers `add_nan_wf`,
  `add_pos_infinity_wf`, `add_neg_infinity_wf`.
  `fval-verified/rocq/FvalSpec.v:192` `fval-verified/rocq/FvalSpec.v:199-200` `fval-verified/rocq/FvalSpec.v:219-220` `fval-verified/rocq/FvalSpec.v:239-240` `fval-verified/rocq/FvalSpec.v:263-265` `fval-verified/rocq/FvalSpec.v:318-319` `fval-verified/rocq/FvalSpec.v:334-335` `fval-verified/rocq/FvalSpec.v:355-356` `fval-verified/rocq/FvalSpec.v:368-369` `fval-verified/rocq/FvalSpec.v:390-391`
- [C28] Lattice: `join_wf`, `narrow_wf` (on a `Value`) and `widen_wf`; `widen_wf` takes the proofs
  `Hprec`, `Hmax` as arguments instead of `1 < prec < emax` premises.
  `fval-verified/rocq/FvalLattice.v:77-79` `fval-verified/rocq/FvalLattice.v:145-148` `fval-verified/rocq/FvalLattice.v:395-396`
- [C29] Arithmetic: `neg_wf`, `abs_wf` (with `1 < prec < emax`), and `floor_wf`, `ceil_wf`, `trunc_wf`,
  `round_wf`, `sqrt_wf`, `add_wf`, `sub_wf`, `mul_wf`, `div_wf`.
  `fval-verified/rocq/FvalArith.v:66-68` `fval-verified/rocq/FvalArith.v:133-135` `fval-verified/rocq/FvalArith.v:245-275` `fval-verified/rocq/FvalArith.v:298-299` `fval-verified/rocq/FvalArith.v:435-436` `fval-verified/rocq/FvalArith.v:630-631` `fval-verified/rocq/FvalArith.v:1125-1126` `fval-verified/rocq/FvalArith.v:1398-1399`
- [C30] Backward: `backward_comp_left_true_wf`, `backward_comp_left_false_wf`, `backward_is_nan_wf`,
  `backward_is_infinite_wf`, `backward_is_finite_wf`, and `backward_add_wf` / `backward_sub_wf`, which
  assume `wf left` and `wf right` but not `wf result`.
  `fval-verified/rocq/FvalBackward.v:922-925` `fval-verified/rocq/FvalBackward.v:938-941` `fval-verified/rocq/FvalBackward.v:1089-1090` `fval-verified/rocq/FvalBackward.v:1110-1111` `fval-verified/rocq/FvalBackward.v:1160-1161` `fval-verified/rocq/FvalBackward.v:1308-1311` `fval-verified/rocq/FvalBackward.v:1325-1328`
- [C31] Casts and extensions: `forward_cast_wf`, `backward_cast_wf` (dispatched over the four
  `(src, dst)` pairs), `widen_hints_wf`, `fval_subdivide_wf`.
  `fval-verified/rocq/FvalApi.v:254-255` `fval-verified/rocq/FvalApi.v:274-275` `fval-verified/rocq/FvalExt.v:536-537` `fval-verified/rocq/FvalExt.v:777-780`
- [C32] `cast_int_to_float_wf` has the premise `lo <= hi` when both bounds are `Some`; the Rocq function
  itself does not test it, while upstream ends in `FRange.inject`, which calls `Kernel.fatal` when
  `min > max`.
  `fval-verified/rocq/FvalCast.v:571-590` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1106-1119` `upstream:src/kernel/services/abstract_interp/float_interval.ml:124-127`
- [C33] Most soundness statements assume `wf` of every abstract input, for example `add_sound`,
  `narrow_sound`, and `backward_add_sound`, which also assumes `wf result`; no statement shows that the
  callers of the extracted functions supply wf values.
  `fval-verified/rocq/FvalArith.v:522-525` `fval-verified/rocq/FvalLattice.v:164-168` `fval-verified/rocq/FvalBackward.v:1906-1912`
- [C34] Statements with no `wf` premise include `is_not_nan_sound`, `contains_nan_sound`,
  `add_nan_sound`, `backward_is_nan_sound`, `forward_cast_sound`, `backward_cast_id_sound`,
  `cast_int_to_float_sound` and `cast_float_to_int_wf`.
  `fval-verified/rocq/FvalSpec.v:495-500` `fval-verified/rocq/FvalSpec.v:634-635` `fval-verified/rocq/FvalSpec.v:361-362` `fval-verified/rocq/FvalBackward.v:1096-1099` `fval-verified/rocq/FvalApi.v:264-265` `fval-verified/rocq/FvalCast.v:563-564` `fval-verified/rocq/FvalCast.v:599-603` `fval-verified/rocq/FvalCast.v:685-687`
- [C35] For the bit-pattern lists, "wf" is a separate property: every pair lies in
  `[min_int, max_int]` and is ordered; pairwise disjointness is a further theorem.
  `fval-verified/rocq/FvalBits.v:428-431` `fval-verified/rocq/FvalBits.v:469-470` `fval-verified/rocq/FvalBits.v:671-674` `fval-verified/rocq/FvalBits.v:712-713`
- [C36] `cast_float_to_int_wf` states that a `Value (lo, hi)` result has `0 < size` and
  `min_int <= lo <= hi <= max_int`, with no premise on `v`.
  `fval-verified/rocq/FvalCast.v:685-687`

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C37] `nan`: `nan_wf`, `nan_sound` (exact iff with `flt_is_nan`); the exported `FvalApi.nan` is typed
  at Double.
  `fval-verified/rocq/FvalApi.v:29-30` `fval-verified/rocq/FvalSpec.v:192-196` `fval-verified/rocq/Extract.v:19-20`
- [C38] `pos_infinity`, `neg_infinity`: `*_wf` and `*_sound`, exact iff with `x = +inf` / `x = -inf`,
  premises `1 < prec < emax`.
  `fval-verified/rocq/FvalApi.v:32-36` `fval-verified/rocq/FvalSpec.v:199-208` `fval-verified/rocq/FvalSpec.v:219-228` `fval-verified/rocq/Extract.v:21-24`
- [C39] `singleton`: `singleton_wf`, `singleton_sound`, exact iff `y = x`.
  `fval-verified/rocq/FvalApi.v:38-40` `fval-verified/rocq/FvalSpec.v:239-250` `fval-verified/rocq/Extract.v:25-26`
- [C40] `inject`: `inject_wf` (on a `Value`), `inject_sound` (exact iff on a `Value`), and
  `inject_bottom_spec` (exact iff: `Bottom` exactly when a bound is NaN or `hi < lo`).
  `fval-verified/rocq/FvalApi.v:42-45` `fval-verified/rocq/FvalSpec.v:263-296` `fval-verified/rocq/Extract.v:27-29`
- [C41] `top`, `top_finite`: `top_wf`, `top_sound` (holds of every x), `top_finite_wf`,
  `top_finite_sound` (exact iff `flt_is_finite`).
  `fval-verified/rocq/FvalApi.v:47-51` `fval-verified/rocq/FvalSpec.v:318-346` `fval-verified/rocq/Extract.v:30-33`
- [C42] `is_included`: `is_included_sound` and `is_included_complete` together give, for wf inputs,
  `is_included v1 v2 = true` exactly when `gamma v1` is a subset of `gamma v2` (exact).
  `fval-verified/rocq/FvalApi.v:53-54` `fval-verified/rocq/FvalLattice.v:19-23` `fval-verified/rocq/FvalLattice.v:37-41` `fval-verified/rocq/Extract.v:53-54`
- [C43] `join`: `join_wf`, `join_sound` (over-approximation of the union); no statement says the join
  is least.
  `fval-verified/rocq/FvalApi.v:56-58` `fval-verified/rocq/FvalLattice.v:77-79` `fval-verified/rocq/FvalLattice.v:88-91` `fval-verified/rocq/Extract.v:55-56`
- [C44] `narrow`: `narrow_wf`, `narrow_sound` (every x of both inputs is in a `Value` result) and
  `narrow_complete` (every x of a `Value` result is in both inputs): an exact meet.
  `fval-verified/rocq/FvalApi.v:60-62` `fval-verified/rocq/FvalLattice.v:145-148` `fval-verified/rocq/FvalLattice.v:164-168` `fval-verified/rocq/FvalLattice.v:193-197` `fval-verified/rocq/Extract.v:57-59`
- [C45] `widen`: `widen_wf`, `widen_sound` (over-approximation of the union of both arguments, no
  inclusion premise); no termination or stabilisation statement.
  `fval-verified/rocq/FvalApi.v:64-66` `fval-verified/rocq/FvalLattice.v:395-396` `fval-verified/rocq/FvalLattice.v:420-422` `fval-verified/rocq/Extract.v:60-61`
- [C46] `is_finite`, `is_infinite`, `is_not_nan`, `is_negative`: `*_sound` of shape "`True` -> property
  for every x in gamma, `False` -> its negation, `Unknown` -> nothing" (over-approximation, no precision
  claim); `is_not_nan_sound` has no premise at all.
  `fval-verified/rocq/FvalApi.v:68-78` `fval-verified/rocq/FvalSpec.v:412-418` `fval-verified/rocq/FvalSpec.v:458-464` `fval-verified/rocq/FvalSpec.v:495-500` `fval-verified/rocq/FvalSpec.v:508-514` `fval-verified/rocq/Extract.v:40-43`
- [C47] `is_negative_sound` reads "negative" as "non-NaN with sign bit set", so its `True` branch covers
  `-0` and `-inf`, and its `False` branch "non-NaN with sign bit clear" covers `+0`.
  `fval-verified/rocq/FvalSpec.v:134-142` `fval-verified/rocq/FvalSpec.v:508-514`
- [C48] `contains_pos_zero`, `contains_neg_zero`, `contains_pos_infinity`, `contains_neg_infinity`,
  `contains_nan`: exact iff with `gamma v` at that one value; `contains_a_zero`: iff `gamma` at `-0` or at
  `+0`; `contains_non_zero`: iff some x in gamma differs from both zeros (a NaN counts).
  `fval-verified/rocq/FvalApi.v:80-99` `fval-verified/rocq/FvalSpec.v:535-537` `fval-verified/rocq/FvalSpec.v:546-548` `fval-verified/rocq/FvalSpec.v:557-560` `fval-verified/rocq/FvalSpec.v:568-571` `fval-verified/rocq/FvalSpec.v:608-623` `fval-verified/rocq/FvalSpec.v:634-635` `fval-verified/rocq/Extract.v:44-50`
- [C49] `neg`, `abs`: `*_wf`, `*_sound` of shape `gamma v x -> gamma (op v) (flt_op x)`
  (over-approximation), premises `1 < prec < emax`; `FvalApi.neg` is typed at Double, `FvalApi.abs` takes
  `p`.
  `fval-verified/rocq/FvalApi.v:105-111` `fval-verified/rocq/FvalArith.v:66-77` `fval-verified/rocq/FvalArith.v:133-135` `fval-verified/rocq/FvalArith.v:151-154` `fval-verified/rocq/Extract.v:64-67`
- [C50] `floor`, `ceil`, `trunc`, `round`: `*_wf`, `*_sound` (over-approximation) against the stage's own
  `flt_floor`, `flt_ceil`, `flt_trunc`, `flt_round`.
  `fval-verified/rocq/FvalApi.v:133-147` `fval-verified/rocq/FvalArith.v:245-279` `fval-verified/rocq/Extract.v:68-75`
- [C51] `sqrt`: `sqrt_wf`, `sqrt_sound` (over-approximation) against `flt_sqrt ... mode_NE x`.
  `fval-verified/rocq/FvalApi.v:129-131` `fval-verified/rocq/FvalArith.v:298-299` `fval-verified/rocq/FvalArith.v:319-322` `fval-verified/rocq/Extract.v:76-77`
- [C52] `add`, `sub`, `mul`, `div`: `*_wf`, `*_sound` of shape
  `gamma v1 x -> gamma v2 y -> gamma (op v1 v2) (flt_op ... mode_NE x y)` (over-approximation), for
  round-to-nearest-even only.
  `fval-verified/rocq/FvalApi.v:113-127` `fval-verified/rocq/FvalArith.v:435-436` `fval-verified/rocq/FvalArith.v:522-525` `fval-verified/rocq/FvalArith.v:630-640` `fval-verified/rocq/FvalArith.v:1125-1135` `fval-verified/rocq/FvalArith.v:1398-1408` `fval-verified/rocq/Extract.v:78-85`
- [C53] `forward_comp`: `forward_comp_sound` (`True` / `False` fix `flt_rel_eval op x y` for every pair,
  `Unknown` claims nothing); `FvalApi.forward_comp` is typed at Double.
  `fval-verified/rocq/FvalApi.v:153-155` `fval-verified/rocq/FvalBackward.v:458-465` `fval-verified/rocq/Extract.v:88`
- [C54] `flt_rel_eval` is the IEEE relation: on an unordered pair (a NaN operand) only `Ne` is true, and
  two zeros compare `Eq`.
  `fval-verified/rocq/FvalFloat.v:813-838` `fval-verified/rocq/FvalBackward.v:174-187`
- [C55] `backward_comp_left_true`, `backward_comp_left_false`: `*_wf` and `*_sound`: if x is in `gamma v1`,
  y in `gamma v2` and the relation holds (resp. fails) on `(x, y)`, the result is `Value v1'` with x in
  `gamma v1'` (over-approximation of the reduced left operand; the right operand is not reduced).
  `fval-verified/rocq/FvalApi.v:157-167` `fval-verified/rocq/FvalBackward.v:922-925` `fval-verified/rocq/FvalBackward.v:938-941` `fval-verified/rocq/FvalBackward.v:1003-1007` `fval-verified/rocq/FvalBackward.v:1020-1024` `fval-verified/rocq/Extract.v:89-92`
- [C56] `backward_is_nan`, `backward_is_infinite`, `backward_is_finite`: `*_wf` and `*_sound`: x in
  `gamma v` with the predicate of x equal to `positive` gives a `Value` containing x (over-approximation);
  `backward_is_nan_sound` has no wf premise, and `FvalApi.backward_is_nan` is typed at Double.
  `fval-verified/rocq/FvalApi.v:169-184` `fval-verified/rocq/FvalBackward.v:1089-1099` `fval-verified/rocq/FvalBackward.v:1110-1127` `fval-verified/rocq/FvalBackward.v:1160-1177` `fval-verified/rocq/Extract.v:93-98`
- [C57] `backward_add`, `backward_sub`: `*_wf` and `*_sound`; the latter assume wf of `left`, `right` and
  `result`, x in `left`, y in `right`, and the NE sum (resp. difference) of x and y in `result`, and
  conclude `Value (l', r')` with x in `l'` and y in `r'` (over-approximation).
  `fval-verified/rocq/FvalApi.v:186-196` `fval-verified/rocq/FvalBackward.v:1906-1912` `fval-verified/rocq/FvalBackward.v:1932-1938` `fval-verified/rocq/Extract.v:99-102`
- [C58] `forward_cast`: `forward_cast_wf` and `forward_cast_sound`,
  `gamma v x -> gamma (forward_cast src dst v) (flt_cast_prec src dst x)` with no wf premise;
  `flt_cast_prec` is the identity when `src = dst` and `flt_conv ... mode_NE` otherwise.
  `fval-verified/rocq/FvalApi.v:239-265` `fval-verified/rocq/Extract.v:180-181`
- [C59] `backward_cast`: `backward_cast_wf` and `backward_cast_sound`,
  `wf v -> gamma v (flt_cast_prec src dst x) -> exists v', backward_cast src dst v = Value v' /\ gamma v' x`
  (over-approximation of the pre-image).
  `fval-verified/rocq/FvalApi.v:274-286` `fval-verified/rocq/Extract.v:182-183`
- [C60] `cast_int_to_float`: `cast_int_to_float_wf` (premise `lo <= hi`) and `cast_int_to_float_sound`:
  every integer z within the optional bounds has `flt_of_Z ... mode_NE z` in the result
  (over-approximation).
  `fval-verified/rocq/FvalApi.v:226-229` `fval-verified/rocq/FvalCast.v:585-590` `fval-verified/rocq/FvalCast.v:599-603` `fval-verified/rocq/Extract.v:125-126`
- [C61] `cast_float_to_int`: `cast_float_to_int_wf` and `cast_float_to_int_sound`, with premises
  `1 < prec < emax`, `0 < size`, wf v, x in gamma v, `flt_trunc_to_Z x = Some z`, and
  `min_int <= z <= max_int`; the conclusion is a `Value (lo, hi)` with `lo <= z <= hi`. Values whose
  truncation is infinite, NaN or out of range are outside the statement.
  `fval-verified/rocq/FvalApi.v:231-233` `fval-verified/rocq/FvalCast.v:685-687` `fval-verified/rocq/FvalCast.v:710-718` `fval-verified/rocq/Extract.v:109-110`
- [C62] `is_singleton`: `is_singleton_sound`, exact iff "gamma v is one value" for wf v; typed at Double
  in `FvalApi`.
  `fval-verified/rocq/FvalApi.v:299-300` `fval-verified/rocq/FvalExt.v:21-24` `fval-verified/rocq/Extract.v:143`
- [C63] `has_greater_min_bound`, `has_smaller_max_bound`: no statement about concrete values; the
  `*_spec` theorems relate the result to `flt_lt` / equality of the lower (resp. upper) bounds and fix the
  answers involving `FNaN`, and `*_antisym` states `CompOpp` symmetry.
  `fval-verified/rocq/FvalApi.v:302-308` `fval-verified/rocq/FvalExt.v:75-85` `fval-verified/rocq/FvalExt.v:101-103` `fval-verified/rocq/FvalExt.v:112-122` `fval-verified/rocq/FvalExt.v:138-140` `fval-verified/rocq/Extract.v:144-147`
- [C64] `next_float_frama`, `prev_float_frama`: no abstract-value statement (they map floats to floats);
  the audited theorems are point equations (infinities unchanged, both zeros to `+min_sub` /
  `-min_sub`), strict increase / decrease on finite x in both orders, and adjacency against the IEEE
  order. No audited theorem covers a NaN argument.
  `fval-verified/rocq/FvalApi.v:310-318` `fval-verified/rocq/FvalExt.v:166-233` `fval-verified/rocq/FvalExt.v:267-271` `fval-verified/rocq/FvalExt.v:279-282` `fval-verified/rocq/FvalExt.v:317-321` `fval-verified/rocq/Extract.v:148-159`
- [C65] `widen_hints`: `widen_hints_wf`, `widen_hints_sound` (over-approximation of the union) and
  `widen_hints_included` (both arguments included in the result); the Single branch is also audited as
  `widen_hints_single_wf` / `widen_hints_single_sound`.
  `fval-verified/rocq/FvalApi.v:320-323` `fval-verified/rocq/FvalExt.v:471-472` `fval-verified/rocq/FvalExt.v:502-505` `fval-verified/rocq/FvalExt.v:536-557` `fval-verified/rocq/Extract.v:160-164`
- [C66] `subdivide`: `fval_subdivide_wf`, `fval_subdivide_sound` (exact: `gamma v` is the union of the two
  pieces), `fval_subdivide_disjoint`, `fval_subdivide_progress` (each piece has a value the other lacks),
  and `fval_subdivide_none_iff` (`None` exactly on `is_singleton`).
  `fval-verified/rocq/FvalApi.v:325-328` `fval-verified/rocq/FvalExt.v:777-820` `fval-verified/rocq/Extract.v:165-169`
- [C67] `bits_of_float32_list`, `bits_of_float64_list`: `*_wf`, `*_disjoint`, and `*_sound`, which for wf
  v and `0 <= u < fb32_mod_bits` (resp. `fb64_mod_bits`) states
  `gamma v (fb_flt32_of_bits u) <-> in_z_ranges (bits_of_float32_list v) (fb_sbits32 u)` and its 64-bit
  analogue (exact).
  `fval-verified/rocq/FvalApi.v:330-336` `fval-verified/rocq/FvalBits.v:507-510` `fval-verified/rocq/FvalBits.v:750-753` `fval-verified/rocq/Extract.v:172-177`
- [C68] The premises `1 < prec` and `prec < emax` appear in many statements; `FvalApi` discharges them with
  `prec_of_gt_1` and `prec_of_lt_emax` for both precisions.
  `fval-verified/rocq/FvalFloat.v:24-28` `fval-verified/rocq/FvalApi.v:50-51`
- [C69] No statement depends on a section hypothesis: a search of the `.v` files for `Section`,
  `Variable`, `Hypothesis`, `Context`, `Parameter`, `Axiom`, `Conjecture`, `Admitted` and `admit` found only
  the word "Axiom" in a comment.
  `fval-verified/rocq/Extract.v:10-16`
- [C70] The audit comment says discrete theorems must print "Closed under the global context" and
  Flocq-backed ones may use four `Stdlib.Reals` axioms; no build was run for this digest, so no output is
  stated.
  `fval-verified/rocq/Extract.v:14-15`
- [C71] The audit also covers definitions that are not exported: `add_nan`, `add_pos_infinity`,
  `add_neg_infinity`, and the `*_gen`, `*_s2d`, `*_d2s`, `*_id` cast statements.
  `fval-verified/rocq/Extract.v:34-39` `fval-verified/rocq/Extract.v:105-124` `fval-verified/rocq/Extract.v:481-535`
- [C72] The audit covers a CompCert bridge: `gamma_cc64` / `gamma_cc32` transport `gamma` along
  `Binary.B2BSN`, and its theorems restate the forward, comparison, backward, cast, bit and subdivision
  statements for CompCert `Float` / `Float32` operations.
  `fval-verified/rocq/FvalCompCertBridge.v:32-46` `fval-verified/rocq/FvalCompCertBridge.v:536-590` `fval-verified/rocq/Extract.v:186-239`
- [C73] The bridge states Single `neg` and `forward_comp` against `FvalArith.neg (prec_of Single)` and
  `FvalBackward.forward_comp (prec_of Single)`, not against the exported `FvalApi.neg` /
  `FvalApi.forward_comp`, which are typed at Double.
  `fval-verified/rocq/FvalCompCertBridge.v:592-598` `fval-verified/rocq/FvalCompCertBridge.v:692-707` `fval-verified/rocq/FvalApi.v:105-107` `fval-verified/rocq/FvalApi.v:153-155`
- [C74] The bridge's integer conversions take the C conversion as premise: `compcert_float_to_int_sound`
  assumes `Float.to_int x = Some n` and concludes the result range contains `Int.signed n`; the `of_int`
  theorems carry the optional-bound premises of `cast_int_to_float_sound`.
  `fval-verified/rocq/FvalCompCertBridge.v:865-913`
- [C75] Two audit-count comments disagree with the lists under them: "NegativeWitnesses (10 theorems" over
  12 entries, and "48 upstream CompCert 3.18 bridge theorems" over 54 entries (the bridge header lists 48
  and the 6 more are the bit and subdivision theorems).
  `fval-verified/rocq/Extract.v:128-140` `fval-verified/rocq/Extract.v:185-239` `fval-verified/rocq/FvalCompCertBridge.v:7-19` `fval-verified/rocq/FvalCompCertBridge.v:1087-1155`

## 5. Fidelity to upstream

- [C76] `is_included` is a transcription: `FNaN` is included in an interval iff its nan flag is set, and
  intervals compare bounds by the total order with `not n1 || n2`.
  `fval-verified/rocq/FvalLattice.v:8-17` `upstream:src/kernel/services/abstract_interp/float_interval.ml:297-303`
- [C77] `join` is a transcription, including `FNaN` joined with an interval giving that interval with the
  nan flag set.
  `fval-verified/rocq/FvalLattice.v:68-75` `upstream:src/kernel/services/abstract_interp/float_interval.ml:305-311`
- [C78] `narrow` is a paraphrase of `meet`: Rocq tests `max lo <= min hi` where upstream tests
  `b2 <= e1 && b1 <= e2`; for wf inputs the two tests agree. The NaN cases match.
  `fval-verified/rocq/FvalLattice.v:131-143` `upstream:src/kernel/services/abstract_interp/float_interval.ml:326-344`
- [C79] `contains_pos_zero`, `contains_neg_zero`, `contains_pos_infinity`, `contains_neg_infinity`,
  `contains_nan`, `is_singleton`, `is_not_nan`, `is_infinite`, `is_finite` and `is_negative` are
  transcriptions (total-order equality and `flt_sign` in place of `Cmp.equal`, `Cmp.is_*_infinity` and
  `F.is_negative`).
  `fval-verified/rocq/FvalSpec.v:106-188` `fval-verified/rocq/FvalExt.v:15-19` `upstream:src/kernel/services/abstract_interp/float_interval.ml:350-443`
- [C80] `contains_a_zero` and `contains_non_zero` are paraphrases: Rocq tests the total order against
  `-0` and `+0`, upstream uses IEEE comparisons with `+0`.
  `fval-verified/rocq/FvalSpec.v:160-170` `upstream:src/kernel/services/abstract_interp/float_interval.ml:357-365`
- [C81] `backward_is_nan` and `backward_is_infinite` are transcriptions; `backward_is_finite` drops
  upstream's first test (`b = e` and infinite -> `Bottom`) and always narrows with `top_finite` on the
  positive side.
  `fval-verified/rocq/FvalBackward.v:1049-1087` `upstream:src/kernel/services/abstract_interp/float_interval.ml:445-478`
- [C82] `forward_eq`, `forward_le`, `forward_lt` and `forward_comp` are transcriptions using IEEE
  comparisons, including the NaN operand case and the nan-flag weakening.
  `fval-verified/rocq/FvalBackward.v:276-315` `upstream:src/kernel/services/abstract_interp/float_interval.ml:498-534`
- [C83] `has_greater_min_bound` and `has_smaller_max_bound` are transcriptions, with `comparison`
  extracted to `int` 0 / -1 / 1.
  `fval-verified/rocq/FvalExt.v:59-73` `upstream:src/kernel/services/abstract_interp/float_interval.ml:480-492` `fval-verified/rocq/Extract.v:266-268`
- [C84] `backward_le_aux` / `backward_ge_aux` build `FItv b1 e2 false` (resp. `FItv b2 e1 false`) where
  upstream calls `inject_after_tighten`, which first rounds the bounds with `round_to_precision`; that
  rounding acts only for Single.
  `fval-verified/rocq/FvalBackward.v:507-532` `upstream:src/kernel/services/abstract_interp/float_interval.ml:130-134` `upstream:src/kernel/services/abstract_interp/float_interval.ml:538-573` `upstream:src/kernel/services/abstract_interp/fc_float.ml:43-48`
- [C85] `backward_lt` / `backward_gt` keep only upstream's `F.is_exact prec || Cmp.equal b1 e1` branch;
  `is_exact` holds for Single and Double, so the dropped branch serves `Long_Double` and `Real`.
  `fval-verified/rocq/FvalBackward.v:518-521` `fval-verified/rocq/FvalBackward.v:534-537` `upstream:src/kernel/services/abstract_interp/float_interval.ml:551-560` `upstream:src/kernel/services/abstract_interp/float_interval.ml:576-583` `upstream:src/kernel/services/abstract_interp/fc_float.ml:39-41`
- [C86] In the `Ne` case, Rocq tests `flt_ieee_eqb b2 e2` and ignores the right operand's nan flag,
  where upstream tests `is_a_zero f2'` and then `is_singleton f2'`; the other cases and the NaN wrappers
  `backward_comp_no_nan` / `backward_comp_with_nan` follow upstream, and `backward_comp_left_false` uses
  the stage's `opposite_rel` where upstream calls `Logic_utils.opposite_relation`.
  `fval-verified/rocq/FvalBackward.v:164-172` `fval-verified/rocq/FvalBackward.v:539-603` `upstream:src/kernel/services/abstract_interp/float_interval.ml:586-646`
- [C87] `flt_next_ieee` / `flt_prev_ieee` follow `Cmp.next_float_ieee` / `prev_float_ieee` (a zero of the
  wrong sign is replaced first), and `flt_next` maps `-0` to `+0` by rank, as `Fc_float.next_float` does.
  `fval-verified/rocq/FvalFloat.v:391-400` `fval-verified/rocq/FvalFloat.v:994-1018` `upstream:src/kernel/services/abstract_interp/float_interval.ml:101-109` `upstream:src/kernel/services/abstract_interp/fc_float.ml:92-106`
- [C88] `floor`, `ceil`, `trunc`, `round` transcribe `t >> F.floor` etc. (both bounds, nan flag kept);
  `neg` is a transcription; `abs` is a paraphrase that branches on the sign bits of the bounds instead of
  `contains +0`.
  `fval-verified/rocq/FvalArith.v:60-64` `fval-verified/rocq/FvalArith.v:90-102` `fval-verified/rocq/FvalArith.v:200-223` `upstream:src/kernel/services/abstract_interp/float_interval.ml:659-681`
- [C89] `sqrt` is a paraphrase in the total order: `FNaN` when `hi < -0`, nan flag added when `lo < -0`,
  lower bound `max lo -0`, both bounds rounded with `mode_NE` (upstream's `approx` uses `Near` for exact
  precisions).
  `fval-verified/rocq/FvalArith.v:285-296` `upstream:src/kernel/services/abstract_interp/float_interval.ml:827-832` `upstream:src/kernel/services/abstract_interp/float_interval.ml:850-860`
- [C90] `add`, `mul` and `div` are different algorithms: Rocq `add` special-cases infinite bounds with
  boolean flags, and `mul` / `div` split each operand by sign into quadrants and join the results, while
  upstream evaluates the four bound pairs in `monotonic`, re-evaluates near NaN-producing infinite bounds,
  and adds NaN and infinities afterwards. No statement relates the two results.
  `fval-verified/rocq/FvalArith.v:372-397` `fval-verified/rocq/FvalArith.v:714-757` `fval-verified/rocq/FvalArith.v:1121-1123` `fval-verified/rocq/FvalArith.v:1394-1396` `upstream:src/kernel/services/abstract_interp/float_interval.ml:701-771`
- [C91] Rocq `sub` is `add v1 (neg v2)`, upstream `sub` is `monotonic F.sub`.
  `fval-verified/rocq/FvalArith.v:626-628` `upstream:src/kernel/services/abstract_interp/float_interval.ml:746-747`
- [C92] `forward_cast` is a transcription (both bounds rounded to `dst` to nearest), dispatched on
  `(src, dst)`; upstream ignores `src`.
  `fval-verified/rocq/FvalApi.v:202-212` `fval-verified/rocq/FvalCast.v:11-31` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1081-1085`
- [C93] The `backward_cast` case `src = Single, dst = Double` transcribes upstream's `cmp < 0` branch,
  `inject_after_tighten` (lower bound rounded up, upper rounded down, `FNaN` if empty with nan, else
  `Bottom`).
  `fval-verified/rocq/FvalCast.v:199-214` `upstream:src/kernel/services/abstract_interp/float_interval.ml:130-134` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1088-1093`
- [C94] Recorded difference (Bug 1): the `src = Double, dst = Single` case computes
  `next_src (conv (prev_dst lo))` and `prev_src (conv (next_dst hi))` like upstream but keeps `-inf` /
  `+inf` bounds. `refute_buggy_backward_cast_d2s`, `refute_buggy_backward_cast_d2s_pos_inf` and
  `refute_buggy_backward_cast_d2s_flocq` refute the upstream-shaped model, and
  `fixed_backward_cast_d2s_satisfies_spec` states the specification for the Rocq function.
  `fval-verified/rocq/FvalCast.v:216-245` `fval-verified/rocq/NegativeWitnesses.v:107-161` `fval-verified/rocq/NegativeWitnesses.v:191-195` `fval-verified/rocq/NegativeWitnesses.v:226-240` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1094-1102`
- [C95] Recorded difference (Bugs 2 and 3): Rocq `backward_add_one` narrows `other` with `top_finite`
  before the finite computation and uses `inject` (which gives `Bottom` on a NaN bound), and
  `backward_add` narrows each result with the original operand; upstream does none of the three.
  `refute_buggy_backward_add`, `refute_buggy_backward_add_flocq`, `refute_buggy_backward_sub` and
  `refute_buggy_backward_sub_flocq` refute the upstream-shaped model, and `fixed_backward_add_satisfies_spec`
  / `fixed_backward_sub_satisfies_spec` state the specification for the Rocq functions.
  `fval-verified/rocq/FvalBackward.v:1223-1280` `fval-verified/rocq/NegativeWitnesses.v:407-418` `fval-verified/rocq/NegativeWitnesses.v:459-472` `fval-verified/rocq/NegativeWitnesses.v:512-523` `fval-verified/rocq/NegativeWitnesses.v:551-564` `upstream:src/kernel/services/abstract_interp/float_interval.ml:774-817`
- [C96] Model against OCaml text for Bug 2: `buggy_backward_add_one_op` returns `FItv b e false` when
  `flt_leb b e`, where upstream returns `FRange.inject ~nan:false b e` when `Cmp.le b e`, and
  `FRange.inject` calls `Kernel.fatal` on a NaN bound. On the recorded witness, where `b` is NaN, the
  model yields an ill-formed interval, and the refutation is about wf of that result; what the OCaml
  does there depends on `Cmp.le` with a NaN argument, which rests on the external `float_compare_total`
  that this digest did not read.
  `fval-verified/rocq/NegativeWitnesses.v:274-285` `fval-verified/rocq/NegativeWitnesses.v:326-336` `fval-verified/rocq/NegativeWitnesses.v:409-418` `upstream:src/kernel/services/abstract_interp/float_interval.ml:124-128` `upstream:src/kernel/services/abstract_interp/float_interval.ml:799-805` `upstream:src/kernel/services/abstract_interp/float_interval.ml:93` `upstream:src/kernel/services/abstract_interp/fc_float.ml:65-68`
- [C97] Recorded difference (Bug 4): Rocq `cast_int_to_float` rounds each integer bound once with
  `flt_of_Z ... mode_NE` in the target format, where upstream's `F.of_integer` goes through `Z.to_float`
  and then rounds to Single. `refute_buggy_double_round_int_to_single` (witness z = 9007200865353727)
  refutes the double-rounding model, and `fixed_cast_int_to_float_single_exact` states the specification
  for the Rocq function.
  `fval-verified/rocq/FvalCast.v:571-583` `fval-verified/rocq/NegativeWitnesses.v:573-657` `upstream:src/kernel/services/abstract_interp/fc_float.ml:54-56` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1106-1119`
- [C98] `bits_of_float32_list` / `bits_of_float64_list` transcribe `bits_of_float_list`: NaN ranges
  `(bits(-inf)+1, -1)` and `(bits(+inf)+1, max_int)`, the same `split_by_sign`, negative range with
  reversed bounds, list order positive, negative, NaN.
  `fval-verified/rocq/FvalBits.v:68-122` `upstream:src/kernel/services/abstract_interp/float_interval.ml:248-251` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1124-1156`
- [C99] `subdivide` shares upstream's special cases (nan split, `-inf`, `+inf`, adjacent bounds, `-0`
  for mixed signs) but computes the midpoint differently: Rocq uses `b +DN ((e -DN b) /DN 2)` (or the
  mirrored negative form) and falls back to `b` if that is NaN or outside `[b, e)`, while upstream uses
  `(fx +. fy) /. 2.`, rounds it down to the precision, and raises `Can_not_subdiv` when
  `smid <= b || e <= mid`. Rocq returns `None` only on singletons.
  `fval-verified/rocq/FvalExt.v:575-621` `fval-verified/rocq/FvalExt.v:818-820` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1168-1227`
- [C100] Candidate, not recorded: for two large positive finite double bounds whose sum overflows,
  upstream's `avg` evaluates to `+inf`, so the guard `e <= midpoint` raises `Can_not_subdiv`, while the
  Rocq function returns two pieces.
  `fval-verified/rocq/FvalExt.v:589-592` `fval-verified/rocq/FvalExt.v:612-620` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1168-1172` `upstream:src/kernel/services/abstract_interp/float_interval.ml:1213-1222`
- [C101] Candidate, not recorded: the widening default without a hint is strict in Rocq
  (`if flt_ltb mf b then mf else -inf`), so a lower bound equal to `-max_fin` widens to `-inf`, while
  upstream's `if f >= -.max_float then -.max_float` keeps `-max_float`; the upper bound is symmetric.
  `fval-verified/rocq/FvalLattice.v:321-341` `upstream:src/kernel/services/abstract_interp/fc_float.ml:108-120`
- [C102] Candidate, not recorded: for Single, upstream's default is the double `max_float` rounded with
  `round_to_precision Up` / `Down` to Single, while Rocq uses the Single-format `flt_max_fin` /
  `flt_min_fin` in both `FvalApi.widen` at Single and `widen_hints_single`; whether they coincide depends
  on `Floating_point.round_to_single_precision`, which this digest did not read. When a hint is found,
  `widen_hints_single` picks it in double and rounds it down / up to Single, as upstream's
  `round_to_precision Down` / `Up` does, and the stage's comment records this choice.
  `fval-verified/rocq/FvalApi.v:64-66` `fval-verified/rocq/FvalLattice.v:321-341` `fval-verified/rocq/FvalExt.v:329-335` `fval-verified/rocq/FvalExt.v:337-349` `fval-verified/rocq/FvalExt.v:350-354` `fval-verified/rocq/FvalExt.v:370-374` `upstream:src/kernel/services/abstract_interp/fc_float.ml:43-48` `upstream:src/kernel/services/abstract_interp/fc_float.ml:111-120`
- [C103] Candidate, not recorded: upstream `widen` asserts `is_included f1 f2`, takes `f2`'s bounds and
  nan flag, and has `assert false` for `Itv, NaN`; Rocq has no precondition, starts from the min / max of
  both arguments with `n1 || n2`, and returns `FItv lo1 hi1 true` for `FItv, FNaN`. Under the inclusion
  precondition the starting bounds coincide.
  `fval-verified/rocq/FvalLattice.v:343-361` `upstream:src/kernel/services/abstract_interp/float_interval.ml:315-324`
- [C104] Candidate, not recorded: `flt_next_frama` / `flt_prev_frama` return NaN on a NaN argument
  (through `flt_next` / `flt_prev`), where `Fval.F.next_previous` raises `Invalid_NaN` and `fval.mli`
  says the functions must be called on non-NaN floats.
  `fval-verified/rocq/FvalExt.v:156-164` `fval-verified/rocq/FvalFloat.v:994-1018` `upstream:src/kernel/services/abstract_interp/fval.ml:99-101` `upstream:src/kernel/services/abstract_interp/fval.mli:42-48`
- [C105] Candidate, not recorded: on invalid bounds Rocq `singleton` returns `FNaN` (NaN argument) and
  `inject` returns `Bottom`, where upstream `singleton` and `inject` reach `Kernel.fatal` through
  `FRange.inject`, and `Fval.inject` also rejects Single bounds that are not single-representable.
  `fval-verified/rocq/FvalSpec.v:69-77` `upstream:src/kernel/services/abstract_interp/float_interval.ml:213-217` `upstream:src/kernel/services/abstract_interp/fval.ml:148-158`
- [C106] Candidate, not recorded: Rocq `cast_float_to_int` returns `Bottom` for `size <= 0`, for a
  truncated lower bound above the upper one, and for the orderings upstream marks `assert false`;
  upstream returns `Ival.top` when its argument is `Ival.top` and calls `range` without an order test.
  `fval-verified/rocq/FvalCast.v:652-670` `upstream:src/kernel/services/abstract_interp/ival.ml:766-799`

## 6. Limits of what is proved

- [C107] Every theorem is about Rocq definitions over Flocq; the extraction realizes the `flt_*`
  primitives (constants, NaN/infinity tests, total and IEEE comparisons, `flt_next` / `flt_prev`,
  arithmetic with a rounding mode, `flt_conv`, `flt_of_Z`, rounding to integral, `flt_trunc_to_Z`) with
  `Float_shim` functions, and no statement in the sources relates `Float_shim` to those definitions.
  `fval-verified/rocq/Extract.v:389-417`
- [C108] `binary_float` is extracted to OCaml `float` for every precision, with the `B754_finite`
  constructor and the case-analysis function realized as `assert false`; Single and Double values share
  one OCaml type, so the extracted types do not keep a non-single double out of a Single operation.
  `fval-verified/rocq/Extract.v:371-376`
- [C109] The comment that `flt_total_compare` matches `Float_shim.f_total_compare` "bit-for-bit" is a
  comment; no theorem states it, and the constant is realized by that shim function.
  `fval-verified/rocq/FvalFloat.v:313-316` `fval-verified/rocq/Extract.v:398`
- [C110] Integers: `positive`, `Z` and `N` are extracted to `Zarith_shim.z`, `nat` to `int`, and
  `comparison` to `int`; `Pos.sub`, `N.sub` and `Z.to_pos` are realized with clamps
  (`z_max z_one`, `z_max z_zero`, `z_max z_one`).
  `fval-verified/rocq/Extract.v:248-268` `fval-verified/rocq/Extract.v:315` `fval-verified/rocq/Extract.v:333` `fval-verified/rocq/Extract.v:348`
- [C111] `fb_flt32_to_bits` / `fb_flt64_to_bits` are realized inline with `Int32.bits_of_float` /
  `Int64.bits_of_float` and a bit loop, while their Rocq definitions encode NaN with a fixed canonical
  payload.
  `fval-verified/rocq/Extract.v:420-423` `fval-verified/rocq/FvalBits.v:15-28`
- [C112] `int_round_mode` is extracted to `int` 0..3 and `flt_round_integral` to a dispatch on
  `Float_shim.f_floor` / `f_ceil` / `f_trunc` / `f_round`; in Rocq, `IRM_Round` rounds the magnitude up
  when `d <= 2 * r` (ties away from zero).
  `fval-verified/rocq/Extract.v:385-387` `fval-verified/rocq/Extract.v:409-414` `fval-verified/rocq/FvalFloat.v:1331-1356`
- [C113] A search of the `.v` files for `Zfloor`, `Zceil`, `Znearest`, `Ztrunc` and for
  `flt_floor` / `flt_ceil` / `flt_trunc` / `flt_round` / `flt_round_integral` lemmas named `*spec`,
  `*correct`, `*B2R` or `*real` found nothing: these four functions are related to no real-valued
  rounding, only proved monotone for the interval proofs. `flt_trunc_to_Z` is linked to CompCert's
  `IEEE754_extra.ZofB` by `ZofB_eq_flt_trunc_to_Z` in the bridge.
  `fval-verified/rocq/FvalFloat.v:1342-1372` `fval-verified/rocq/FvalFloat.v:1738-1750` `fval-verified/rocq/FvalFloat.v:1756-1764` `fval-verified/rocq/FvalCompCertBridge.v:199-200` `fval-verified/rocq/FvalCompCertBridge.v:338-342`
- [C114] The statements for `add`, `sub`, `mul`, `div`, `sqrt`, `forward_cast`, `backward_cast` and
  `cast_int_to_float` fix the concrete rounding mode to `mode_NE` (upstream uses `Near` for exact
  precisions); no statement covers another rounding mode. `neg`, `abs` and `floor` .. `round` take no
  mode.
  `fval-verified/rocq/FvalArith.v:319-322` `fval-verified/rocq/FvalArith.v:522-525` `fval-verified/rocq/FvalArith.v:637-640` `fval-verified/rocq/FvalArith.v:1132-1135` `fval-verified/rocq/FvalArith.v:1405-1408` `fval-verified/rocq/FvalApi.v:239-252` `fval-verified/rocq/FvalCast.v:599-603` `upstream:src/kernel/services/abstract_interp/float_interval.ml:734`
- [C115] A caller must pass values of the precision each exported operation is typed at: `nan`,
  `is_included`, `join`, `narrow`, the `is_*` and `contains_*` predicates, `neg`, `forward_comp`,
  `backward_is_nan`, `is_singleton` and the `has_*_bound` functions are typed at Double in `FvalApi`, and
  the generic statements cover Single instances of the underlying definitions, not these exported
  identifiers.
  `fval-verified/rocq/FvalApi.v:22-23` `fval-verified/rocq/FvalApi.v:53-62` `fval-verified/rocq/FvalApi.v:68-107` `fval-verified/rocq/FvalApi.v:153-155` `fval-verified/rocq/FvalApi.v:181-184` `fval-verified/rocq/FvalApi.v:299-308`
- [C116] A caller must route `Long_Double` and `Real` elsewhere and must pass the `fprec` that matches
  the values; no statement covers those precisions.
  `fval-verified/rocq/FvalFloat.v:8-10` `fval-verified/rocq/FvalApi.v:14-20`
- [C117] Absent: no audited statement says a backward operator returns a subset of its input (only
  `narrow` has `narrow_complete`); the audited backward statements only say the satisfying x is kept.
  `fval-verified/rocq/Extract.v:88-102` `fval-verified/rocq/FvalBackward.v:1003-1007` `fval-verified/rocq/FvalBackward.v:1096-1099` `fval-verified/rocq/FvalLattice.v:193-197`
- [C118] Absent: no statement on how precise any `truth` answer is (an `Unknown` answer always satisfies
  the statements), no join-is-least statement, and no widening termination statement.
  `fval-verified/rocq/FvalSpec.v:412-418` `fval-verified/rocq/FvalLattice.v:88-91` `fval-verified/rocq/FvalLattice.v:420-422`
- [C119] The negative-witness refutations take the rounding operators as universally quantified
  arguments with stated properties (for example `sub_up (-inf) (-inf) = NaN`), and the `*_flocq`
  variants instantiate them with Flocq's `flt_sub` and `flt_conv`.
  `fval-verified/rocq/NegativeWitnesses.v:155-161` `fval-verified/rocq/NegativeWitnesses.v:226-230` `fval-verified/rocq/NegativeWitnesses.v:299-304` `fval-verified/rocq/NegativeWitnesses.v:409-418` `fval-verified/rocq/NegativeWitnesses.v:459-460`
