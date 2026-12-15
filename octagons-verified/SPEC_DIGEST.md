# Specification digest: `octagons-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/octagons-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `octagons-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage models the Eva octagon domain of upstream `octagons.ml`, whose interface exports only an
  abstract-domain leaf over `Cvalue.V.t` values and the value `registered`
  (`upstream:plugins/eva/src/domains/octagons.mli:9-13`, `upstream:plugins/eva/src/domains/octagons.ml:1936-1946`).
- [C2] The upstream file is organised in the modules `Arith` (`upstream:plugins/eva/src/domains/octagons.ml:194-234`),
  `Rewriting` (`upstream:plugins/eva/src/domains/octagons.ml:263-532`), `Diamond` (`upstream:plugins/eva/src/domains/octagons.ml:576-600`),
  `Octagons` (`upstream:plugins/eva/src/domains/octagons.ml:604-716`), `Relations` (`upstream:plugins/eva/src/domains/octagons.ml:723-758`),
  `Intervals` (`upstream:plugins/eva/src/domains/octagons.ml:764-808`), `Deps` (`upstream:plugins/eva/src/domains/octagons.ml:954-1107`),
  `State` (`upstream:plugins/eva/src/domains/octagons.ml:1114-1564`) and `Domain` (`upstream:plugins/eva/src/domains/octagons.ml:1571-1934`).
- [C3] The Rocq model is split over `OctTypes`, `OctDiamond`, `OctLattice`, `OctTransfer`, `OctCexp`, `OctApi`,
  `OctCompCertBridge` and `NegativeWitnesses`, which `Extract.v` imports (`octagons-verified/rocq/Extract.v:9-11`).
- [C4] Variables and zones are plain integers, `var_id := Z` and `zone_id := Z` (`octagons-verified/rocq/OctTypes.v:15-16`).
  Upstream variables are a sum `Var | Int | StartOf | Lval` whose key is `4 * vid + tag`
  (`upstream:plugins/eva/src/domains/octagons.ml:76-91`); the Rocq model takes the key as given and has no counterpart
  of these constructors.
- [C5] A pair is a record `var_pair` with `wf_pair` meaning `vp_fst < vp_snd`; `make_pair x y` returns the ordered pair and
  a swap flag, and `None` when `x = y` (`octagons-verified/rocq/OctTypes.v:116-129`). Upstream `Pair.make` returns the
  hash-consed pair and a swap flag and asserts that the two ids differ (`upstream:plugins/eva/src/domains/octagons.ml:170-176`).
- [C6] The abstract scalar `oct_val` is `OVInt` of an `IvalSpec.itv` or `OVFloat` of an `fval64`
  (`octagons-verified/rocq/OctTypes.v:235-237`), where `fval64` is `FvalSpec.fval` at the binary64 format
  (`octagons-verified/rocq/OctTypes.v:18-28`). Upstream keeps both kinds in one `Ival.t` and tells them apart with
  `kind = Integer | Float` (`upstream:plugins/eva/src/domains/octagons.ml:42`, `upstream:plugins/eva/src/domains/octagons.ml:552`).
- [C7] A `diamond` has `d_add`, a bound on `X+Y`, and `d_sub`, a bound on `X-Y` (`octagons-verified/rocq/OctTypes.v:363-367`),
  as in the upstream record `{ add; sub }` (`upstream:plugins/eva/src/domains/octagons.ml:550-552`).
- [C8] The core state `oct_state` has four maps: `os_octs` (first variable to a row of diamonds keyed by the second),
  `os_itvs`, `os_rels` and `os_deps` (`octagons-verified/rocq/OctTypes.v:567-571`, `octagons-verified/rocq/OctTypes.v:585-590`).
  The upstream state has `octagons`, `intervals`, `relations`, `modified` and `deps`
  (`upstream:plugins/eva/src/domains/octagons.ml:1116-1122`); `modified` and the variable dependencies sit in a separate
  Rocq record `oct_ext_state` (`octagons-verified/rocq/OctCexp.v:891-897`).
- [C9] The core `os_deps` maps a variable to a set of zone ids (`octagons-verified/rocq/OctTypes.v:571`,
  `octagons-verified/rocq/OctTypes.v:674-681`); the extended state keeps per-variable `oct_vdep` records (data zone and
  indirect zone) with a reverse map and a set for top zones (`octagons-verified/rocq/OctTypes.v:517-521`,
  `octagons-verified/rocq/OctCexp.v:891-897`). Upstream `Deps` pairs a `VariableToDeps` map with an inverse
  `BaseToVariables` map (`upstream:plugins/eva/src/domains/octagons.ml:815-867`, `upstream:plugins/eva/src/domains/octagons.ml:869-952`).
- [C10] Memory zones are `OMZTop` or `OMZMap` of a map from base to `bit_ranges`, an `option` of a list of bit intervals
  where `None` stands for every bit (`octagons-verified/rocq/OctTypes.v:475`, `octagons-verified/rocq/OctTypes.v:511-515`,
  `octagons-verified/rocq/OctCexp.v:57-61`); upstream uses `Memory_zone.t` (`upstream:plugins/eva/src/domains/octagons.ml:1120`).
- [C11] Upstream rewrites Eva expressions with an evaluator and an environment returning `(Variable.t * Ival.t)`
  (`upstream:plugins/eva/src/domains/octagons.ml:259`, `upstream:plugins/eva/src/domains/octagons.ml:346-349`). The Rocq model
  uses its own syntax `oct_cexp` in which every node carries an optional abstract value supplied by the caller, and
  `oct_ctyp` type descriptors with bounds and two alarm flags (`octagons-verified/rocq/OctCexp.v:1193-1197`,
  `octagons-verified/rocq/OctCexp.v:1223-1236`); the values attached to the nodes are inputs from the caller, and no Rocq
  definition links them to Eva's evaluator.
- [C12] Upstream fixes `infer_intervals = true` and `saturate_octagons = true` and reads `intraprocedural` from a parameter
  (`upstream:plugins/eva/src/domains/octagons.ml:19`, `upstream:plugins/eva/src/domains/octagons.ml:25`,
  `upstream:plugins/eva/src/domains/octagons.ml:31`); in Rocq they are boolean arguments `infer_itvs`, `saturate` and
  `intraprocedural` (or `intra` in the three Frama-C-facing `*_cfg_hc` wrappers)
  (`octagons-verified/rocq/OctLattice.v:994-995`, `octagons-verified/rocq/OctLattice.v:1139`,
  `octagons-verified/rocq/OctCexp.v:1715-1719`, `octagons-verified/rocq/OctApi.v:748-759`).
- [C13] Hash-consing and physical equality are modelled by a record of 18 hooks; the default sets every `intern` to the
  identity and every fast equality to `false`, and a comment says the OCaml adapter supplies weak hash-consing and `(==)`
  (`octagons-verified/rocq/OctTypes.v:592-626`). Upstream uses `State_builder.Hashcons` and Hptmap caches
  (`upstream:plugins/eva/src/domains/octagons.ml:166`, `upstream:plugins/eva/src/domains/octagons.ml:656-658`).
- [C14] Left out of the model: the upstream `check` debug function (`upstream:plugins/eva/src/domains/octagons.ml:1176-1178`),
  the variable builder from valuations (`upstream:plugins/eva/src/domains/octagons.ml:1264-1266`), `Variable.deps`
  (`upstream:plugins/eva/src/domains/octagons.ml:67-68`) and the `Position.is_local`/volatile filter of `assign`
  (`upstream:plugins/eva/src/domains/octagons.ml:1784-1790`); a search of `octagons-verified/rocq/*.v` for `volatile`,
  `is_local` and `variable_builder` finds no match.

## 2. Concretisation

- [C15] `gamma_oct_val` relates `OVInt t` to `CVInt x` by `IvalSpec.gamma t x` and `OVFloat fv` to `CVFloat x` by
  `FvalSpec.gamma fv x`; a kind mismatch is `False` (`octagons-verified/rocq/OctTypes.v:305-307`,
  `octagons-verified/rocq/OctTypes.v:337-342`).
- [C16] `gamma_oct_val_rel v op c1 c2` bounds `x + y` or `x - y` for integers; for floats it uses `gamma_float_rel`
  (`octagons-verified/rocq/OctTypes.v:354-361`).
- [C17] `gamma_float_rel` holds, when both floats are finite, if the real sum or difference lies in `gamma_fval_real`;
  when either float is not finite it requires `fval_is_top fv = true` (`octagons-verified/rocq/OctTypes.v:344-352`).
- [C18] `gamma_fval_real` is `False` for `FNaN` and checks `flt_le_R lo r /\ R_le_flt r hi` for `FItv lo hi _`, where an
  infinite bound of the right sign accepts every real and a NaN bound accepts none
  (`octagons-verified/rocq/OctTypes.v:315-335`).
- [C19] `gamma_diamond d c1 c2` is the conjunction of the `OpAdd` relation for `d_add` and the `OpSub` relation for `d_sub`
  (`octagons-verified/rocq/OctTypes.v:377-379`).
- [C20] `gamma_oct st e` requires every stored diamond to hold of the two variables of its pair and every stored interval to
  hold of its variable; a missing entry imposes nothing (`octagons-verified/rocq/OctTypes.v:797-801`).
- [C21] The discrete concretisation `gamma_oct_int` is over `var_id -> Z`; a stored float interval makes it `False`
  (`octagons-verified/rocq/OctLattice.v:3631-3638`), and `gamma_diamond_int` is `False` unless both components are
  `OVInt` (`octagons-verified/rocq/OctDiamond.v:1295-1300`).
- [C22] `int_only_oct st` says every stored diamond and interval has kind `VKInt` (`octagons-verified/rocq/OctTypes.v:790-792`).
  By the definitions of C21, `gamma_oct_int st e` already fails on a state that stores a float entry, so the premise
  `int_only_oct st` placed next to `gamma_oct_int st e` (for example `octagons-verified/rocq/OctTransfer.v:1032-1035`)
  looks redundant (candidate); no audited statement states the implication.
- [C23] Top of a scalar is `ov_top`: `IvalSpec.top` or `FvalSpec.top` (`octagons-verified/rocq/OctTypes.v:260-264`);
  `ov_top_sound` says it contains every concrete value of its kind (`octagons-verified/rocq/OctDiamond.v:930-931`).
  The test `fval_is_top` asks for the NaN flag and the bounds minus and plus infinity (`octagons-verified/rocq/OctTypes.v:251-258`).
- [C24] Top of a state is `oct_top`, four empty maps (`octagons-verified/rocq/OctLattice.v:881-882`); `oct_top_sound` and
  `oct_top_sound_discrete` say every environment is in it (`octagons-verified/rocq/OctLattice.v:1238`,
  `octagons-verified/rocq/OctLattice.v:3651`).
- [C25] The stage defines no bottom constant of `oct_val` or `oct_state`; bottom is the constructor `OBot` of `oct_result`
  (`octagons-verified/rocq/OctTypes.v:105-107`), which has no concretisation. Narrowing two values of different kinds
  gives `OBot` (`octagons-verified/rocq/OctDiamond.v:49-62`).
- [C26] Zone membership `omz_mem` holds of every bit for `OMZTop`, of no bit for a base absent from the map, and of the
  listed bits otherwise; `omz_bottom` is the empty map and `omz_top` is `OMZTop` (`octagons-verified/rocq/OctCexp.v:51-71`).
- [C27] The concrete semantics of expressions is the relation `oct_cexp_eval_int` (`octagons-verified/rocq/OctCexp.v:1766-1814`):
  each constructor requires the abstract value attached to the node, when present, to contain the computed integer;
  arithmetic and negation also require `oct_ctyp_no_wrap`; pointer index adds or subtracts `sz * z2` with `0 < sz`;
  pointer difference requires `z1 - z2 = sz * q`; comparisons yield 1 or 0. It has no float case.
- [C28] `oct_ctyp_no_wrap is_cast ty v` requires `lo <= v <= hi` only when the relevant alarm flag of the type is `true`,
  and is `True` for float and other types (`octagons-verified/rocq/OctCexp.v:1757-1762`).
- [C29] The CompCert bridge defines `gamma_oct_int32_signed` and `gamma_oct_int32_unsigned` as `gamma_oct_int` of the signed
  or unsigned view of an `Int.int` environment, and `gamma_oct_cc_float` as `gamma_oct` of a `Floats.float` environment
  (`octagons-verified/rocq/OctCompCertBridge.v:154-158`, `octagons-verified/rocq/OctCompCertBridge.v:733-747`).

## 3. Well-formedness

- [C30] `wf_oct` requires: a well-formed outer map; every row well-formed and non-empty; every stored pair `x < y` with
  `wf_diamond d` and `y` in the relation set of `x` and `x` in that of `y`; well-formed interval, relation and dependency
  maps with `wf_oct_val` intervals and well-formed sets (`octagons-verified/rocq/OctTypes.v:696-711`).
- [C31] `wf_oct` asks that every diamond be recorded in both relation sets, but not the converse, and asks nothing of
  `os_deps` beyond map shape (`octagons-verified/rocq/OctTypes.v:696-711`).
- [C32] `wf_oct_val` is `IvalSpec.wf` or `FvalSpec.wf` (`octagons-verified/rocq/OctTypes.v:272-276`); `wf_diamond` asks both
  components to be well-formed and of the same kind (`octagons-verified/rocq/OctTypes.v:372-375`).
- [C33] `wf_oct_ext` adds to `wf_oct` of the core: `omz_wf` of `modified`, well-formed maps and sets, and for every stored
  `oct_vdep` its own variable, `omz_wf` zones, and a covering of its zones by the reverse map or the top set
  (`octagons-verified/rocq/OctCexp.v:2709-2730`).
- [C34] `wf_oct_ext` is proved of `oct_ext_top` and `oct_ext_empty` only (`octagons-verified/rocq/OctCexp.v:2732`,
  `octagons-verified/rocq/OctCexp.v:2738`); no other audited statement concludes `wf_oct_ext`. The statements on other
  extended-state operations, including the Frama-C-facing fast and cfg wrappers, conclude properties of `oes_core`
  (`wf_oct`, `gamma_oct_int`) (`octagons-verified/rocq/OctCexp.v:2744-2779`, `octagons-verified/rocq/OctCexp.v:2816-2819`,
  `octagons-verified/rocq/OctCexp.v:2502-2513`, `octagons-verified/rocq/OctApi.v:718-743`,
  `octagons-verified/rocq/OctApi.v:765-782`).
- [C35] `wf_oct_hc_hooks` requires every `intern` hook to be the identity, every fast map equality to imply equal lookups,
  and every value equality to imply Leibniz equality (`octagons-verified/rocq/OctTypes.v:628-646`); the default hooks
  satisfy it by the lemma `oct_hc_default_wf` (`octagons-verified/rocq/OctTypes.v:648-652`), which is not among the
  `Print Assumptions` lines (`octagons-verified/rocq/Extract.v:25-347`).
- [C36] Core operations with an audited preservation statement: `oct_top_wf`, `oct_set_interval_wf`, `oct_narrow_interval_wf`,
  `oct_set_deps_wf`, `oct_add_diamond_wf`, `oct_add_wf`, `oct_join_wf`, `oct_widen_wf`, `oct_narrow_wf`,
  `oct_forget_var_wf`, `oct_kill_zone_wf`, `oct_kill_zones_wf`, and the `_hc` forms of all of them except `oct_top` (`octagons-verified/rocq/Extract.v:98-131`,
  `octagons-verified/rocq/Extract.v:267-301`). Those that return `oct_result` conclude only for an `OVal` result
  (for example `octagons-verified/rocq/OctLattice.v:1833-1836`).
- [C37] Transfer functions with audited preservation statements: evaluation of `x+y`, `x-y` and of a variable interval
  (well-formed value of the requested kind), guards, reduction and the five assignments
  (`octagons-verified/rocq/OctTransfer.v:990-992`, `octagons-verified/rocq/OctTransfer.v:1082-1084`,
  `octagons-verified/rocq/OctTransfer.v:1263-1266`, `octagons-verified/rocq/Extract.v:146-162`).
- [C38] Premises that the callers must supply for preservation: `wf_oct_val` of the interval stored by `oct_set_interval`
  and of the constant of `oct_assign_const`, `wf_diamond` of the added diamond, and `wf_oct_val` of the shift and the
  offset (`octagons-verified/rocq/OctLattice.v:1276-1277`, `octagons-verified/rocq/OctTransfer.v:1731-1732`,
  `octagons-verified/rocq/OctLattice.v:1833-1836`, `octagons-verified/rocq/OctTransfer.v:2105-2107`,
  `octagons-verified/rocq/OctTransfer.v:2254-2257`).
- [C39] `omz_wf` asks a well-formed map whose bit ranges are well-formed (`octagons-verified/rocq/OctCexp.v:287-291`);
  it is preserved by `omz_join`, `omz_join_hc`, `omz_narrow_hc` and produced by `omz_of_list_hc`
  (`octagons-verified/rocq/OctCexp.v:423-424`, `octagons-verified/rocq/OctCexp.v:447-449`,
  `octagons-verified/rocq/OctCexp.v:473-474`, `octagons-verified/rocq/OctCexp.v:514-516`).

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C40] Extraction is split into two files under the same directives: `Extract.v` extracts `octagons_core_rocq.ml` with
  40 Frama-C-facing roots (37 `OctApi.api_*` operations plus `IvalSpec.make_or_bottom`, `OctCexp.oct_ctyp_kind` and
  `OctCexp.oct_cexp_typ`) (`octagons-verified/rocq/Extract.v:540-588`), while `ExtractDiff.v` extracts `octagons_diff_rocq.ml`
  for the differential harness with 148 roots (all 40 roots of `Extract.v` plus 108 further `OctApi.api_*` operations, 145
  `OctApi.api_*` in all) (`octagons-verified/rocq/ExtractDiff.v:212-365`). The first 137 `OctApi.api_*` are definitional
  aliases of functions in other modules (`octagons-verified/rocq/OctApi.v:20-544`), and 8 further Frama-C-facing definitions
  are constants or wrappers around `oct_ext_*_hc` (`octagons-verified/rocq/OctApi.v:692-759`). Most audited statements are
  about the aliased functions; 19 restate an alias by name (`octagons-verified/rocq/OctApi.v:550-685`) and 8 cover the 8
  Frama-C-facing compositions (`octagons-verified/rocq/OctApi.v:695-782`).
- [C41] `Extract.v` holds 307 `Print Assumptions` lines (`octagons-verified/rocq/Extract.v:25-347`); its header comment counts
  228 theorems over seven files and does not count the 71-line block of `_hc` and extended-state statements or the 8-line
  block of `OctApi` Frama-C-facing compositions (`octagons-verified/rocq/Extract.v:13-21`,
  `octagons-verified/rocq/Extract.v:266-337`, `octagons-verified/rocq/Extract.v:339-347`).
- [C42] `api_make_pair`: none audited. The lemmas `make_pair_wf`, `make_pair_spec` and `make_pair_none_iff` give an exact
  description but are not in `Print Assumptions` (`octagons-verified/rocq/OctTypes.v:131-160`).
- [C43] `api_ov_top`: `ov_top_sound_int`, `ov_top_sound`, `ov_top_sound_rel`; over-approximation (every value of the kind);
  the relational form assumes both concrete values have the same kind (`octagons-verified/rocq/OctDiamond.v:834-835`,
  `octagons-verified/rocq/OctDiamond.v:930-940`).
- [C44] `api_ov_is_top` and `api_ov_kind`: none (`octagons-verified/rocq/OctApi.v:26-30`).
- [C45] `api_ov_singleton_int` and `api_ov_range_int`: exact equations `ov_singleton_int_sound` and `ov_range_int_sound`
  (iff); `ov_range_int_wf` requires `mn <= mx` when both bounds are given (`octagons-verified/rocq/OctDiamond.v:917-923`,
  `octagons-verified/rocq/OctDiamond.v:819-824`).
- [C46] `api_ov_singleton_float`: exact equation `ov_singleton_float_sound` on float values, and `ov_singleton_float_wf`
  (`octagons-verified/rocq/OctDiamond.v:827`, `octagons-verified/rocq/OctDiamond.v:947-948`).
- [C47] `api_ov_is_included`: `ov_is_included_sound_int`, `ov_is_included_sound`, `ov_is_included_sound_rel`; a `true`
  answer implies inclusion of the concretisations (shape: one-way implication from `true`, a sound test), nothing is said
  of `false` (`octagons-verified/rocq/OctDiamond.v:838-841`,
  `octagons-verified/rocq/OctDiamond.v:953-966`).
- [C48] `api_ov_join`: `ov_join_wf`, `ov_join_sound_int`, `ov_join_sound`, `ov_join_sound_rel`; over-approximation of the
  union; the general forms require `ov_kind v1 = ov_kind v2` (`octagons-verified/rocq/OctDiamond.v:754-755`,
  `octagons-verified/rocq/OctDiamond.v:847-851`, `octagons-verified/rocq/OctDiamond.v:992-1010`).
- [C49] `api_ov_narrow`: `ov_narrow_wf` (on an `OVal` result), `ov_narrow_sound_int`, `ov_narrow_sound`,
  `ov_narrow_sound_rel`; over-approximation of the intersection: a value in both arguments yields `OVal v` containing it,
  with no kind premise
  (`octagons-verified/rocq/OctDiamond.v:764-766`, `octagons-verified/rocq/OctDiamond.v:856-861`,
  `octagons-verified/rocq/OctDiamond.v:1064-1081`).
- [C50] `api_ov_widen`: `ov_widen_wf`, `ov_widen_sound_int`, `ov_widen_sound`, `ov_widen_sound_rel`; over-approximation of the
  union, same-kind premise in the general forms; no statement on termination (`octagons-verified/rocq/OctDiamond.v:775-776`,
  `octagons-verified/rocq/OctDiamond.v:868-872`, `octagons-verified/rocq/OctDiamond.v:1096-1113`).
- [C51] `api_ov_neg`: `ov_neg_wf`, `ov_neg_sound_int`, and `ov_neg_sound_rel`, which turns a bound on `c2 - c1` into one on
  `c1 - c2`; no audited non-relational float statement in `OctDiamond` (`octagons-verified/rocq/OctDiamond.v:785-786`,
  `octagons-verified/rocq/OctDiamond.v:877-880`, `octagons-verified/rocq/OctDiamond.v:1151-1155`).
- [C52] `api_ov_add` and `api_ov_sub`: `ov_add_wf`, `ov_sub_wf`, `ov_add_sound_int`, `ov_sub_sound_int` only, integers only;
  float addition is covered only through `ov_apply_sound` (`octagons-verified/rocq/OctDiamond.v:793-804`,
  `octagons-verified/rocq/OctDiamond.v:885-900`).
- [C53] `api_ov_apply`: `ov_apply_wf`, `ov_apply_sound_int`, `ov_apply_sound`; over-approximation of the relation `c1 op c2`,
  general form with a same-kind premise (`octagons-verified/rocq/OctDiamond.v:813-814`,
  `octagons-verified/rocq/OctDiamond.v:905-910`, `octagons-verified/rocq/OctDiamond.v:1168-1174`).
- [C54] `api_diamond_top`: `diamond_top_wf`, `diamond_top_kind`, `diamond_top_sound_discrete`, `diamond_top_sound_int`,
  `diamond_top_sound` (same-kind premise); over-approximation (`octagons-verified/rocq/OctDiamond.v:1203-1209`,
  `octagons-verified/rocq/OctDiamond.v:1308-1309`, `octagons-verified/rocq/OctDiamond.v:1417-1418`,
  `octagons-verified/rocq/OctDiamond.v:1556-1558`).
- [C55] `api_diamond_is_top`: none (`octagons-verified/rocq/OctDiamond.v:134-135`).
- [C56] `api_diamond_make`: `diamond_make_wf`, `diamond_make_sound_int`, `diamond_make_sound`; over-approximation: a value bounding `c1 op c2`
  gives a diamond holding of `(c1, c2)` (`octagons-verified/rocq/OctDiamond.v:1212-1213`,
  `octagons-verified/rocq/OctDiamond.v:1423-1425`, `octagons-verified/rocq/OctDiamond.v:1563-1565`).
- [C57] `api_diamond_swap`: `diamond_swap_wf` and discrete, integer and general soundness (over-approximation), transporting the
  relation when the arguments are swapped (`octagons-verified/rocq/OctDiamond.v:1219-1220`, `octagons-verified/rocq/OctDiamond.v:1312-1316`,
  `octagons-verified/rocq/OctDiamond.v:1431-1436`, `octagons-verified/rocq/OctDiamond.v:1574-1578`).
- [C58] `api_diamond_neg`: `diamond_neg_wf` and `diamond_neg_sound_int` (integers, over-approximation) only in `OctDiamond`; the float case has
  only the bridge statement `compcert_float_diamond_neg_sound` (`octagons-verified/rocq/OctDiamond.v:1227-1228`,
  `octagons-verified/rocq/OctDiamond.v:1445-1448`, `octagons-verified/rocq/OctCompCertBridge.v:775-780`).
- [C59] `api_diamond_is_included`: discrete, integer and general soundness of a `true` answer (one-way implication)
  (`octagons-verified/rocq/OctDiamond.v:1324-1329`, `octagons-verified/rocq/OctDiamond.v:1456-1461`,
  `octagons-verified/rocq/OctDiamond.v:1592-1597`).
- [C60] `api_diamond_join` and `api_diamond_widen`: wf and discrete, integer and general over-approximation of the union; the
  general forms require `diamond_kind d1 = diamond_kind d2` (`octagons-verified/rocq/OctDiamond.v:1234-1235`,
  `octagons-verified/rocq/OctDiamond.v:1260-1261`, `octagons-verified/rocq/OctDiamond.v:1338-1343`,
  `octagons-verified/rocq/OctDiamond.v:1366-1371`, `octagons-verified/rocq/OctDiamond.v:1606-1611`,
  `octagons-verified/rocq/OctDiamond.v:1635-1640`).
- [C61] `api_diamond_narrow`: wf on `OVal`; discrete, integer and general forms (over-approximation of the intersection) say a
  pair in both diamonds gives `OVal d` holding of it (`octagons-verified/rocq/OctDiamond.v:1243-1245`, `octagons-verified/rocq/OctDiamond.v:1350-1357`,
  `octagons-verified/rocq/OctDiamond.v:1621-1626`).
- [C62] `api_diamond_from_intervals`: wf and discrete, integer and general over-approximation; the general form requires equal
  kinds (`octagons-verified/rocq/OctDiamond.v:1269-1270`, `octagons-verified/rocq/OctDiamond.v:1377-1381`,
  `octagons-verified/rocq/OctDiamond.v:1650-1656`).
- [C63] `api_diamond_transitive`: wf on `OVal`; over-approximation: relations on `(c1, c2)` and `(c2, c3)` give `OVal d` holding of `(c1, c3)`
  (`octagons-verified/rocq/OctDiamond.v:1277-1280`, `octagons-verified/rocq/OctDiamond.v:1387-1394`,
  `octagons-verified/rocq/OctDiamond.v:1662-1667`).
- [C64] `api_oct_top`: `oct_top_wf`, `oct_top_sound`, `oct_top_sound_discrete`; over-approximation, no premise (`octagons-verified/rocq/OctLattice.v:1232-1238`,
  `octagons-verified/rocq/OctLattice.v:3651`).
- [C65] `api_oct_is_top`, `api_oct_find`, `api_itv_find`, `api_rel_find`, `api_dep_find` and `api_oct_related_diamonds`:
  none (`octagons-verified/rocq/OctApi.v:109-125`).
- [C66] `api_oct_set_interval` and `api_oct_set_interval_hc`: wf (premise `wf_oct_val ov`) and soundness on `gamma_oct` when
  `ov` contains `e v`; over-approximation; no discrete form (`octagons-verified/rocq/OctLattice.v:1258-1301`).
- [C67] `api_oct_narrow_interval` and `api_oct_narrow_interval_hc`: wf on `OVal`; over-approximation: `_sound_int` (extra
  premises `int_only_oct st`, `IvalSpec.wf t` and `e v = CVInt x`) and `_sound` (premise `wf_oct_val ov`): a state
  containing `e`, with `ov` containing `e v`, yields `OVal st'` containing `e`
  (`octagons-verified/rocq/OctLattice.v:1306-1388`).
- [C68] `api_oct_set_deps`: `oct_set_deps_wf` and the exact equation `oct_set_deps_sound`, `gamma_oct` unchanged (iff)
  (`octagons-verified/rocq/OctLattice.v:1413-1420`). `api_oct_set_deps_hc`: only `oct_set_deps_hc_wf`, no audited
  statement on concrete values (`octagons-verified/rocq/OctLattice.v:1393-1394`, `octagons-verified/rocq/Extract.v:272`).
- [C69] `api_oct_add_diamond` and `api_oct_add_diamond_hc`: wf on `OVal` (premise `wf_diamond d`); over-approximation:
  `_sound_int` (extra premises `int_only_oct st` and `IvalSpec.wf` of the components) and `_sound` (premise `wf_diamond d`):
  if `d` holds of `(e x, e y)` then the result is `OVal st'` containing `e` (`octagons-verified/rocq/OctLattice.v:1810-1846`,
  `octagons-verified/rocq/OctLattice.v:1891-1905`, `octagons-verified/rocq/OctLattice.v:1943-1947`); the helper without
  saturation is audited too (`octagons-verified/rocq/Extract.v:107-109`).
- [C70] `api_oct_add` and `api_oct_add_hc`: the same shape (over-approximation, `_sound_int` with `int_only_oct` and
  `IvalSpec.wf t`) with the premise that `v` bounds `e x op e y`
  (`octagons-verified/rocq/OctLattice.v:1952-1974`, `octagons-verified/rocq/OctLattice.v:1986-2012`).
- [C71] `api_oct_is_included` and `api_oct_is_included_hc`: `_sound_int`, `_sound`, `_sound_discrete`; one-way
  implication: a `true` answer implies inclusion of the concretisations; the integer and discrete forms assume `int_only_oct` of both states
  (`octagons-verified/rocq/OctLattice.v:2098-2162`, `octagons-verified/rocq/OctLattice.v:3654-3685`).
- [C72] `api_oct_join` and `api_oct_join_hc`: wf and over-approximation of the union, with no kind premise; the `_sound_int`
  forms take `int_only_oct` of both states
  (`octagons-verified/rocq/OctLattice.v:2659-2670`, `octagons-verified/rocq/OctLattice.v:2691-2695`,
  `octagons-verified/rocq/OctLattice.v:2768-2821`).
- [C73] `api_oct_widen` and `api_oct_widen_hc`: wf and over-approximation of the union (`_sound_int` with `int_only_oct`);
  no statement on stabilisation
  (`octagons-verified/rocq/OctLattice.v:2675-2686`, `octagons-verified/rocq/OctLattice.v:2826-2830`,
  `octagons-verified/rocq/OctLattice.v:2901-2954`).
- [C74] `api_oct_narrow` and `api_oct_narrow_hc`: wf on `OVal`; over-approximation of the intersection (`_sound_int` with
  `int_only_oct`): an environment in both states gives `OVal st` containing it
  (`octagons-verified/rocq/OctLattice.v:3059-3062`, `octagons-verified/rocq/OctLattice.v:3131-3143`,
  `octagons-verified/rocq/OctLattice.v:3212-3274`).
- [C75] `api_oct_forget_var` and `api_oct_forget_var_hc`: wf; over-approximation, no `int_only_oct` premise: the result contains `e` updated at `x` with any value, on
  `gamma_oct` and on `gamma_oct_int` (`octagons-verified/rocq/OctLattice.v:3431-3458`,
  `octagons-verified/rocq/OctLattice.v:3690-3709`).
- [C76] `api_oct_kill_zone` and `api_oct_kill_zone_hc`: wf; over-approximation: the result contains every `e'` that agrees with `e` on each
  variable whose dependency set lacks `z` (`octagons-verified/rocq/OctLattice.v:3543-3570`,
  `octagons-verified/rocq/OctLattice.v:3714-3733`).
- [C77] `api_oct_kill_zones` and `api_oct_kill_zones_hc`: wf and the same shape (over-approximation) for a list of zones, on `gamma_oct` only
  (`octagons-verified/rocq/OctLattice.v:3573-3590`, `octagons-verified/rocq/OctLattice.v:3620-3624`).
- [C78] `api_oct_eval_add` and `api_oct_eval_sub`: wf and kind of the result; over-approximation: `_sound_discrete` and the
  re-exports say that for
  `VKInt` the result is `OVInt t` containing `e x + e y` (or `e x - e y`) over `Z`, under `int_only_oct`
  (`octagons-verified/rocq/OctTransfer.v:990-992`, `octagons-verified/rocq/OctTransfer.v:1032-1035`,
  `octagons-verified/rocq/OctTransfer.v:1082-1084`, `octagons-verified/rocq/OctTransfer.v:1123-1126`,
  `octagons-verified/rocq/OctApi.v:550-557`).
- [C79] `api_oct_eval_cmp`: no wf statement; one-way implications under `int_only_oct`: for `VKInt`, `OTrue` implies the
  comparison and `OFalse` its negation; `OUnknown` carries no claim
  (`octagons-verified/rocq/OctTransfer.v:1176-1180`, `octagons-verified/rocq/OctApi.v:560-563`). For `VKFloat` the only audited
  statements are the bridge theorems over CompCert floats (`octagons-verified/rocq/OctCompCertBridge.v:810-815`,
  `octagons-verified/rocq/OctCompCertBridge.v:1115-1121`).
- [C80] `api_oct_infer_var_interval`: wf and kind; over-approximation under `int_only_oct`: for `VKInt` the result is
  `OVInt t` containing `e x`
  (`octagons-verified/rocq/OctTransfer.v:1263-1266`, `octagons-verified/rocq/OctTransfer.v:1322-1325`,
  `octagons-verified/rocq/OctApi.v:566-568`).
- [C81] `api_oct_assume_rel` and `api_oct_assume_rel_hc`: wf on `OVal`; over-approximation under `int_only_oct`: if the
  concrete values satisfy `x op y cmp c` then the
  result is `OVal st'` containing `e` (`octagons-verified/rocq/OctTransfer.v:1436-1477`,
  `octagons-verified/rocq/OctTransfer.v:1516-1520`, `octagons-verified/rocq/OctApi.v:571-574`).
- [C82] `api_oct_assume_cmp` and `api_oct_assume_cmp_hc`: the same shape (over-approximation under `int_only_oct`) for
  `x cmp y` (`octagons-verified/rocq/OctTransfer.v:1525-1559`,
  `octagons-verified/rocq/OctApi.v:577-580`).
- [C83] `api_oct_reduce_from_intervals` and `api_oct_reduce_from_intervals_hc`: wf on `OVal`; over-approximation under
  `int_only_oct`: for `VKInt` the result is `OVal st'` still containing `e` (`octagons-verified/rocq/OctTransfer.v:1585-1603`, `octagons-verified/rocq/OctTransfer.v:1647-1668`,
  `octagons-verified/rocq/OctApi.v:583-585`).
- [C84] `api_oct_assign_unknown` and `api_oct_assign_unknown_hc`: wf; over-approximation, no `int_only_oct` premise: the
  result contains `e` updated at `x` with any value
  (`octagons-verified/rocq/OctTransfer.v:1677-1718`, `octagons-verified/rocq/OctApi.v:609-611`).
- [C85] `api_oct_assign_const` and `api_oct_assign_const_hc`: wf (premise `wf_oct_val c`); over-approximation: the result
  contains `e` updated at `x` with any value of the constant; the discrete forms do not take `int_only_oct`
  (`octagons-verified/rocq/OctTransfer.v:1723-1780`, `octagons-verified/rocq/OctApi.v:588-590`).
- [C86] `api_oct_assign_copy_offset` and `api_oct_assign_copy_offset_hc`: wf on `OVal`; over-approximation with
  `int_only_oct` and `IvalSpec.wf tc`: the result is
  `OVal st'` containing `e` updated at `x` with `+/- e y + cval` in `Z` (`octagons-verified/rocq/OctTransfer.v:2223-2270`,
  `octagons-verified/rocq/OctTransfer.v:2328-2335`, `octagons-verified/rocq/OctApi.v:593-599`).
- [C87] `api_oct_assign_self_shift` and `api_oct_assign_self_shift_hc`: wf; over-approximation with `int_only_oct` and
  `IvalSpec.wf td`: the result contains `e`
  updated at `x` with `+/- e x - dval` in `Z` (`octagons-verified/rocq/OctTransfer.v:2064-2118`,
  `octagons-verified/rocq/OctTransfer.v:2213-2218`, `octagons-verified/rocq/OctApi.v:602-606`).
- [C88] `api_oct_assign_int_checked` and `api_oct_assign_int_checked_hc`: wf on `OVal`; over-approximation with
  `int_only_oct` and `1 <= bits`: the result is
  `OVal st'` containing `e` updated at `x` with `IvalSpec.z_cast bits signed (+/- e y + c)`
  (`octagons-verified/rocq/OctTransfer.v:2357-2402`, `octagons-verified/rocq/OctTransfer.v:2446-2454`,
  `octagons-verified/rocq/OctApi.v:614-620`).
- [C89] `api_ov_scale_int`: `ov_scale_int_wf` and `ov_scale_int_sound_int` (over-approximation on integers: `k * x` is
  contained); a float argument
  gives float top (`octagons-verified/rocq/OctCexp.v:22-39`).
- [C90] `api_omz_bottom` and `api_omz_top`: none (`octagons-verified/rocq/OctCexp.v:51-52`).
- [C91] `api_omz_join` and `api_omz_join_hc`: wf and over-approximation: membership in either zone implies membership in
  the join
  (`octagons-verified/rocq/OctCexp.v:447-449`, `octagons-verified/rocq/OctCexp.v:473-483`, `octagons-verified/rocq/OctCexp.v:506-509`).
- [C92] `api_omz_narrow` and `api_omz_narrow_hc`: only `omz_narrow_hc_wf`, which names the `_hc` function; no membership
  statement (`octagons-verified/rocq/OctCexp.v:514-516`, `octagons-verified/rocq/OctCexp.v:245-246`).
- [C93] `api_omz_intersects` and `api_omz_intersects_hc`: over-approximation of the test: a member common to both zones forces
  `true`; nothing is said of a `true` answer (`octagons-verified/rocq/OctCexp.v:712-717`, `octagons-verified/rocq/OctCexp.v:733-737`).
- [C94] `api_omz_is_included` and `api_omz_is_included_hc`: none (`octagons-verified/rocq/OctCexp.v:270-279`).
- [C95] `api_omz_of_list_hc` and `api_omz_of_list`: only `omz_of_list_hc_wf`; no membership statement
  (`octagons-verified/rocq/OctCexp.v:423-424`).
- [C96] `api_oct_ext_top` and `api_oct_ext_empty`: well-formedness only, `oct_ext_top_wf` and `oct_ext_empty_wf`; the stage
  defines no concretisation of `oct_ext_state` (`octagons-verified/rocq/OctCexp.v:2732`, `octagons-verified/rocq/OctCexp.v:2738`).
- [C97] `api_oct_ext_join_hc`, `api_oct_ext_widen_hc`, `api_oct_ext_narrow_hc`, `api_oct_ext_filter_bases_hc` and
  `api_oct_ext_reuse_hc`: well-formedness of `oes_core` only (`octagons-verified/rocq/OctCexp.v:2744-2779`,
  `octagons-verified/rocq/OctCexp.v:2816-2819`). `api_oct_ext_join`, `api_oct_ext_widen` and `api_oct_ext_narrow` are the
  `_hc` functions at `oct_hc_default` and no audited statement names them (`octagons-verified/rocq/OctCexp.v:929-960`).
- [C98] `api_oct_ext_is_included`, `api_oct_ext_is_included_hc`, `api_oct_ext_remove_var`, `api_oct_ext_remove_var_hc`,
  `api_oct_ext_register_var`, `api_oct_ext_register_var_hc`, `api_oct_ext_set_interval`, `api_oct_ext_set_interval_hc`,
  `api_oct_ext_add_rel`, `api_oct_ext_add_rel_hc`, `api_oct_ext_kill_mzone`, `api_oct_ext_kill_mzone_hc`,
  `api_oct_ext_kill_varinfos`, `api_oct_ext_kill_varinfos_hc` and `api_oct_ext_relate_bases_hc`: none audited
  (`octagons-verified/rocq/OctApi.v:244-277`, `octagons-verified/rocq/OctApi.v:472-533`). Lemmas on the core of
  `oct_ext_remove_var_hc` and `oct_ext_kill_mzone_hc` exist but are not in `Print Assumptions`
  (`octagons-verified/rocq/OctCexp.v:2452-2466`, `octagons-verified/rocq/OctCexp.v:2642-2657`).
- [C99] `api_oct_rewrite_exp`: over-approximation: for every concrete evaluation `oct_cexp_eval_int e ce z`, every returned linear form holds of `z`
  (`octagons-verified/rocq/OctCexp.v:1889-1891`, `octagons-verified/rocq/OctApi.v:623-625`).
- [C100] `api_oct_rewrite_binop`: `oct_rewrite_binop_sound`, over-approximation: each rewritten constraint holds of `z1 op z2` given evaluations of
  both operands; no `OctApi` re-export (`octagons-verified/rocq/OctCexp.v:2015-2019`).
- [C101] `api_oct_make_octagons`: over-approximation: if `ce` evaluates to `z` and `ov` contains `z`, every constraint has `oc_x < oc_y` and its
  value contains `x op y` (`octagons-verified/rocq/OctCexp.v:2093-2102`, `octagons-verified/rocq/OctApi.v:628-637`).
- [C102] `api_oct_eval_cexp`: over-approximation for `Some` answers: under `int_only_oct`, `gamma_oct_int` and an evaluation to `z`, a `Some res` answer is
  `OVal ov` with `ov` containing `z`; `None` carries no claim (`octagons-verified/rocq/OctCexp.v:2273-2277`,
  `octagons-verified/rocq/OctApi.v:640-644`).
- [C103] `api_oct_assign_cexp` and `api_oct_assign_cexp_hc`: over-approximation, no `int_only_oct` premise, only for the branch
  where `omz_intersects lhs_data lhs_indirect = true`; the result is `OVal s'` whose core is well-formed, contains `e` updated at `lhs_var` with any value, and holds no interval
  and no diamond for `lhs_var` (`octagons-verified/rocq/OctCexp.v:2502-2513`, `octagons-verified/rocq/OctCexp.v:2571-2581`,
  `octagons-verified/rocq/OctApi.v:647-657`, `octagons-verified/rocq/OctApi.v:666-677`). The other branch
  (`octagons-verified/rocq/OctCexp.v:1630-1685`) has no audited statement.
- [C104] `api_oct_finalize_recursive` and `api_oct_finalize_recursive_hc`: core wf for either flag; over-approximation, no
  `int_only_oct` premise, for `intraprocedural = true` only: the result core still contains every `e` that the core of `pre` contains (`octagons-verified/rocq/OctCexp.v:2670-2703`,
  `octagons-verified/rocq/OctApi.v:660-663`, `octagons-verified/rocq/OctApi.v:680-684`). The `false` branch
  (`octagons-verified/rocq/OctCexp.v:1722-1724`) has no concretisation statement.
- [C105] `api_oct_hc_default` and `api_mk_oct_hc_hooks`: none audited; `api_mk_oct_hc_hooks` is the bare record constructor,
  so hooks built with it come with no `wf_oct_hc_hooks` proof (`octagons-verified/rocq/OctApi.v:312-341`).
- [C106] `api_ov_eqb`, `api_diamond_eqb` and `api_bit_ranges_eqb`: none audited; the lemmas `ov_eqb_eq`, `diamond_eqb_eq` and
  `bit_ranges_eqb_eq` state exact equivalence with equality (`octagons-verified/rocq/OctTypes.v:444`,
  `octagons-verified/rocq/OctTypes.v:459`, `octagons-verified/rocq/OctTypes.v:501`).
- [C107] `api_omz_eqb_fast` and `api_vdep_eqb_fast`: none; both take caller-supplied fast equalities
  (`octagons-verified/rocq/OctTypes.v:523-531`, `octagons-verified/rocq/OctApi.v:352-358`).
- [C108] `api_oct_entries` and `api_itv_entries`: none audited; the lemmas `oct_entries_In_iff` and `itv_entries_In_iff`
  exist (`octagons-verified/rocq/OctTypes.v:754`, `octagons-verified/rocq/OctTypes.v:776`).
- [C109] `api_ps_empty`, `api_ps_add_hc`, `api_ps_of_list_hc`, `api_ps_elements` and `api_vdeps_list_find`: aliases of
  `HptSet` functions and of `vdeps_list_find`, with no statement in this stage (`octagons-verified/rocq/OctApi.v:366-376`,
  `octagons-verified/rocq/OctApi.v:543-544`, `octagons-verified/rocq/OctCexp.v:759`).
- [C110] Every `_hc` statement assumes `wf_oct_hc_hooks hc` (for example `octagons-verified/rocq/OctLattice.v:2659-2661`,
  `octagons-verified/rocq/OctTransfer.v:1472-1477`); the statements also rely on `IvalSpec`, `FvalSpec` and `HptmapVerified`
  definitions imported from other stages (`octagons-verified/rocq/Extract.v:6-8`).
- [C111] Premises that restrict inputs: same-kind arguments for the general join, widen and apply forms (C48, C50, C53),
  `1 <= bits` (`octagons-verified/rocq/OctTransfer.v:2446-2454`), `mn <= mx` (`octagons-verified/rocq/OctDiamond.v:822-824`),
  `0 < sz` inside the pointer cases of the expression semantics (`octagons-verified/rocq/OctCexp.v:1789-1803`), and the
  dependency-completeness premise of the kill statements (`octagons-verified/rocq/OctLattice.v:3566-3570`).
- [C112] The CompCert bridge adds `Int`/`Int64` statements: the no-overflow forms require the mathematical result to lie in
  range (for example `octagons-verified/rocq/OctCompCertBridge.v:160-165`, `octagons-verified/rocq/OctCompCertBridge.v:254-259`),
  and the wrap forms state containment after `IvalArith.cast 32` (`octagons-verified/rocq/OctCompCertBridge.v:175-179`).
- [C149] Frama-C-facing compositions and non-`OctApi` roots of `Extract.v`: `api_ov_top_int` and `api_ov_zero_int` have exact
  equations `api_ov_top_int_eq` and `api_ov_zero_int_eq` (`octagons-verified/rocq/OctApi.v:692-699`);
  `api_oct_ext_join_fast_hc`, `api_oct_ext_widen_fast_hc` and `api_oct_ext_narrow_fast_hc` (short-circuiting on a caller
  state equality `eq`) have core well-formedness only (`wf_oct` of `oes_core`, taking `wf_oct_hc_hooks hc` and `wf_oct` of
  both cores, with no premise on `eq`) (`octagons-verified/rocq/OctApi.v:703-743`); `api_oct_ext_relate_bases_cfg_hc` has the
  exact equation `api_oct_ext_relate_bases_cfg_hc_intra` (`Some api_ps_empty` when `intra = true`, none for `intra = false`)
  (`octagons-verified/rocq/OctApi.v:748-750`, `octagons-verified/rocq/OctApi.v:761-763`); `api_oct_ext_filter_bases_cfg_hc`
  and `api_oct_ext_reuse_cfg_hc` have core well-formedness only (`octagons-verified/rocq/OctApi.v:752-759`,
  `octagons-verified/rocq/OctApi.v:765-782`); `IvalSpec.make_or_bottom`, `OctCexp.oct_ctyp_kind` and `OctCexp.oct_cexp_typ`
  have no audited statement in this stage (`octagons-verified/rocq/Extract.v:549-551`,
  `octagons-verified/rocq/OctCexp.v:1208-1209`, `octagons-verified/rocq/OctCexp.v:1247-1254`).

## 5. Fidelity to upstream

- [C113] The `api_*` functions are definitional aliases, for example `api_oct_join` is `OctLattice.oct_join`
  (`octagons-verified/rocq/OctApi.v:148-149`); the functions behind them are written over Patricia maps with their own
  structure rather than line by line from the OCaml (`octagons-verified/rocq/OctLattice.v:1139-1147`,
  `upstream:plugins/eva/src/domains/octagons.ml:1314-1347`).
- [C114] Recorded difference 1, `refute_buggy_self_indirect_sub_delta` and `fixed_self_indirect_satisfies_spec`: the "buggy"
  model is `api_oct_assign_self_shift` with `-delta` and the fixed model forgets `x` when the flag `self_indirect` is set
  (`octagons-verified/rocq/NegativeWitnesses.v:77-88`); the refutation uses the first conjunct of the specification with the
  array witness (`octagons-verified/rocq/NegativeWitnesses.v:92-103`, `octagons-verified/rocq/NegativeWitnesses.v:161-185`).
  The comment ties it to upstream `assign_variable`, which runs `sub_delta` before the intersection test
  (`upstream:plugins/eva/src/domains/octagons.ml:1745-1753`). The guard of `oct_assign_cexp_hc` that forgets the assigned
  variable in this case carries an "Issue #9" comment (`octagons-verified/rocq/OctCexp.v:1626-1629`).
- [C115] Recorded difference 2, `refute_buggy_minuspp_unscaled`, `fixed_minuspp_scaled_satisfies_spec` and
  `fixed_minuspp_witness_includes_20_16`: the models are `api_oct_assume_rel ... REq k` against `REq (k * elem_size)`
  (`octagons-verified/rocq/NegativeWitnesses.v:234-242`), refuted at `p = 20, q = 16`, size 4
  (`octagons-verified/rocq/NegativeWitnesses.v:259-262`, `octagons-verified/rocq/NegativeWitnesses.v:272-315`); the upstream
  site is the `MinusPP` case of `make_octagons` (`upstream:plugins/eva/src/domains/octagons.ml:446-449`).
- [C116] Recorded difference 3, `refute_buggy_eval_ne_missing`, `fixed_eval_ne_satisfies_spec` and
  `fixed_eval_ne_witness_minus_one`: the "buggy" model returns `OUnknown` on `RNe` and otherwise calls `api_oct_eval_cmp`
  (`octagons-verified/rocq/NegativeWitnesses.v:330-341`); the refutation uses the second conjunct of the specification
  (`octagons-verified/rocq/NegativeWitnesses.v:344-376`). Upstream `evaluate_through_octagons` has no `Ne` case
  (`upstream:plugins/eva/src/domains/octagons.ml:520-529`).
- [C117] The three refutations are about Rocq models assembled from the stage's own API functions
  (`octagons-verified/rocq/NegativeWitnesses.v:77-88`, `octagons-verified/rocq/NegativeWitnesses.v:234-242`,
  `octagons-verified/rocq/NegativeWitnesses.v:330-341`), not about `oct_assign_cexp`, `oct_make_octagons` or
  `oct_eval_cexp`; the link to the upstream lines is made by comments (`octagons-verified/rocq/NegativeWitnesses.v:1-27`) and
  by the harness, which runs one C program per difference through `run_framac_eva_octagon`
  (`octagons-verified/diff/diff_probe.ml:1451`, `octagons-verified/diff/diff_probe.ml:1493`,
  `octagons-verified/diff/diff_probe.ml:1529`).
- [C118] Candidate: `make_pair` returns `None` for `x = y` and `oct_add_diamond_hc` then returns the state unchanged
  (`octagons-verified/rocq/OctTypes.v:126-129`, `octagons-verified/rocq/OctLattice.v:996-997`), where upstream `Pair.make`
  asserts `x_id <> y_id` (`upstream:plugins/eva/src/domains/octagons.ml:173`).
- [C119] Candidate: `ov_widen` passes `hints` to `IvalLattice.widen` for integers and an empty list for floats
  (`octagons-verified/rocq/OctDiamond.v:64-70`), and `oct_widen` threads `hints` through (`octagons-verified/rocq/OctLattice.v:1152-1161`);
  upstream `State.widen` ignores `_hints` and `Diamond.widen` calls `Arith.widen = Ival.widen` with two arguments
  (`upstream:plugins/eva/src/domains/octagons.ml:1349`, `upstream:plugins/eva/src/domains/octagons.ml:203`,
  `upstream:plugins/eva/src/domains/octagons.ml:590-591`).
- [C120] Candidate: `diamond_transitive` returns `OBot` when either narrowing is bottom (`octagons-verified/rocq/OctDiamond.v:167-175`)
  and saturation then propagates `OBot` (`octagons-verified/rocq/OctLattice.v:972-991`); upstream `transitive_relation`
  takes `Ival.narrow` with no bottom test and passes the diamond to `add_diamond`
  (`upstream:plugins/eva/src/domains/octagons.ml:1413-1435`, `upstream:plugins/eva/src/domains/octagons.ml:1446-1449`).
- [C121] Candidate: `oct_add_diamond_hc` first inserts the diamond, then saturates `x` with the neighbours of `y`, then `y`
  with the neighbours of `x` in the updated state (`octagons-verified/rocq/OctLattice.v:994-1012`); upstream `add_octagon`
  calls `saturate state y x` and then `saturate state x y`, each of which drops the other variable from the neighbour set,
  and adds the octagon afterwards (`upstream:plugins/eva/src/domains/octagons.ml:1437-1441`,
  `upstream:plugins/eva/src/domains/octagons.ml:1456-1474`).
- [C122] Candidate: `oct_add_diamond_nosat_hc` skips only a top diamond (`octagons-verified/rocq/OctLattice.v:927-929`);
  upstream `add_octagon` also skips an octagon that the intervals already imply (`is_redundant`)
  (`upstream:plugins/eva/src/domains/octagons.ml:1220-1230`, `upstream:plugins/eva/src/domains/octagons.ml:1456-1459`).
  The extended `oct_ext_add_rel_hc` does test redundancy (`octagons-verified/rocq/OctCexp.v:1027-1046`), the core
  `oct_add` does not.
- [C123] Candidate: `oct_forget_var_hc` always removes the variable (`octagons-verified/rocq/OctLattice.v:1196-1206`) and
  `oct_ext_remove_var_hc` always calls it (`octagons-verified/rocq/OctCexp.v:962-972`); upstream `State.remove` returns the
  state unchanged when the variable has no dependency entry (`upstream:plugins/eva/src/domains/octagons.ml:1493-1495`,
  `upstream:plugins/eva/src/domains/octagons.ml:1030-1032`).
- [C124] Candidate: `oct_join_hc`, `oct_widen_hc` and `oct_narrow_hc` rebuild the relation map from the merged diamonds unless a
  fast equality holds (`octagons-verified/rocq/OctLattice.v:1142-1145`, `octagons-verified/rocq/OctLattice.v:1180-1185`);
  upstream joins and widens by union of relations when `infer_intervals` holds and narrows by union
  (`upstream:plugins/eva/src/domains/octagons.ml:1335-1339`, `upstream:plugins/eva/src/domains/octagons.ml:1374-1378`,
  `upstream:plugins/eva/src/domains/octagons.ml:1390`).
- [C125] Candidate: `oct_assign_self_shift_hc` sets the interval of `x` to `+/- vx - delta` (`octagons-verified/rocq/OctTransfer.v:908-920`);
  upstream `sub_delta` removes the interval of `x` and leaves top diamond components untouched
  (`upstream:plugins/eva/src/domains/octagons.ml:1531-1558`).
- [C126] Candidate: `oct_eval_add` and `oct_eval_sub` narrow the diamond component with interval arithmetic even when no diamond
  is stored, and contain no overflow test (`octagons-verified/rocq/OctTransfer.v:639-680`); the closest upstream function,
  `evaluate_through_octagons`, returns `default`, defined as top with all alarms, when the octagons give top and when
  `may_overflow` holds (`upstream:plugins/eva/src/domains/octagons.ml:501`, `upstream:plugins/eva/src/domains/octagons.ml:507`,
  `upstream:plugins/eva/src/domains/octagons.ml:516-519`). `oct_eval_cexp` has both tests
  (`octagons-verified/rocq/OctCexp.v:1521`, `octagons-verified/rocq/OctCexp.v:1531`).
- [C127] Candidate: `ov_narrow_or_left` keeps the left value when narrowing is bottom (`octagons-verified/rocq/OctTransfer.v:605-609`),
  so the evaluations above never report bottom; upstream `extract_expr` returns `Bottom` for a bottom evaluation
  (`upstream:plugins/eva/src/domains/octagons.ml:1619-1620`).
- [C128] Candidate: integer `oct_eval_cmp` decides from `oct_eval_sub`, which uses stored intervals as well as diamonds
  (`octagons-verified/rocq/OctTransfer.v:683-703`), and `oct_eval_cexp` takes this path first for two lvalues with zero offset
  (`octagons-verified/rocq/OctCexp.v:1539-1550`); the upstream comparison branch compares the octagon evaluation of
  `e1 - e2` with the range and, unlike the arithmetic branch, does not narrow it with the operand values
  (`upstream:plugins/eva/src/domains/octagons.ml:520-529`, `upstream:plugins/eva/src/domains/octagons.ml:516`).
- [C129] Candidate: `oct_eval_cmp` on `VKFloat` answers from the stored float intervals with `FvalBackward.forward_comp`
  (`octagons-verified/rocq/OctTransfer.v:704-710`); upstream evaluates comparisons only when `e1` has integral or pointer type
  (`upstream:plugins/eva/src/domains/octagons.ml:520-521`).
- [C130] Candidate: float addition in diamonds is `fval_add_real`, rounding the bounds down and up and returning float top on any
  non-finite bound or set NaN flag (`octagons-verified/rocq/OctDiamond.v:78-96`); upstream uses `Fval.add`/`Fval.sub` with
  `Fval.Real` (`upstream:plugins/eva/src/domains/octagons.ml:215-222`). No statement relates the two.
- [C131] Candidate: `oct_reduce_from_intervals_hc` narrows the stored intervals of the neighbours inside the state
  (`octagons-verified/rocq/OctTransfer.v:816-841`); upstream `reduce_further` returns a list of `(expression, value)`
  reductions for integral or pointer lvalues and does not change the state (`upstream:plugins/eva/src/domains/octagons.ml:1625-1627`,
  `upstream:plugins/eva/src/domains/octagons.ml:1625-1657`).
- [C132] Candidate, noted in source comments but with no negative witness: `oct_make_octagons` builds constraints for
  `PlusPI`/`MinusPI` only when the element size is 1, with a comment that the unscaled octagon is sound only then
  (`octagons-verified/rocq/OctCexp.v:1435-1445`), and `oct_rewrite_exp` drops the right linearisation for pointer arithmetic
  under an "Issue #10" comment (`octagons-verified/rocq/OctCexp.v:1343-1346`); upstream `make_octagons` accepts `PlusPI`/`MinusPI` and `rewrite` scales the
  right operand by `bytesSizeOf` on the left path and has no pointer test on the right path
  (`upstream:plugins/eva/src/domains/octagons.ml:446-449`, `upstream:plugins/eva/src/domains/octagons.ml:358-381`). Only the
  `MinusPP` case has a negative witness (C115).
- [C133] Candidate, noted in a source comment ("Issue #32", `octagons-verified/rocq/OctCexp.v:1698-1699`) but with no negative
  witness: `oct_finalize_recursive_hc` maps `post.modified` through the substitution `subst` before either branch, then kills
  it in `pre` or joins it with `pre`'s `modified` (`octagons-verified/rocq/OctCexp.v:1715-1724`); upstream `finalize_call`
  ignores its recursion argument and uses `post.modified` as is (`upstream:plugins/eva/src/domains/octagons.ml:1828-1833`).
- [C134] Candidate: `oct_ext_reuse_hc` has no intraprocedural branch and returns a conflict flag on bottom
  (`octagons-verified/rocq/OctCexp.v:1165-1187`) (the Frama-C-facing wrapper `api_oct_ext_reuse_cfg_hc` adds the
  intraprocedural branch returning `(previous_output, false)`, `octagons-verified/rocq/OctApi.v:756-759`); upstream `reuse`
  returns `previous_output` when intraprocedural and otherwise reports a failure and drops the relation
  (`upstream:plugins/eva/src/domains/octagons.ml:1904-1913`, `upstream:plugins/eva/src/domains/octagons.ml:1922-1925`).
- [C135] Transcriptions read on both sides: `oct_ext_kill_mzone_hc` returns top on `OMZTop` and joins the zone into `modified`
  (`octagons-verified/rocq/OctCexp.v:1055-1063`) as upstream `kill` does (`upstream:plugins/eva/src/domains/octagons.ml:1659-1666`);
  `oct_ext_top` and `oct_ext_empty` differ only in `modified`, as upstream `top` and `empty` do
  (`octagons-verified/rocq/OctCexp.v:899-903`, `upstream:plugins/eva/src/domains/octagons.ml:1294-1306`).
- [C136] Transcriptions read on both sides: the extended join intersects the variable dependencies and the extended narrow unites
  them (`octagons-verified/rocq/OctCexp.v:919-957`), matching `VariableToDeps.join` (an `inter`) and `VariableToDeps.narrow`
  (an Hptmap `join`) used by upstream `Deps` (`upstream:plugins/eva/src/domains/octagons.ml:831-845`,
  `upstream:plugins/eva/src/domains/octagons.ml:1079-1085`).
- [C137] Transcription read on both sides: interval maps drop a top result on join and widen in Rocq
  (`octagons-verified/rocq/OctLattice.v:1118-1130`) and in upstream `Intervals.join`/`widen`
  (`upstream:plugins/eva/src/domains/octagons.ml:793-807`).

## 6. Limits of what is proved

- [C138] A caller must establish `wf_oct` of every input state and, for most discrete statements, `int_only_oct`
  (`octagons-verified/rocq/OctTransfer.v:1516-1520`); those of `oct_top`, `oct_forget_var`, `oct_kill_zone`,
  `oct_assign_unknown`, `oct_assign_const`, `oct_assign_cexp` and `oct_finalize_recursive` do not take it
  (`octagons-verified/rocq/OctTransfer.v:1698-1701`, `octagons-verified/rocq/OctTransfer.v:1752-1756`,
  `octagons-verified/rocq/OctCexp.v:2571-2581`). The audited statements conclude `gamma_oct_int` of the result but not
  `int_only_oct` of it, and the preservation lemmas such as `oct_add_int_only` are not audited
  (`octagons-verified/rocq/OctTransfer.v:489-492`, `octagons-verified/rocq/Extract.v:138-163`).
- [C139] The OCaml adapter's hooks must satisfy `wf_oct_hc_hooks`; the stage states this as a premise and does not prove it for
  any hooks other than `oct_hc_default` (`octagons-verified/rocq/OctTypes.v:592-596`, `octagons-verified/rocq/OctTypes.v:648-652`).
- [C140] The abstract values attached to `oct_cexp` nodes and the alarm flags of `oct_ctyp` come from the caller; the expression
  statements hold only for evaluations in which those values contain the concrete results
  (`octagons-verified/rocq/OctCexp.v:1766-1814`), and no statement links them to Eva's evaluation.
- [C141] The kill statements require that `os_deps` lists every zone a variable depends on (`octagons-verified/rocq/OctLattice.v:3566-3570`);
  `oct_set_deps` stores whatever list it is given (`octagons-verified/rocq/OctLattice.v:915-925`), so this completeness is the
  caller's obligation.
- [C142] Arithmetic in the discrete statements is over `Z`: `oct_eval_add` contains `e x + e y` with no machine bound
  (`octagons-verified/rocq/OctTransfer.v:1032-1035`); wrap-around enters only through `IvalSpec.z_cast` in
  `oct_assign_int_checked` and through the bridge (`octagons-verified/rocq/OctTransfer.v:2446-2454`,
  `octagons-verified/rocq/OctCompCertBridge.v:175-179`).
- [C143] The statement of `oct_assign_cexp` updates only `lhs_var` in the environment (`octagons-verified/rocq/OctCexp.v:2571-2581`);
  the effect of the write on other variables whose dependencies it touches, which the function handles by removing them
  (`octagons-verified/rocq/OctCexp.v:1600-1625`), is not part of any audited statement.
- [C144] `oct_finalize_recursive_intra_sound` keeps the environment of `pre` unchanged (`octagons-verified/rocq/OctCexp.v:2700-2703`):
  it says the result is weaker than `pre`, not that it contains the state after the call.
- [C145] `Extract.v` realises `positive`, `Z` and `N` as `Zarith_shim.z`, `nat` and `comparison` as OCaml `int`, and `Z`
  operations and `IvalSpec.ediv_eucl`/`erem_eucl` by `Zarith_shim` functions (`octagons-verified/rocq/Extract.v:356-376`,
  `octagons-verified/rocq/Extract.v:378-417`). It also realises `Pos`, `N` and `Z` operations by `Zarith_shim` expressions,
  with `Pos.sub` and `N.sub` written as subtraction clamped at 1 and 0, and `Init.Nat.add` as OCaml `(+)`
  (`octagons-verified/rocq/Extract.v:420-489`, `octagons-verified/rocq/Extract.v:434`, `octagons-verified/rocq/Extract.v:454`,
  `octagons-verified/rocq/Extract.v:463`). `ExtractDiff.v` states the same directives (`octagons-verified/rocq/ExtractDiff.v:28-161`).
- [C146] `Extract.v` realises `BinarySingleNaN.binary_float` as OCaml `float` with the finite constructor and the match function
  written as functions whose body is `assert false`, `mode` as `Float_shim.rmode`, and the `FvalFloat.flt_*` primitives by
  `Float_shim` functions (`octagons-verified/rocq/Extract.v:492-538`); `ExtractDiff.v` states the same directives
  (`octagons-verified/rocq/ExtractDiff.v:164-210`). The `OctApi` header says the extracted OCaml has no `assert false`
  (`octagons-verified/rocq/OctApi.v:9-14`). This digest did not read the extracted file.
- [C147] The harness compares the 57 core operations (`octagons-verified/diff/diff_probe.ml:11`, `octagons-verified/diff/diff_probe.ml:31-107`);
  its Frama-C reference wraps only `Ival`/`Fval` value operations (`octagons-verified/diff/diff_probe.ml:298-436`), and for the
  state operations the Frama-C track is recorded with `~wf:true ~sound:true` (`octagons-verified/diff/diff_probe.ml:1139-1244`).
- [C148] Absent: any statement that relates a Rocq function to the upstream OCaml function it models; fidelity rests on reading
  (every audited statement names only Rocq definitions: `octagons-verified/rocq/Extract.v:25-347`). Absent too: precision
  statements other than the `RNe` specification
  (`octagons-verified/rocq/NegativeWitnesses.v:344-357`), and any statement on the extended state's concrete meaning (C96).
