# Specification digest: `gauges-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/gauges-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `gauges-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage models the Eva gauges domain of one upstream file, `plugins/eva/src/domains/gauges/gauges_domain.ml`
  (1282 lines at the pinned commit): module `G.Bounds` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:40-258`),
  the maps `MV` and `MC` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:271-346`), the loop
  operations, join, inclusion and widening of `G` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:547-751`),
  `G.Gauge`, `translate_exp`, `store_gauge`, `assign` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:778-1091`)
  and parts of module `D` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1095-1274`).
- [C2] The header of `NegativeWitnesses.v` names the file as `src/plugins/eva/domains/gauges/gauges_domain.ml` of
  "Frama-C 34.0~beta" (`gauges-verified/rocq/NegativeWitnesses.v:1-2`); at the pinned commit the file is under
  `plugins/eva/src/domains/gauges/`. The WITNESS line ranges that were compared (632-634, 1057-1075, 547-549,
  739-743) cover the cited code in the pinned file (`gauges-verified/rocq/NegativeWitnesses.v:40-49`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:632-634`).
- [C3] Bounds: `gbounds` is a record of two `option Z`, `None` being minus infinity below and plus infinity above
  (`gauges-verified/rocq/GaugesTypes.v:81-85`); upstream `Bounds.t` is a pair of `Option(Z)` with the same reading
  (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:40-43`).
- [C4] Values: upstream `MV` maps a `Base` to a `Cvalue.V.t`, and its comment restricts the value to an integer
  range or a pointer with a single base address (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:265-273`). The model
  keeps only that shape: `gval` is one `base_id` and one `IvalSpec.itv`, and an integer is a value of base
  `base_null` (`gauges-verified/rocq/GaugesTypes.v:304-321`).
- [C5] `base_id` and `base_null` are aliases of `CvalTypes.base_id` and `CvalTypes.base_null`, and `amap` is an
  alias of the `ptree` of `HptmapVerified`; `itv`, its concretisation and its arithmetic come from `IvalVerified`.
  The definitions behind these aliases are outside the stage (`gauges-verified/rocq/GaugesTypes.v:31-32`,
  `gauges-verified/rocq/GaugesTypes.v:38-40`, `gauges-verified/rocq/GaugesTypes.v:309`).
- [C6] Loop information: `iter_info` is `PreciseIteration (n : Z)` or `MultipleIterations nb coeffs` with `coeffs`
  an `amap gbounds` (`gauges-verified/rocq/GaugesTypes.v:405-411`); upstream has `PreciseIteration of int` and a
  record `{nb; coeffs : MC.t}` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:418`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:466-467`).
- [C7] A state `gstate` is a value map `gs_mv` and a loop list `gs_loops` of `(loop_id * iter_info)`, innermost
  first (`gauges-verified/rocq/GaugesTypes.v:413-417`); `loop_id` is `Z` (`gauges-verified/rocq/GaugesTypes.v:27`).
  Upstream the list is keyed by `Cil_datatype.Stmt` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:514-516`).
- [C8] A gauge is a constant part `g_ct : gval` and coefficients `g_coeffs : list gbounds`, innermost loop first,
  a missing tail being zero (`gauges-verified/rocq/GaugesTypes.v:453-457`); upstream `Gauge.t` is
  `Cvalue.V.t * Bounds.t list` (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:780`).
- [C9] C expressions are not modelled. `gexp` has one constructor per case of `aux_gauge` (leaf, tracked variable,
  cast, unary minus, five binary operators), each node carrying its type and an oracle `option gval` that stands
  for the value `to_v` gives for that node (`gauges-verified/rocq/GaugesTransfer.v:79-104`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:987-1019`).
- [C10] The kernel options read by `fits_in_type` are a record `gconfig` (signed-overflow alarm, unsigned-overflow
  alarm, pointer width), default `(true, false, 64)` (`gauges-verified/rocq/GaugesTransfer.v:48-57`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1036-1038`).
- [C11] Left to the caller: `loc_to_base`, `to_loc`, `tracked_variable` and the valuation; the destination of an
  assignment arrives already classified as `GDVar b`, `GDBases bs` or `GDTop`
  (`gauges-verified/rocq/GaugesTransfer.v:848-858`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:755-762`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:946-962`).
- [C12] Of the three call-handling modes, the model has only the start from the empty state
  (`IntraproceduralNonReferenced`, the value set at `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:30`):
  `g_start_call` binds the arguments into `g_empty` (`gauges-verified/rocq/GaugesTransfer.v:1465-1471`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1200-1208`).
- [C13] `GaugesApi.v` exports no counterpart of `D.extract_expr` (which returns top upstream), `finalize_call`,
  `start_recursive_call` or `relate` (`gauges-verified/rocq/GaugesApi.v:19-717`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1187-1198`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1238-1239`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1257-1260`).
- [C14] Hash-consing is a record of six functions (two interning, four fast equalities) threaded through every
  `_hc` variant; the default record uses the identity and constant `false`
  (`gauges-verified/rocq/GaugesTypes.v:374-394`). Upstream uses named Hptmap caches instead
  (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:38`).
- [C15] `canon_amap`, `canon_iter_info` and `canon_gstate` are the identity; the comment justifies this by a
  canonicity lemma of `HptmapVerified` that is outside the stage (`gauges-verified/rocq/GaugesCexp.v:32-39`).
- [C16] `gstate_ext` adds an absorbing top `GSTop` to `GSVal gs` (`gauges-verified/rocq/GaugesCexp.v:69-71`). The
  glue of the diff harness declares its own wrapper `GTop | GS of GC.gstate`, and its `fallback` returns `GTop`
  (`gauges-verified/diff/diff_probe.ml:1647`, `gauges-verified/diff/diff_probe.ml:1683-1685`).

## 2. Concretisation

- [C17] A concrete state `gcstate` is an environment `gc_env : base_id -> gconc` and a list `gc_lams` of ghost
  loop counters, innermost first; `gconc` is a base and a byte offset, `(0, z)` being the integer `z`
  (`gauges-verified/rocq/GaugesTypes.v:314-316`, `gauges-verified/rocq/GaugesTypes.v:466-471`).
- [C18] `gamma_gb b z` is `IvalSpec.bound_le (gb_lo b) z /\ IvalSpec.bound_ge (gb_hi b) z`; the two predicates are
  imported (`gauges-verified/rocq/GaugesTypes.v:87-88`).
- [C19] `gamma_gv v c` requires the base of `c` to equal `gv_base v` and the offset to satisfy the imported
  `IvalSpec.gamma` of `gv_itv v` (`gauges-verified/rocq/GaugesTypes.v:318-319`).
- [C20] `in_scaled lam c d` holds when `lam = 0` forces `d = 0`, and each finite end `m` of `c` bounds `d` by
  `lam * m`; an infinite end gives no bound. The comment states that this is not "d = k * lam for one k"
  (`gauges-verified/rocq/GaugesTypes.v:473-481`).
- [C21] `gamma_lam ii lam` is `0 <= lam` and `lam` in `nb_of ii`, where `nb_of (PreciseIteration n)` is the
  singleton `n` (`gauges-verified/rocq/GaugesTypes.v:440-444`, `gauges-verified/rocq/GaugesTypes.v:483-484`).
- [C22] `disp_ok cs lams ds` pairs one displacement with each counter, using the head of `cs` with default
  `gb_zero`; `lams` and `ds` must have the same length, and coefficients left over when `lams` is exhausted
  are not read (`gauges-verified/rocq/GaugesTypes.v:488-494`).
- [C23] `gamma_gauge lams g c`: there are `c0` and `ds` with `(fst c, c0)` in `g_ct g`, `disp_ok`, and
  `snd c = c0 + sum_list ds`; the base of `c` is the base of the constant part
  (`gauges-verified/rocq/GaugesTypes.v:496-500`).
- [C24] `gamma_loops` is `Forall2 gamma_lam` over the loop list and the counters, so it fixes the number of
  counters to the number of loops (`gauges-verified/rocq/GaugesTypes.v:502-503`).
- [C25] `gamma_gstate s cs` is `gamma_loops` and, for every base `b` bound to `v` in `gs_mv`, `gamma_gauge` of
  `v` with the coefficients `coeffs_of b (gs_loops s)`; `coeff_of` is `gb_zero` for a `PreciseIteration` loop and
  for an unbound base (`gauges-verified/rocq/GaugesTypes.v:429-447`, `gauges-verified/rocq/GaugesTypes.v:505-511`).
- [C26] Branch that holds of every concrete value: a base with no binding in `gs_mv` is unconstrained, since
  the quantifier ranges over bound bases only (`gauges-verified/rocq/GaugesTypes.v:509-511`). This is the
  upstream reading "for missing bases, no information is stored (i.e. Top)"
  (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:267`).
- [C27] Branch that holds of every value of a component: an infinite end of a coefficient gives the `True`
  branch of `in_scaled` (`gauges-verified/rocq/GaugesTypes.v:480-481`); `GTOther` in `gt_arith_result` and
  `gt_cast_result` is `True` (`gauges-verified/rocq/GaugesTransfer.v:186`, `gauges-verified/rocq/GaugesTransfer.v:202`);
  `GELeaf` is constrained only by its oracle (`gauges-verified/rocq/GaugesTransfer.v:235`); `GDTop` admits every
  post-environment (`gauges-verified/rocq/GaugesTransfer.v:901`).
- [C28] There is no bottom `gstate`. Bottom is `None` of `gb_narrow` (`gauges-verified/rocq/GaugesTypes.v:156-157`),
  `GBBottom` of `g_backward_loop` and `None` of `g_assume` (`gauges-verified/rocq/GaugesTransfer.v:1137-1140`,
  `gauges-verified/rocq/GaugesTransfer.v:1384-1395`). Upstream `assume_exp` returns `` `Bottom `` there
  (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1150`).
- [C29] `g_empty` is the empty map with no loop (`gauges-verified/rocq/GaugesTypes.v:577`); `g_empty_sound`
  covers every environment with an empty counter list only (`gauges-verified/rocq/GaugesTypes.v:919-924`), and
  `companion_messy_join_empty_outside_gamma` states that `g_empty` contains no concrete state of a state with
  a loop (`gauges-verified/rocq/NegativeWitnesses.v:254-255`). Upstream `D.top` is `G.empty`, with the comment
  that it must not be used (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1272-1273`).
- [C30] `g_top s` empties the value map and every coefficient map and keeps the loop stack with its counter
  bounds (`gauges-verified/rocq/GaugesTypes.v:579-587`), as upstream `top` does
  (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:521-526`). `GSTop` concretises to every concrete
  state (`gauges-verified/rocq/GaugesCexp.v:79-83`).
- [C31] `gexp_sem cfg env e c` is a relation: every node's value lies in its oracle when the oracle is `Some`;
  `GEVar b` is `env b`; cast, minus and binary nodes go through an ideal result and `gt_cast_result` or
  `gt_arith_result` (`gauges-verified/rocq/GaugesTransfer.v:220-246`).
- [C32] `gt_arith_result`: for an integer type and an integer ideal result, an enabled overflow alarm requires
  the ideal result to be in range, and the value is the wrapped one; a non-null base is kept unchanged (A1); a
  pointer type wraps an absolute address at the pointer width (A2) (`gauges-verified/rocq/GaugesTransfer.v:165-187`).
- [C33] `gt_cast_result`: an integer is wrapped; a pointer cast to an integer type at least as wide as a pointer
  is kept, and otherwise only its base is fixed to `base_null` (A3) (`gauges-verified/rocq/GaugesTransfer.v:189-203`).
- [C34] `gt_neg_ideal` and `gt_binop_ideal` constrain the ideal result only for integer operands or a pointer
  plus an integer; for two pointers added, or a pointer negated or multiplied, the ideal result is free
  (`gauges-verified/rocq/GaugesTransfer.v:205-218`).
- [C35] `gdest_post`: `GDVar b` sets `b` to some value `c` of the expression and leaves every other base;
  `GDBases bs` leaves every base outside `bs`; `GDTop` is `True` (`gauges-verified/rocq/GaugesTransfer.v:895-902`).

## 3. Well-formedness

- [C36] `wf_gb` requires `lo <= hi` when both ends are finite; `wf_nb` adds a finite lower end `>= 0`; `wf_gv`
  is the imported `IvalSpec.wf` of the interval (`gauges-verified/rocq/GaugesTypes.v:90-102`,
  `gauges-verified/rocq/GaugesTypes.v:312`).
- [C37] `wf_iter_info` is `0 <= n` for `PreciseIteration n`, and `wf_nb nb` with every coefficient `wf_gb` for
  `MultipleIterations`; `wf_gstate` is `am_wf wf_gv` of the value map and `wf_iter_info` for every loop, where
  `am_wf P m` is the imported `wf_ptree m` together with `P` of every bound value
  (`gauges-verified/rocq/GaugesTypes.v:74-75`, `gauges-verified/rocq/GaugesTypes.v:419-427`).
- [C38] `wf_gstate` says nothing about loop identifiers, as the comment of `GaugesLattice.v` states
  (`gauges-verified/rocq/GaugesLattice.v:1493-1495`); `wf_gstate_ext` adds `NoDup (map fst (gs_loops gs))` for
  `GSVal gs` (`gauges-verified/rocq/GaugesCexp.v:73-77`).
- [C39] `wf_gauge` is `wf_gv` of the constant and `wf_gb` of every coefficient
  (`gauges-verified/rocq/GaugesTypes.v:459-460`); `gexp_wf` requires well-formed oracles and types (`bits >= 1`)
  and the operand of `GENeg` to have the node's type; `cfg_wf` is `1 <= cfg_ptr_bits`
  (`gauges-verified/rocq/GaugesTransfer.v:59-66`, `gauges-verified/rocq/GaugesTransfer.v:124-145`).
- [C40] Audited preservation of `wf_gstate`: enter_loop, inc (on `Some`), leave_loop (on `Some`), kill_bases,
  join (on `Some`), narrow, widen (on `Some`) (`gauges-verified/rocq/Extract.v:150-169`); translate_exp (gives
  `wf_gauge`), kill_list, assign, eval_var (gives `wf_gv`), bind_arg(s), start_call
  (`gauges-verified/rocq/Extract.v:199-220`); extract/eval/store gauge, kill_base, kill_pset and top
  (`gauges-verified/rocq/Extract.v:106-118`).
- [C41] Duplicate-free loop identifiers are kept by inc, leave_loop, join and widen (from the first argument),
  narrow, kill_bases, assign and assume, and by enter_loop only when the entered identifier is not already in
  the stack (`gauges-verified/rocq/NegativeWitnesses.v:603-615`, `gauges-verified/rocq/GaugesLattice.v:1510-1512`).
- [C42] Audited preservation of `wf_gstate_ext`: the checked enter_loop, leave_loop, inc, assign_cexp, assume,
  kill_pset (hc), `api_gauges_assume_list` and `api_gauges_assign_cexp_after_assume_hc`
  (`gauges-verified/rocq/GaugesCexp.v:411-413`, `gauges-verified/rocq/GaugesCexp.v:439-441`,
  `gauges-verified/rocq/GaugesCexp.v:464-466`, `gauges-verified/rocq/GaugesCexp.v:544-549`,
  `gauges-verified/rocq/GaugesCexp.v:562-569`, `gauges-verified/rocq/GaugesCexp.v:655-660`,
  `gauges-verified/rocq/GaugesApi.v:743-772`). `Extract.v` audits no
  `wf_gstate_ext` statement for the checked join (plain, `_hc` or `_hc_fast`), widen (plain, `_hc` or `_hc_fast`),
  narrow, kill_bases, start_call or top_preserve_loops (`gauges-verified/rocq/Extract.v:270-271`,
  `gauges-verified/rocq/Extract.v:276-301`).
- [C43] The constructors `api_gb_make`, `api_gv_make`, `api_gauge_make`, `api_iter_multiple` and `api_state_make`
  build values with no well-formedness check and no audited statement, so the `wf_*` premises of every
  statement fall on whoever builds the inputs (`gauges-verified/rocq/GaugesApi.v:19`,
  `gauges-verified/rocq/GaugesApi.v:72`, `gauges-verified/rocq/GaugesApi.v:96-97`,
  `gauges-verified/rocq/GaugesApi.v:121-126`, `gauges-verified/rocq/Extract.v:241-274`).

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C44] `api_empty`: `api_empty_sound`, every environment with no counter is in `gamma api_empty`;
  over-approximation; no premise (`gauges-verified/rocq/GaugesApi.v:230-233`, `gauges-verified/rocq/Extract.v:241`).
- [C45] `api_translate_exp`: `api_translate_exp_sound`; on `Some g`, `wf_gauge g` and `gamma_gauge lams g c` for
  every `c` with `gexp_sem cfg env e c`; over-approximation; premises `cfg_wf`, `gexp_wf e`, `gamma_gstate s cs`,
  and the oracle condition inside `gexp_sem` (`gauges-verified/rocq/GaugesApi.v:235-245`).
- [C46] `api_assign`: `api_assign_sound`; `wf_gstate` and `gamma_gstate` of the result for every `env'` with
  `gdest_post`, counters unchanged; over-approximation; premises `cfg_wf`, `gexp_wf e`
  (`gauges-verified/rocq/GaugesApi.v:247-257`).
- [C47] `api_kill_list`: `api_kill_list_sound`; for every `env'` equal to the old environment outside `bs`;
  over-approximation (`gauges-verified/rocq/GaugesApi.v:259-268`).
- [C48] `api_eval_var`: `api_eval_var_sound`; on `Some v`, `wf_gv v` and `gamma_gv v (env b)`;
  over-approximation; `None` has no statement and the comment reads it as top
  (`gauges-verified/rocq/GaugesApi.v:270-278`, `gauges-verified/rocq/GaugesTransfer.v:1098-1100`).
- [C49] `api_backward_loop`: `api_backward_loop_sound`; the result is not `GBBottom`, and `GBReduced s'` is
  well formed and contains `cs`; over-approximation; premises `wf_gv v`, `NoDup` of the loop identifiers,
  `gamma_gv v (env b)` (`gauges-verified/rocq/GaugesApi.v:280-288`).
- [C50] `api_assume`: `api_assume_sound`; the result is `Some s'` with `wf_gstate s'` and `gamma_gstate s' cs`;
  over-approximation; same premises as `api_backward_loop_sound` (`gauges-verified/rocq/GaugesApi.v:290-296`).
- [C51] `api_start_call`: `api_start_call_sound`; if every `(b, Some v)` has `wf_gv v` and `gamma_gv v (env b)`, the
  result is well formed and contains `(env, [])`; over-approximation (`gauges-verified/rocq/GaugesApi.v:298-306`).
- [C52] `api_enter_loop`: `api_enter_loop_sound`; `(env, lams)` becomes `(env, 0 :: lams)`; over-approximation;
  no further premise (`gauges-verified/rocq/GaugesApi.v:341-349`).
- [C53] `api_inc`: `api_inc_sound`; on `Some s'`, `(env, lam :: lams)` becomes `(env, (lam + 1) :: lams)`;
  over-approximation; premise `api_inc s = Some s'` (`gauges-verified/rocq/GaugesApi.v:351-359`).
- [C54] `api_leave_loop`: `api_leave_loop_sound`; on `Some s'`, the innermost counter is dropped;
  over-approximation; premise `Some s'`; the loop identifier `l` does not occur in the conclusion
  (`gauges-verified/rocq/GaugesApi.v:361-369`).
- [C55] `api_join`: `api_join_sound`; on `Some s`, `wf_gstate s` and both arguments included in `s`;
  over-approximation; premise `Some s` (`gauges-verified/rocq/GaugesApi.v:371-381`).
- [C56] `api_is_included`: `api_is_included_sound`; `true` implies concrete inclusion; soundness of the test
  only, with nothing on `false` (`gauges-verified/rocq/GaugesApi.v:383-388`).
- [C57] `api_widen`: `api_widen_sound`; same shape and premise as `api_join`
  (`gauges-verified/rocq/GaugesApi.v:390-400`).
- [C58] `api_narrow`: `api_narrow_sound`; a concrete state in both arguments is in the result; over-approximation
  of the intersection; `g_narrow` returns its first argument (`gauges-verified/rocq/GaugesApi.v:402-409`,
  `gauges-verified/rocq/GaugesLattice.v:340`).
- [C59] `api_kill_bases`: `api_kill_bases_sound`; every `env'` equal to `env` outside `bs`, same counters;
  over-approximation (`gauges-verified/rocq/GaugesApi.v:411-420`).
- [C60] `api_join_upstream`, `api_widen_upstream`: the audited statements `api_join_upstream_unsound` and
  `api_widen_upstream_unsound` assert, for the stage's transcription under its own concretisation, that some
  well-formed inputs give `Some s` and a concrete state of the second argument outside `s`; no positive
  statement (`gauges-verified/rocq/GaugesApi.v:424-440`).
- [C61] `api_gauges_enter_loop_checked`: `api_gauges_enter_loop_checked_sound`; `wf_gstate_ext` and gamma with
  `0 :: lams` for the first component; nothing is stated about the returned boolean
  (`gauges-verified/rocq/GaugesApi.v:485-494`).
- [C62] `api_gauges_leave_loop_checked`: `api_gauges_leave_loop_checked_sound`; total; `wf_gstate_ext` and gamma with
  the innermost counter dropped (`gauges-verified/rocq/GaugesApi.v:496-505`).
- [C63] `api_gauges_translate_cexp`: `api_gauges_translate_cexp_sound`; as `api_translate_exp_sound` with `gauge_cexp_wf ce` and
  `gexp_sem` on `lower_gauge_cexp ce` (`gauges-verified/rocq/GaugesApi.v:507-515`).
- [C64] `api_gauges_assign_cexp`: `api_gauges_assign_cexp_sound`; `wf_gstate_ext` and gamma for every `env'` with
  `gdest_post` of the lowered expression (`gauges-verified/rocq/GaugesApi.v:517-525`).
- [C65] `api_gauges_is_included_checked_hc`: `api_gauges_is_included_checked_hc_sound`; `true` implies inclusion;
  premises `wf_gauges_hc_hooks h` and `wf_gstate_ext` of both (`gauges-verified/rocq/GaugesApi.v:587-597`).
- [C66] `api_gauges_join_checked_hc`, `api_gauges_widen_checked_hc`: `api_gauges_join_checked_hc_sound` and
  `api_gauges_widen_checked_hc_sound`; a concrete state of either argument is in the result; over-approximation;
  the conclusion has no `wf_gstate_ext` (`gauges-verified/rocq/GaugesApi.v:599-619`).
- [C67] `api_gauges_inc_checked_hc`, `api_gauges_leave_loop_checked_hc`: `api_gauges_inc_checked_hc_sound` and
  `api_gauges_leave_loop_checked_hc_sound`; total; `wf_gstate_ext` and gamma with `lam + 1`, resp. with the counter
  dropped; premise `wf_gauges_hc_hooks h` (`gauges-verified/rocq/GaugesApi.v:621-645`).
- [C68] `api_gauges_kill_pset_checked_hc`: `api_gauges_kill_pset_checked_hc_sound`; every `env'` equal to the old one
  outside the set; premises `wf_gauges_hc_hooks h` and the imported `wf_pset ks`
  (`gauges-verified/rocq/GaugesApi.v:647-655`).
- [C69] `api_gauges_assign_cexp_hc`: `api_gauges_assign_cexp_hc_sound`; as `api_gauges_assign_cexp_sound` with `wf_gauges_hc_hooks h`
  (`gauges-verified/rocq/GaugesApi.v:657-669`).
- [C70] Bounds wrappers `api_gb_zero`, `api_gb_singleton`, `api_gb_inject_range`, `api_gb_enlarge`, `api_gb_join`,
  `api_gb_add`, `api_gb_succ`, `api_gb_neg`, `api_gb_mul_ct`, `api_gb_mul`, `api_gb_to_itv`, `api_gb_from_itv`: no api
  theorem; the audited `gb_*_sound` lemmas state pointwise over-approximation (for example `x + y` in
  `gb_add b1 b2`, `k * x` in `gb_mul_ct k b`) (`gauges-verified/rocq/Extract.v:25-64`,
  `gauges-verified/rocq/GaugesBounds.v:90-136`, `gauges-verified/rocq/GaugesBounds.v:184-185`,
  `gauges-verified/rocq/GaugesBounds.v:275-292`, `gauges-verified/rocq/GaugesBounds.v:362-378`).
- [C71] `api_gb_equal`: `gb_equal_eq`, `true` implies equality; exact equation (`gauges-verified/rocq/GaugesBounds.v:66`).
  `api_gb_is_included`: `gb_is_included_sound`, soundness of the test (`gauges-verified/rocq/GaugesBounds.v:79-80`).
  `api_gb_narrow`: `gb_narrow_sound`, a point of both arguments gives `Some b` containing it
  (`gauges-verified/rocq/GaugesBounds.v:230-232`).
- [C72] `api_gb_delta`: `gb_delta_sound` is existential, every `x` of `i2` is some `k` of `i1` plus a point of the
  result, with premise `wf_gb i1` (`gauges-verified/rocq/GaugesBounds.v:410-412`).
- [C73] `api_gb_widen`: `gb_widen_sound_l` and `gb_widen_sound_r`, both arguments included, for any threshold;
  over-approximation (`gauges-verified/rocq/GaugesBounds.v:450-451`, `gauges-verified/rocq/Extract.v:68-70`).
- [C74] `api_gb_backward_nb`: `gb_backward_nb_sound`; premises `0 <= lam`, `in_scaled lam c d` and `d` in `r`;
  conclusion `lam` in the result (`gauges-verified/rocq/GaugesBounds.v:716-718`).
- [C75] Values `api_gv_of_int` (contains `(base_null, z)`), `api_gv_add`, `api_gv_neg`, `api_gv_scale` (on `Some`, the image of
  the concrete operation), `api_gv_shift` (base kept, offset plus a point of the bounds), `api_gv_project_int` (on
  `Some k`, the concrete value is `(base_null, k)`): the audited `gv_*` lemmas
  (`gauges-verified/rocq/GaugesBounds.v:762-851`, `gauges-verified/rocq/Extract.v:83-93`).
- [C76] Gauges `api_gauge_ct` (no premise), `api_gauge_add`, `api_gauge_neg`, `api_gauge_mul_ct`, `api_gauge_sub` (on
  `Some`), `api_gauge_mul` (on `Some`, the integer product `(base_null, snd c1 * snd c2)`): the audited
  `gauge_*_sound` lemmas, over-approximations (`gauges-verified/rocq/GaugesBounds.v:967-1117`,
  `gauges-verified/rocq/Extract.v:94-105`).
- [C77] `api_extract_gauge`: `g_extract_gauge_sound` (on `Some g`, the value of `b` is in `g`).
  `api_eval_gauge`: `g_eval_gauge_sound`, with premises `wf_gauge g`, `gamma_loops` and `gamma_gauge lams g c`
  (`gauges-verified/rocq/GaugesBounds.v:1193-1195`, `gauges-verified/rocq/GaugesBounds.v:1239-1242`).
- [C78] `api_store_gauge`: `g_store_gauge_sound`, on `Some s'` the state with `b` set to any `c` of the gauge.
  `api_kill_base`: `g_kill_base_sound`, `b` set to any value. `api_top`: `g_top_sound`, any environment with the
  same counters (`gauges-verified/rocq/GaugesBounds.v:1371-1374`, `gauges-verified/rocq/GaugesBounds.v:1459-1462`,
  `gauges-verified/rocq/GaugesBounds.v:1524-1525`).
- [C79] `api_bind_arg`: `g_bind_arg_sound` for `Some v` with `gamma_gv v c`, and `g_bind_arg_none_sound` for `None`
  with the premise that `b` has no binding in the state (`gauges-verified/rocq/GaugesTransfer.v:1502-1521`).
- [C80] `api_gauges_canon_state`: `canon_gstate_sound`, an iff with the input's concretisation; exact equation
  (`gauges-verified/rocq/GaugesCexp.v:59-60`).
- [C81] `api_gauges_is_included_checked`, `api_gauges_join_checked`, `api_gauges_widen_checked`, `api_gauges_inc_checked`,
  `api_gauges_assume_checked`: no api theorem; the audited `gauges_*_checked_sound` lemmas give inclusion
  soundness, over-approximation of either argument, the `lam + 1` step (total), and existence of a sound
  `Some s'` (`gauges-verified/rocq/GaugesCexp.v:477-528`, `gauges-verified/rocq/GaugesCexp.v:562-569`).
- [C82] `api_gauges_kill_bases_checked`, `api_gauges_kill_bases_checked_hc`, `api_gauges_start_call_checked` and
  `api_gauges_start_call_checked_hc`: only
  `gauges_kill_bases_checked_hc_eq` and `gauges_start_call_checked_hc_eq` are audited, exact equations between the
  hooked and the default variant; no statement on concrete values (`gauges-verified/rocq/GaugesCexp.v:644-646`,
  `gauges-verified/rocq/GaugesCexp.v:680-683`, `gauges-verified/rocq/Extract.v:298-300`). The checked kill drops
  `base_null` from the list before killing (`gauges-verified/rocq/GaugesCexp.v:165-175`).
- [C83] No audited statement names `gb_classify_sign`, `div_towards_minus_infty`, `div_towards_plus_infty`,
  `gv_of_itv` or `gv_eqb`, so `api_gb_classify_sign`, `api_div_towards_minus_infty`, `api_div_towards_plus_infty`,
  `api_gv_of_itv` and `api_gv_eqb` have none (`gauges-verified/rocq/Extract.v:25-146`,
  `gauges-verified/rocq/GaugesTypes.v:237-257`, `gauges-verified/rocq/GaugesBounds.v:1569-1570`).
- [C84] `api_fits_in_type`, `api_fits_in_type_upstream`, `api_gauge_from_state_upstream`, `api_translate_exp_upstream`
  and `api_assign_upstream` have no soundness statement; for the `_upstream` ones the audited statements are
  counterexamples, and for `api_gauge_from_state_upstream` the exact equation `g_gauge_from_state_upstream_dense`
  (equal to `g_extract_gauge` under the premise `gt_dense b (gs_loops s)`) (`gauges-verified/rocq/GaugesApi.v:179-208`,
  `gauges-verified/rocq/Extract.v:221-225`, `gauges-verified/rocq/GaugesTransfer.v:1771-1772`).
- [C85] `api_gauges_narrow_checked`, `api_gauges_top_preserve_loops`, `api_gauges_eval_var_checked`,
  `api_gauges_gv_make_checked`, `api_gauges_ext_top` and `api_gauges_ext_empty` have no audited statement of their
  own (`gauges-verified/rocq/Extract.v:276-301`, `gauges-verified/rocq/GaugesCexp.v:85-86`,
  `gauges-verified/rocq/GaugesCexp.v:125-130`, `gauges-verified/rocq/GaugesCexp.v:192-225`); `api_gauges_eval_opt_var`
  wraps `gauges_eval_var_checked` with an audited soundness statement (C129).
- [C86] Constructors, projections and helpers with no statement: `api_gb_make`, `api_gb_lo`, `api_gb_hi`,
  `api_gv_make`, `api_gv_base`, `api_gv_itv`, `api_gauge_make`, `api_gauge_ct_part`, `api_gauge_coeffs`,
  `api_iter_precise`, `api_iter_multiple`, `api_state_make`, `api_state_values`, `api_state_loops`, `api_find_value`,
  `api_coeffs_of` (`gauges-verified/rocq/GaugesApi.v:19-23`, `gauges-verified/rocq/GaugesApi.v:72-76`,
  `gauges-verified/rocq/GaugesApi.v:96-101`, `gauges-verified/rocq/GaugesApi.v:119-140`); likewise `api_config_make`, `api_config_default`, `api_typ_int`, `api_typ_ptr`, `api_typ_other`,
  `api_exp_leaf`, `api_exp_var`, `api_exp_cast`, `api_exp_neg`, `api_exp_bin`, `api_dest_var`, `api_dest_bases`,
  `api_dest_top`, `api_mk_gauges_hc_hooks`, `api_mc_cardinal`, `api_mc_to_list`, `api_ps_empty`, `api_ps_of_list_hc`
  (`gauges-verified/rocq/GaugesApi.v:156-177`, `gauges-verified/rocq/GaugesApi.v:197-201`,
  `gauges-verified/rocq/GaugesApi.v:531-550`).
- [C87] `api_iter_multiple`, `api_state_make` and `api_state_values` convert between lists and maps with
  `am_of_list` and `am_to_list`; no audited statement relates the map to the list (for example, which binding
  wins on a repeated key) (`gauges-verified/rocq/GaugesApi.v:121-128`, `gauges-verified/rocq/Extract.v:241-301`).
- [C88] Premise restricting inputs: `NoDup` of the loop identifiers for backward_loop and assume, which
  `wf_gstate` does not give; `refute_backward_loop_distinct_ids` states that the statement fails without it
  (`gauges-verified/rocq/GaugesApi.v:280-296`, `gauges-verified/rocq/NegativeWitnesses.v:585-600`).
- [C89] Premise restricting inputs: `= Some` for inc, leave_loop, join and widen; `None` comes from an empty stack,
  an identifier other than the innermost one, or two stacks with different identifiers, and has no statement
  (`gauges-verified/rocq/GaugesLattice.v:62-87`, `gauges-verified/rocq/GaugesLattice.v:185-201`,
  `gauges-verified/rocq/NegativeWitnesses.v:282-284`).
- [C90] Assumption on another component: `gexp_sem` requires every node's value to lie in its oracle, so the
  translation and assignment statements assume that the values supplied by the other domains (`to_v`) are
  sound for every sub-expression (`gauges-verified/rocq/GaugesTransfer.v:88-91`,
  `gauges-verified/rocq/GaugesTransfer.v:220-233`).
- [C91] Assumption on the evaluator: A1, A2 and A3 are written into `gt_arith_result` and `gt_cast_result` and
  stated in a comment; they are definitions of the concrete semantics, not proved facts
  (`gauges-verified/rocq/GaugesTransfer.v:19-33`, `gauges-verified/rocq/GaugesTransfer.v:175-203`).
- [C92] Premise restricting inputs: `gexp_wf` requires the operand of `GENeg` to have the node's type; the
  comment explains that upstream checks a negation against the operand's type while the evaluator wraps at the
  node's type (`gauges-verified/rocq/GaugesTransfer.v:130-145`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:999-1000`). `lower_gauge_cexp` sets that type by
  construction (`gauges-verified/rocq/GaugesCexp.v:253-255`).
- [C93] Assumption on the hooks: `wf_gauges_hc_hooks` requires both interning functions to be the identity, and
  every `_hc` statement takes it as a premise (`gauges-verified/rocq/GaugesTypes.v:383-389`,
  `gauges-verified/rocq/GaugesApi.v:587-669`, `gauges-verified/rocq/GaugesApi.v:719-741`,
  `gauges-verified/rocq/GaugesApi.v:758-772`).
- [C94] The CompCert bridge states translation soundness against Clight `eval_expr` under `cfg_ptr_bits cfg = 64`,
  `bridge_no_alarm` and a defined value (`gauges-verified/rocq/GaugesCompCertBridge.v:1199-1206`), on a fragment
  where tracked variables are Clight temporaries (`gauges-verified/rocq/GaugesCompCertBridge.v:11-15`,
  `gauges-verified/rocq/GaugesCompCertBridge.v:37-40`).
- [C129] Frama-C-facing compositions (`gauges-verified/rocq/GaugesApi.v:677-784`, audited at
  `gauges-verified/rocq/Extract.v:270-274`) and `GaugesTypes.base_null`: `api_gauges_join_checked_hc_fast` and
  `api_gauges_widen_checked_hc_fast` have `api_gauges_join_checked_hc_fast_sound` and
  `api_gauges_widen_checked_hc_fast_sound` (over-approximation of either argument, premises `wf_gauges_hc_hooks h`,
  `eq a b = true -> a = b` and `wf_gstate_ext` of both inputs; conclusion has no `wf_gstate_ext`,
  `gauges-verified/rocq/GaugesApi.v:677-684`, `gauges-verified/rocq/GaugesApi.v:719-741`); `api_gauges_assume_list`
  has `api_gauges_assume_list_sound` (over-approximation yielding `Some s'` with `wf_gstate_ext s'` and
  `gamma_gstate_ext s' cs` when every `(b, v)` in `facts` satisfies `wf_gv v /\ gamma_gv v (gc_env cs b)`,
  `gauges-verified/rocq/GaugesApi.v:687-700`, `gauges-verified/rocq/GaugesApi.v:743-756`);
  `api_gauges_assign_cexp_after_assume_hc` has `api_gauges_assign_cexp_after_assume_hc_sound` (over-approximation
  yielding `Some s'` with `wf_gstate_ext s'` and `gamma_gstate_ext s' (mk_gcs env' (gc_lams cs))` under the combined
  premises of `api_gauges_assume_list_sound` and `api_gauges_assign_cexp_hc_sound`,
  `gauges-verified/rocq/GaugesApi.v:703-709`, `gauges-verified/rocq/GaugesApi.v:758-772`); `api_gauges_eval_opt_var`
  has `api_gauges_eval_opt_var_sound` (on `Some v`, `exists b, ob = Some b /\ wf_gv v /\ gamma_gv v (gc_env cs b)`;
  `None` carries no claim, `gauges-verified/rocq/GaugesApi.v:713-717`, `gauges-verified/rocq/GaugesApi.v:774-784`);
  `GaugesTypes.base_null` is an alias of `CvalTypes.base_null` with no statement in this stage
  (`gauges-verified/rocq/Extract.v:578`, `gauges-verified/rocq/GaugesTypes.v:32`).

## 5. Fidelity to upstream

- [C95] The bounds operations transcribe `Bounds` closely: `equal`, `is_included`, `delta`, `join`, `add`, `narrow`
  (`None` for `` `Bottom ``), `succ`, `neg`, `mul_ct`, `mul` with `mul_inf`, `widen` with threshold, `classify_sign`,
  `div_towards_*` and `backward_nb` (`gauges-verified/rocq/GaugesTypes.v:130-298`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:64-256`).
- [C96] `MultipleIterations.widen` (lower end forced to 0 when widened to minus infinity), `IterationInfo.is_included`
  and `restrict` are transcribed (`gauges-verified/rocq/GaugesLattice.v:122-135`,
  `gauges-verified/rocq/GaugesLattice.v:232-292`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:442-462`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:496-508`).
- [C97] `inc`, `leave_loop`, `enter_loop`, `join_consecutive_lambda`, `join_iterations`, `join` and `widen` follow the
  upstream structure, including `if joined_iter then ctj else MV.widen ct1 ctj` and `widen_l` only when
  `ctj = ct2` (`gauges-verified/rocq/GaugesLattice.v:57-224`, `gauges-verified/rocq/GaugesLattice.v:310-324`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:547-751`).
- [C98] `translate_exp` follows `aux`, `aux_gauge`, `aux_binop` and `fits_in_type`; `strict = false` is the upstream
  path (truncating `gauge_from_state`, unguarded `fits_in_type`) and `strict = true` the verified one
  (`gauges-verified/rocq/GaugesTransfer.v:336-368`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:979-1053`).
- [C99] Recorded by witness `join_iterations_swap` (class design): the `| 1 ->` branch binds the map computed
  from `ct2` to `ct1`; `refute_join_iterations_swap` and `refute_join_iterations_swap_widen` hold of
  `g_join_upstream` and `g_widen_upstream` (`gauges-verified/rocq/NegativeWitnesses.v:40`,
  `gauges-verified/rocq/NegativeWitnesses.v:131-154`, `gauges-verified/rocq/GaugesLattice.v:164-168`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:632-634`).
- [C100] Recorded by witness `messy_join` (design): upstream `join` returns `empty` on `MessyJoin`, `widen` lets it
  escape, `is_included` uses `List.for_all2`; the model gives `None` and `false`; `refute_messy_join` holds of a
  join that returns `g_empty` there (`gauges-verified/rocq/NegativeWitnesses.v:41`,
  `gauges-verified/rocq/NegativeWitnesses.v:200-218`, `gauges-verified/rocq/NegativeWitnesses.v:264`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:670-674`).
- [C101] Recorded by witness `pointer_narrow_cast` (class bug, diff entry `bug_gauges_pointer_narrow_cast`):
  upstream keeps the gauge of a pointer cast to any integer type; the verified `fits_in_type` refuses a cast to
  a type narrower than a pointer (`gauges-verified/rocq/NegativeWitnesses.v:42`,
  `gauges-verified/rocq/NegativeWitnesses.v:365-411`, `gauges-verified/rocq/GaugesTransfer.v:306-315`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1043-1050`).
- [C102] Recorded by witness `absolute_pointer_wrap` (class bug, diff entry `bug_gauges_absolute_pointer_wrap`):
  upstream skips the range check of a non-cast operation of pointer type when the unsigned-overflow alarm is
  on; the verified version never skips it for `GTPtr` (`gauges-verified/rocq/NegativeWitnesses.v:43`,
  `gauges-verified/rocq/NegativeWitnesses.v:444-458`, `gauges-verified/rocq/GaugesTransfer.v:297-304`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1035-1039`).
- [C103] Recorded by witness `gauge_from_state_truncation` (design): upstream stops the coefficient list at the
  first `MultipleIterations` loop without a binding; the model uses the total `g_extract_gauge`
  (`gauges-verified/rocq/NegativeWitnesses.v:44`, `gauges-verified/rocq/GaugesTransfer.v:265-282`,
  `gauges-verified/rocq/GaugesTypes.v:589-596`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:964-977`).
- [C104] Recorded by witnesses `backward_loop_distinct_ids` (precond), `store_gauge_precise_coeff` (precond),
  `empty_loop_stack` (precond), `bounds_delta_not_pointwise` (design) and `mul_ct_zero_imprecise` (design); the last
  two leave the operation as upstream has it (`gauges-verified/rocq/NegativeWitnesses.v:45-49`,
  `gauges-verified/rocq/NegativeWitnesses.v:14-18`).
- [C105] Recorded in a comment only: when the base of `v` differs from the stored base, upstream gets an empty
  interval and `from_ival` raises (so says the Rocq comment), while `g_backward_loop` answers `GBNone`
  (`gauges-verified/rocq/GaugesTransfer.v:1187-1190`, `gauges-verified/rocq/GaugesTransfer.v:1207`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:926-941`); and `g_replace_nb` returns `[]` where
  `replace` is `assert false` (`gauges-verified/rocq/GaugesTransfer.v:1164-1179`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:913-921`).
- [C106] Recorded in a comment only: `g_kill_base` removes any base and leaves the `tracked_variable` test to the
  caller, while upstream `kill_base` removes only a tracked `Base.Var`
  (`gauges-verified/rocq/GaugesTypes.v:645-657`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:764-774`).
  Not recorded: upstream `D.kill` first keeps only bases that `Base.to_varinfo` maps to a C variable, while the
  model's kill functions take the base list or set from the caller
  (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1126-1134`, `gauges-verified/rocq/GaugesLattice.v:93-97`).
- [C107] Recorded in a comment only: `gv_add` returns `None` for two pointers, standing for `Untranslatable` via
  `sanitize_v` (`gauges-verified/rocq/GaugesTypes.v:329-336`); the oracle comment lists variable validity as a
  reason for `None` (`gauges-verified/rocq/GaugesTransfer.v:88-91`), and `gauges_gv_make_checked` rejects a weak
  base flagged by the caller (`gauges-verified/rocq/GaugesCexp.v:222-225`). Upstream `sanitize_v` also rejects a
  non-integer offset and a base of variable validity (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:823-837`).
- [C108] Recorded in a comment only: re-entering a loop already in the stack gives `(GSTop, true)` in
  `gauges_enter_loop_checked`, while upstream `enter_loop` pushes unconditionally
  (`gauges-verified/rocq/GaugesCexp.v:132-144`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:736-737`).
- [C109] Recorded in a comment only: `g_assume` is the `backward_loop` step of `assume_exp`; the reduction flag,
  the lvalue test, `find_loc`, `loc_to_base` and a bottom value are left to the caller
  (`gauges-verified/rocq/GaugesTransfer.v:1384-1395`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1136-1156`).
- [C110] Candidate, not recorded: `g_eval_shift` returns `gb_zero` when the gauge has more coefficients than the
  state has loops, and multiplies a coefficient facing `PreciseIteration n` by `[n, n]`; upstream `eval_gauge`
  is `assert false` in the first case and asserts a zero coefficient in the second
  (`gauges-verified/rocq/GaugesTypes.v:598-607`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:876-891`).
- [C111] Candidate, not recorded: `g_store_coeffs_hc` returns `Some []` when the loops run out, dropping the
  remaining coefficients; upstream `store_gauge` is `assert false` on that case
  (`gauges-verified/rocq/GaugesTypes.v:612-616`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1063`).
- [C112] Candidate, not recorded: `widen_l_hc` returns `lj` on lists of different lengths and does not compare the
  identifiers of the two lists, and `widen_ii_hc` returns `ij` for `MultipleIterations` against `PreciseIteration`;
  upstream asserts in these three cases (`gauges-verified/rocq/GaugesLattice.v:284-304`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:702-711`).
- [C113] Candidate, not recorded: loop identity is `Z.eqb` on integer identifiers in the model and physical
  equality `==` on statements upstream (`gauges-verified/rocq/GaugesLattice.v:80`,
  `gauges-verified/rocq/GaugesLattice.v:191`, `gauges-verified/rocq/GaugesLattice.v:299`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:616`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:720`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:917`).
- [C114] Candidate, not recorded: `PreciseIteration` holds a `Z` in the model and an OCaml `int` upstream, and
  `gb_inject_range` takes `Z` where upstream converts ints with `Z.of_int`
  (`gauges-verified/rocq/GaugesTypes.v:121-122`, `gauges-verified/rocq/GaugesTypes.v:410`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:55-56`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:554`).
- [C115] Candidate, not recorded: upstream `MV.widen` keeps `Cvalue.V.widen b1 b2` for every key of both maps; the
  model's `gv_widen_idem`, the combining function given to the imported `pt_inter_hc`, returns `None` when the
  two bases differ, and `g_widen` passes
  an empty hint list to `IvalLattice.widen` (`gauges-verified/rocq/GaugesBounds.v:1729-1735`,
  `gauges-verified/rocq/GaugesBounds.v:1791-1793`, `gauges-verified/rocq/GaugesLattice.v:333-334`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:282-285`).
- [C116] Candidate, not recorded: upstream `D.assign` first applies `update valuation` (the reductions of
  `assume_exp` over the valuation) and then `G.assign`; `g_assign` has no such step
  (`gauges-verified/rocq/GaugesTransfer.v:869-883`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1169-1170`),
  while the Frama-C-facing wrapper `api_gauges_assign_cexp_after_assume_hc` composes `gauges_assume_list` before
  `gauges_assign_cexp_hc` (`gauges-verified/rocq/GaugesApi.v:703-709`).
- [C117] Candidate, not recorded: upstream `to_val` raises `Unassignable` (an uninitialised, escaping or top
  value) and `D.assign` then applies `D.kill` to the whole location; in the model an oracle `None` only makes
  that node fall back to its parent's oracle (`gauges-verified/rocq/GaugesTransfer.v:258-263`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1176-1185`,
  `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1025-1027`).
- [C118] Candidate, not recorded: `D.start_call` stores an argument only for a tracked formal whose value is
  initialised, not escaping and accepted by `Gauge.ct` (`sanitize_v`); `g_bind_arg_hc` stores any `Some v`, and
  `api_gauges_start_call_checked` adds no check (`upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:1213-1227`,
  `gauges-verified/rocq/GaugesTransfer.v:1441-1453`, `gauges-verified/rocq/GaugesCexp.v:215-217`).
- [C119] Wrapper choice with no upstream counterpart: `gauges_narrow_checked` returns the other argument when one
  is `GSTop`; on two `GSVal` it returns the first, as upstream `narrow x _y` returns `x`
  (`gauges-verified/rocq/GaugesCexp.v:125-130`, `upstream:plugins/eva/src/domains/gauges/gauges_domain.ml:734`).

## 6. Limits of what is proved

- [C120] A caller must establish that a loop is not entered again before it is left: `g_enter_loop` keeps the
  identifiers distinct only under that condition, and the witness file calls it an assumption about the
  caller, not a theorem (`gauges-verified/rocq/GaugesLattice.v:1510-1512`,
  `gauges-verified/rocq/NegativeWitnesses.v:570-574`).
- [C121] A caller must supply oracles and destinations that match the concrete execution (`gexp_sem`,
  `gdest_post`) and must decide which bases are tracked; no statement of the stage establishes them
  (`gauges-verified/rocq/GaugesTransfer.v:220-246`, `gauges-verified/rocq/GaugesTransfer.v:895-902`,
  `gauges-verified/rocq/GaugesTypes.v:645`).
- [C122] No audited statement states `wf_gstate_ext` of the result of the checked join or widen (plain, hooked or
  hooked-fast), while the next hc statement needs it; the ingredients (`g_join_wf`, `g_widen_wf`, `g_join_nodup`,
  `g_widen_nodup`) are audited on `g_join` and `g_widen` only (`gauges-verified/rocq/GaugesApi.v:599-632`,
  `gauges-verified/rocq/GaugesApi.v:719-741`, `gauges-verified/rocq/Extract.v:160`, `gauges-verified/rocq/Extract.v:166`,
  `gauges-verified/rocq/Extract.v:187`, `gauges-verified/rocq/Extract.v:190`).
- [C123] No audited statement concerns termination of the widening or stabilisation of increasing chains;
  `gb_widen` and `g_widen` have over-approximation statements only (`gauges-verified/rocq/Extract.v:68-70`,
  `gauges-verified/rocq/Extract.v:166-171`).
- [C124] No audited statement says that `false` of `g_is_included` implies non-inclusion; the audited statements
  about it are soundness from `true`, the one-directional `mv_is_included_spec` and `mc_is_included_spec`, and
  `false` on stacks of different depths (`gauges-verified/rocq/GaugesApi.v:383-388`,
  `gauges-verified/rocq/GaugesBounds.v:1910-1913`, `gauges-verified/rocq/GaugesBounds.v:2211-2214`,
  `gauges-verified/rocq/NegativeWitnesses.v:305-306`). None states that a `GBNone` of backward_loop could not have
  been a reduction, or that a result is the least one (`gauges-verified/rocq/GaugesApi.v:280-288`).
- [C125] `Extract.v` imports `ExtrOcamlBasic` (`gauges-verified/rocq/Extract.v:2`) and realises `positive`, `Z` and `N` as `Zarith_shim.z`, `nat` and `comparison` as OCaml `int`, and
  `Init.Nat.add` as `(+)` (`gauges-verified/rocq/Extract.v:431-451`, `gauges-verified/rocq/Extract.v:540`). It
  replaces the `Z` operations by `Zarith_shim` functions, `IvalSpec.ediv_eucl` by `z_ediv`, and
  realises `Pos.sub` as `max 1 (a - b)`, `N.sub` as `max 0 (a - b)`, `Z.to_N` and `Z.to_pos` through `max`
  (`gauges-verified/rocq/Extract.v:453-492`, `gauges-verified/rocq/Extract.v:509`,
  `gauges-verified/rocq/Extract.v:530`, `gauges-verified/rocq/Extract.v:546`). `ExtractDiff.v` states the same
  directives (`gauges-verified/rocq/ExtractDiff.v:25-160`).
- [C126] Extraction is split into two files under the same directives: `Extract.v` audits 384 theorems
  (`gauges-verified/rocq/Extract.v:11-12`) and extracts `gauges_core_rocq.ml` with 35 Frama-C-facing roots
  (`GaugesTypes.base_null` and 34 `GaugesApi.api_*` operations, `gauges-verified/rocq/Extract.v:568-612`), while
  `ExtractDiff.v` extracts `gauges_diff_rocq.ml` for the differential harness with 131 roots (`GaugesTypes.base_null`
  and 130 `GaugesApi.api_*` operations from `api_gb_make` to `api_gauges_eval_opt_var`,
  `gauges-verified/rocq/ExtractDiff.v:162-295`).
- [C127] The diff glue answers `None` of `api_inc` and `api_leave_loop` with `fallback`, which counts the case and
  returns `GTop`, and calls the unchecked `api_enter_loop` with the statement number as identifier
  (`gauges-verified/diff/diff_probe.ml:1683-1685`, `gauges-verified/diff/diff_probe.ml:1828-1832`).
- [C128] Absent: a statement on `api_gauges_enter_loop_checked`'s boolean, on `api_mc_cardinal` and `api_mc_to_list`,
  and any statement relating `gb_to_itv`/`gb_from_itv` round trips beyond membership
  (`gauges-verified/rocq/GaugesApi.v:485-494`, `gauges-verified/rocq/GaugesApi.v:543-545`,
  `gauges-verified/rocq/GaugesBounds.v:270-285`).
