# Specification digest: `taint-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/taint-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `taint-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage models the taint domain of `plugins/eva/src/domains/taint_domain.ml`. The upstream record
  `taint_state` has the fields `locs_data` and `locs_control` (type `Memory_zone.t`), `assume_stmts`
  (`Stmt.Set.t`) and `tainted_call` (bool); the Rocq record `single_taint_state` has one field for each:
  `ts_data`, `ts_control` (type `tzone`), `ts_assumes` (type `stmt_set`) and `ts_tainted_call` (bool).
  `upstream:plugins/eva/src/domains/taint_domain.ml:116-131` `taint-verified/rocq/TaintTypes.v:518-523`
- [C2] `Memory_zone.t` is represented by `tzone`, either `TZTop bs org` (a set of bases and an origin) or
  `TZMap m` (a Patricia tree from a base to an `int_intervals` of bit offsets). Two bridges to the
  `ModelVerified` type `zone`, `tzone_to_zone` and `zone_to_tzone`, are proved to keep the concretisation
  (`tzone_to_zone_gamma`, `zone_to_tzone_gamma`).
  `taint-verified/rocq/TaintZone.v:126-128` `taint-verified/rocq/TaintZone.v:190-210`
  `taint-verified/rocq/TaintZone.v:293-295` `taint-verified/rocq/TaintZone.v:417-418`
- [C3] `Stmt.Set.t` becomes `stmt_set := pset` over `stmt_id := Z`, and the string-keyed map
  `LatticeMultiTaint` with its `Top` bound becomes `multi_taint_state`, `MTTop | MTMap (ptree
  single_taint_state)`, keyed by integer namespaces; the names default, private and public are the
  integers 0, 1 and 2. Statement and namespace identifiers are integers chosen by the caller.
  `upstream:plugins/eva/src/domains/taint_domain.ml:258-267` `upstream:plugins/eva/src/domains/taint_domain.ml:330-334`
  `taint-verified/rocq/TaintTypes.v:277-294` `taint-verified/rocq/TaintTypes.v:544-546`
- [C4] The single-state lattice functions `empty`, `top`, `join`, `widen`, `narrow`, `is_included` and
  `intersects` are modelled by `ts_empty` and by `ts_top`, `ts_join`, `ts_widen`, `ts_narrow`,
  `ts_is_included` and `ts_intersects`.
  `upstream:plugins/eva/src/domains/taint_domain.ml:198-240` `taint-verified/rocq/TaintTypes.v:670-671`
  `taint-verified/rocq/TaintState.v:28-91`
- [C5] The single-state transfer functions `filter_active_tainted_assumes`, `assign_aux`, `assign`,
  `assume`, `start_call` and `finalize_call` are modelled by `ts_filter_assumes`, `ts_assign_aux`,
  `ts_assign`, `ts_assume`, `ts_start_call` and `ts_finalize_call`. The Rocq comments cite the upstream
  lines 358-364, 460-474, 476-488 and 544-548, and at this commit those lines hold these functions.
  `upstream:plugins/eva/src/domains/taint_domain.ml:358-548` `taint-verified/rocq/TaintDomain.v:100-104`
  `taint-verified/rocq/TaintDomain.v:140-141` `taint-verified/rocq/TaintDomain.v:363` `taint-verified/rocq/TaintDomain.v:381`
- [C6] The multi-state transfers (`TransferMultiTaint.assign`, `assume`, `start_call`, `finalize_call`)
  are modelled by `mt_assign`, `mt_assume`, `mt_start_call` (each maps the single function over the
  bound namespaces) and `mt_finalize_call` (a merge of the two maps).
  `upstream:plugins/eva/src/domains/taint_domain.ml:605-660` `taint-verified/rocq/TaintDomain.v:1323-1360`
- [C7] The domain functions `logic_assign`, `enter_scope`, `remove_bases`, `leave_scope`, `relate`,
  `filter` and `reuse` are modelled by `ts_logic_assign` / `mt_logic_assign`, `mt_enter_scope`,
  `mt_remove_bases`, `mt_leave_scope`, `mt_relate`, `mt_filter` and `mt_reuse`; the API functions
  `is_tainted` and `taint_names_by_kind` by `mt_is_tainted` and `mt_taint_names_by_kind`.
  `upstream:plugins/eva/src/domains/taint_domain.ml:708-805` `upstream:plugins/eva/src/domains/taint_domain.ml:1191-1236`
  `taint-verified/rocq/TaintDomain.v:1362-1379` `taint-verified/rocq/TaintDomain.v:1488-1518`
  `taint-verified/rocq/TaintState.v:1108-1192`
- [C8] The ACSL predicate functions `reduce_by_taint_predicate`, `reduce_by_predicate`,
  `evaluate_taint_term`, `evaluate_taint_predicate` and `evaluate_predicate` are modelled by `taint_pred`,
  `eval_taint_leaf_hc`, `eval_taint_pred_hc` and `reduce_taint_pred_hc`; the three predicate names
  `\tainted`, `\tainted_directly`, `\tainted_indirectly` correspond to `ATBoth`, `ATDirect`, `ATIndirect`.
  `upstream:plugins/eva/src/domains/taint_domain.ml:1005-1096` `taint-verified/rocq/TaintCexp.v:971-1040`
  `taint-verified/rocq/TaintDomain.v:1417-1420`
- [C9] Two parts of the model concern Eva's engine, not `taint_domain.ml`: the bases of a Mem_exec cache
  entry (`Domain.filter` on the input and output bases, `Domain.reuse` on a hit) through
  `memexec_extend_bases`, and the merge of trace partitions through `partitions_must_merge`,
  `ts_merge_partitions` and `ts_partition_merge_assign`. The module header says these serve an engine
  patch.
  `upstream:plugins/eva/src/engine/mem_exec.ml:166` `upstream:plugins/eva/src/engine/mem_exec.ml:183`
  `upstream:plugins/eva/src/engine/mem_exec.ml:222-234` `taint-verified/rocq/TaintEngineHooks.v:1-26`
  `taint-verified/rocq/TaintEngineHooks.v:41-47` `taint-verified/rocq/TaintEngineHooks.v:327-341`
- [C10] The stage does not compute dependencies from C expressions: `deps` (fields `deps_data`,
  `deps_indirect`) stands for the result of `PreciseDepsOf.deps_of_exp`, and `lval_info` (`lv_data`,
  `lv_indirect`, `lv_is_singleton`) for the triple returned by upstream `lval_deps`; both are arguments.
  `taint-verified/rocq/TaintDomain.v:23-30` `taint-verified/rocq/TaintDomain.v:210-215`
  `upstream:plugins/eva/src/domains/taint_domain.ml:373-386` `upstream:plugins/eva/src/domains/taint_domain.ml:424`
- [C11] Post-dominance is an argument `postdom : stmt_id -> stmt_id -> bool` standing for
  `Dominators.postdominates`; no property of it is assumed or proved.
  `taint-verified/rocq/TaintDomain.v:100-111` `upstream:plugins/eva/src/domains/taint_domain.ml:358-364`
- [C12] The stage adds a bit-granular taint map `taint_lmb` over `LmapBitwise` with operations `tlmb_*`,
  and a projection `ts_to_lmb` from a single state into it.
  `taint-verified/rocq/TaintTypes.v:122-159` `taint-verified/rocq/TaintTypes.v:707-710`
- [C13] Every `_hc` operation takes a record `taint_hc_hooks` of eight callbacks (intern, fast equality and
  value equality for zones; intern and fast equality for statement sets; intern, fast equality and value
  equality for maps and states). The pure operations are the `_hc` ones applied to the identity and to
  always-false equalities, for example `tz_join`.
  `taint-verified/rocq/TaintTypes.v:568-579` `taint-verified/rocq/TaintZone.v:498-499`
- [C14] Upstream functions with no counterpart named in the Rocq sources I read: the queries
  `extract_expr` / `extract_lval` (both return top), `show_expr`, the secure-flow warnings, the singleton
  filter `dont_taint_singleton`, the function-name dispatch of `-eva-taint-auto`, and
  `interpret_taint_extension`. For the secure-flow warnings the stage has flag computations
  `mt_assign_interference_hc` / `mt_assume_interference_hc`, and for auto-taint caller-chosen targets.
  `upstream:plugins/eva/src/domains/taint_domain.ml:673-676` `upstream:plugins/eva/src/domains/taint_domain.ml:591-594`
  `upstream:plugins/eva/src/domains/taint_domain.ml:439-440` `upstream:plugins/eva/src/domains/taint_domain.ml:392-402`
  `upstream:plugins/eva/src/domains/taint_domain.ml:552-589` `upstream:plugins/eva/src/domains/taint_domain.ml:1098-1123`
  `taint-verified/rocq/TaintCexp.v:786-808` `taint-verified/rocq/TaintCexp.v:909-927`

## 2. Concretisation

- [C15] `gamma_tzone`: `TZTop bs _` holds of a bit `(b, p)` when `bs_mem b bs`, for every offset `p`;
  `TZMap m` holds when `pt_find b m` gives intervals that contain `p`, and is false for an unbound base.
  A `TZTop` zone therefore covers every offset of its bases, in range or not.
  `taint-verified/rocq/TaintZone.v:138-146`
- [C16] Zone bottom and top: `tz_bottom = TZMap pt_empty` holds of no bit (`tz_bottom_empty`);
  `tz_top = TZTop BSTop 0` holds of every bit of every base `b >= 0` (`tz_top_full`).
  `taint-verified/rocq/TaintZone.v:425-426` `taint-verified/rocq/TaintZone.v:640` `taint-verified/rocq/TaintZone.v:643`
- [C17] `gamma_single_rel env st m1 m2 ctrl_diff` relates two memories (functions from a base and a bit
  offset to a value of any type `Val`) and a flag. It holds when (1) every bit with `0 <= b` and
  `in_range env b p` that lies in neither `ts_data st` nor `ts_control st` has `m1 b p = m2 b p`, and
  (2) `ctrl_diff = true` implies `ts_is_in_tainted_scope st = true`.
  `taint-verified/rocq/TaintTypes.v:604-610`
- [C18] `gamma_single_rel` treats the two zones alike: a bit in either may differ. Only `gamma_single_prov`
  separates them, through a provenance function `prov`: Untainted bits agree (`prov_consistent`), Direct
  bits lie in `ts_data`, Indirect bits lie in `ts_data` or `ts_control`; `gamma_single_prov_implies_rel`
  is proved.
  `taint-verified/rocq/TaintTypes.v:606-609` `taint-verified/rocq/TaintTypes.v:612-624`
  `taint-verified/rocq/TaintTypes.v:626-628`
- [C19] Bits with `b < 0` or outside `in_range env b p` are unconstrained by both relations.
  `taint-verified/rocq/TaintTypes.v:606` `taint-verified/rocq/TaintTypes.v:614` `taint-verified/rocq/TaintTypes.v:621`
- [C20] Control divergence is represented only by the flag `ctrl_diff`, tied to
  `ts_is_in_tainted_scope st = ts_tainted_call st || negb (ss_is_empty (ts_assumes st))`; nothing in the
  relation links a particular assume statement to the branch the two executions took.
  `taint-verified/rocq/TaintTypes.v:530-531` `taint-verified/rocq/TaintTypes.v:610`
- [C21] Bottom of the single state: `ts_empty = (tz_bottom, tz_bottom, ss_empty, false)`. Its listed
  relational statement `ts_empty_sound` relates a memory with itself with `ctrl_diff = false`. By the
  definition it relates exactly the pairs that agree on every in-range bit of a base `b >= 0`, with
  `ctrl_diff = false`: it is the identity relation on those bits, not an empty relation.
  `taint-verified/rocq/TaintTypes.v:670-671` `taint-verified/rocq/TaintState.v:324-325`
- [C22] Top of the single state: `ts_top = (tz_top, tz_top, ss_empty, true)`. `ts_top_sound` holds for every
  pair of memories and every flag, and `ts_top_prov_sound` for every consistent `prov`; the field
  `ts_tainted_call = true` is what discharges the flag clause.
  `taint-verified/rocq/TaintState.v:28-29` `taint-verified/rocq/TaintState.v:330-331` `taint-verified/rocq/TaintState.v:338-340`
- [C23] `gamma_multi_rel env ns st` is `True` for `MTTop` and `gamma_single_rel` of `mt_find_or_empty ns m`
  for `MTMap m`, an unbound namespace reading as `ts_empty`. It is indexed by one namespace: a statement
  for `ns` says nothing about another namespace. `gamma_multi_prov` has the same shape. With
  `mt_empty = MTMap pt_empty` every namespace reads as `ts_empty`; `mt_top = MTTop`.
  `taint-verified/rocq/TaintTypes.v:674-694` `taint-verified/rocq/TaintState.v:988-989`
- [C24] `ts_bit_taint` classifies a bit Direct if in `ts_data`, else Indirect if in `ts_control`, else
  Untainted. `gamma_single_rel_untainted_agree`: an Untainted in-range bit agrees in the two memories;
  `gamma_single_prov_taint_le`: `taint_le (prov b p) (ts_bit_taint st b p)`.
  `taint-verified/rocq/TaintTypes.v:535-538` `taint-verified/rocq/TaintTypes.v:639-643`
  `taint-verified/rocq/TaintTypes.v:653-656`
- [C25] `gamma_taint_lmb env m f` concretises a `taint_lmb` into functions `f : base_id -> Z -> taint_kind`
  through `gamma_lmb` with the order `taint_le`; `tlmb_find` reads `Untainted` when the lookup gives
  `None`.
  `taint-verified/rocq/TaintTypes.v:127-129` `taint-verified/rocq/TaintTypes.v:135-139`
- [C26] The Clight bridge instantiates `gamma_single_rel` with `mem_byte_view`, which reads byte `p / 8` of
  block `Z.to_pos b` for `b > 0` and `Undef` otherwise, and adds that Untainted temporaries agree and that
  the two memories have the same permissions (`mem_same_perm`).
  `taint-verified/rocq/TaintCompCertBridge.v:51-53` `taint-verified/rocq/TaintCompCertBridge.v:61-62`
  `taint-verified/rocq/TaintCompCertBridge.v:266-271`

## 3. Well-formedness

- [C27] `wf_tzone`: for `TZTop bs`, `wf_bs bs`; for `TZMap m`, `wf_ptree m` and every binding has a key
  `>= 0`, well-formed intervals, and intervals different from `IItvBot`.
  `taint-verified/rocq/TaintZone.v:130-136`
- [C28] `wf_single` is the well-formedness of the two zones and `wf_stmt_set` of the assume set; it puts
  no condition on `ts_tainted_call` nor between the two zones. `wf_multi` is trivial for `MTTop`; for
  `MTMap m` it asks `wf_ptree m`, keys `>= 0` and every value `wf_single`.
  `taint-verified/rocq/TaintTypes.v:525-528` `taint-verified/rocq/TaintTypes.v:548-554`
- [C29] `wf_taint_hc_hooks` asks that the three intern callbacks be the identity, that each of the three
  fast equalities answering true imply equal `pt_find` at every key, and that the two value equalities
  answering true imply equality. `taint_hc_default` satisfies it by a Lemma that is not in the
  `Print Assumptions` list.
  `taint-verified/rocq/TaintTypes.v:581-589` `taint-verified/rocq/TaintTypes.v:591-598`
- [C30] `wf_deps` and `wf_lval_info` ask only that their two zones be well formed; `lv_is_singleton` is
  unconstrained.
  `taint-verified/rocq/TaintDomain.v:32-33` `taint-verified/rocq/TaintDomain.v:217-218`
- [C31] Zone operations with a listed `wf_tzone` preservation statement: `tz_bottom`, `tz_top`, `tz_inject`
  and `tz_add` (both with premises `0 <= b` and `wf_itvs s`), `tz_join`, `tz_narrow`, `tz_diff`,
  `tz_filter_base`, `tz_of_bases`, `zone_to_tzone`, and `tz_find` (a well-formed interval result).
  `taint-verified/rocq/Extract.v:15-18` `taint-verified/rocq/Extract.v:23` `taint-verified/rocq/Extract.v:26`
  `taint-verified/rocq/Extract.v:28` `taint-verified/rocq/Extract.v:31` `taint-verified/rocq/Extract.v:34`
  `taint-verified/rocq/Extract.v:37` `taint-verified/rocq/Extract.v:46` `taint-verified/rocq/Extract.v:51`
  `taint-verified/rocq/TaintZone.v:662` `taint-verified/rocq/TaintZone.v:702-703`
- [C32] Single-state operations with a listed `wf_single` preservation statement: `ts_empty`, `ts_top`,
  `ts_join`, `ts_widen`, `ts_narrow`, `ts_write`, `ts_remove_bases`, `ts_filter_memexec`,
  `ts_reuse_memexec`, `ts_filter_assumes`, `ts_assume`, `ts_assign_aux`, `ts_assign`, `ts_assign_loc`,
  `ts_start_call`, `ts_finalize_call`, `ts_rename_bases`, `ts_start_recursive_call`,
  `ts_finalize_recursive_call`, `ts_auto_taint_buf`, `ts_acsl_taint`, `ts_acsl_untaint`,
  `ts_logic_assign` and `ts_merge_partitions`.
  `taint-verified/rocq/Extract.v:90-94` `taint-verified/rocq/Extract.v:113` `taint-verified/rocq/Extract.v:120-123`
  `taint-verified/rocq/Extract.v:149-155` `taint-verified/rocq/Extract.v:158-166`
  `taint-verified/rocq/Extract.v:175-182` `taint-verified/rocq/Extract.v:197`
- [C33] Multi-state operations with a listed `wf_multi` statement: `mt_empty`, `mt_top`, `mt_join`,
  `mt_widen`, `mt_narrow`, `mt_filter`, `mt_reuse`, `mt_start_recursive_call`,
  `mt_finalize_recursive_call`, `mt_leave_scope`, `mt_auto_taint_buf`, and in the hash-consed layer
  `mt_logic_assign_deps_hc`, `api_mt_logic_assign_deps_hc_opt`, `mt_apply_auto_taint_hc` and
  `reduce_taint_pred_hc`.
  `taint-verified/rocq/Extract.v:126-127` `taint-verified/rocq/Extract.v:130-132` `taint-verified/rocq/Extract.v:140`
  `taint-verified/rocq/Extract.v:142` `taint-verified/rocq/Extract.v:168-169` `taint-verified/rocq/Extract.v:172`
  `taint-verified/rocq/Extract.v:178` `taint-verified/rocq/Extract.v:229` `taint-verified/rocq/Extract.v:231`
  `taint-verified/rocq/Extract.v:233` `taint-verified/rocq/Extract.v:267` `taint-verified/rocq/TaintApi.v:819-832`
- [C34] No statement listed in `Extract.v` concludes `wf_multi` for `mt_assign`, `mt_assume`,
  `mt_start_call`, `mt_finalize_call`, `mt_enter_scope`, `api_mt_assign_hc_opt` or `api_mt_assume_hc_opt`.
  The first four have only `hc_eq` equations, whose premises ask `wf_multi` of the input; the two `*_hc_opt`
  wrappers have only `none`/`some`/`eq` equations with the same `wf_multi` premise; `mt_enter_scope` has
  none.
  `taint-verified/rocq/Extract.v:217-220` `taint-verified/rocq/Extract.v:259-264`
  `taint-verified/rocq/TaintCexp.v:558-560` `taint-verified/rocq/TaintCexp.v:602-604`
  `taint-verified/rocq/TaintDomain.v:1362-1375` `taint-verified/rocq/TaintApi.v:756-806`
- [C35] `mt_remove_bases` has no `wf` statement of its own; `mt_leave_scope_wf` covers it, since
  `mt_leave_scope false vars st` is `mt_remove_bases vars st`.
  `taint-verified/rocq/TaintDomain.v:1377-1382`
- [C36] `ts_finalize_call_sound` and `mt_leave_scope_recursive_sound` carry no well-formedness premise.
  `taint-verified/rocq/TaintDomain.v:446-449` `taint-verified/rocq/TaintDomain.v:1393-1396`

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C37] Extraction is split across two files under identical directives: `Extract.v` extracts the 42 roots
  that Frama-C names (`IntIntervals.insert_itv` from OffsetmapVerified and 41 `TaintApi` `api_*`
  operations, routing `assign`, `assume` and `logic_assign` through `api_mt_assign_hc_opt`,
  `api_mt_assume_hc_opt` and `api_mt_logic_assign_deps_hc_opt`) to `taint_core_rocq.ml`
  (`taint-verified/rocq/Extract.v:430-472`), while `ExtractDiff.v` extracts all 145 roots
  (`IntIntervals.insert_itv`, 143 `TaintApi` `api_*` operations and the constant `api_exported_ops = 143`,
  which has no statement) to `taint_diff_rocq.ml` (`taint-verified/rocq/ExtractDiff.v:120-265`,
  `taint-verified/rocq/TaintApi.v:436-439`). "Listed" below means named by a `Print Assumptions` line of
  `Extract.v` (`taint-verified/rocq/Extract.v:12-315`; `ExtractDiff.v` audits no assumptions,
  `taint-verified/rocq/ExtractDiff.v:6-7`).
- [C38] `api_taint_leb`, `api_taint_eqb`, `api_taint_join`, `api_taint_meet`, `api_taint_lat_ops`: shape exact
  equation, statements on `taint_kind` (`taint_leb_spec`, `taint_leb_refl`, `taint_eqb_spec`, join commutative,
  associative and idempotent, meet commutative, a lower bound and the greatest lower bound,
  `taint_lat_laws`); no premise, no statement on memories.
  `taint-verified/rocq/TaintTypes.v:69-111` `taint-verified/rocq/Extract.v:55-65`
- [C39] `api_tlmb_empty`, `api_tlmb_top`: well-formedness only. `api_tlmb_bottom`, `api_tlmb_remove_base`,
  `api_tlmb_filter_base`: no listed statement mentions them. `api_tlmb_join`: well-formedness and
  over-approximation of either argument. `api_tlmb_is_included`: over-approximation, true implies
  inclusion of concretisations; reflexive.
  `taint-verified/rocq/TaintTypes.v:131-133` `taint-verified/rocq/TaintTypes.v:155-159`
  `taint-verified/rocq/TaintTypes.v:161-191` `taint-verified/rocq/Extract.v:66-72`
- [C40] `api_tlmb_find`: over-approximation, `taint_le (f b p) (tlmb_find env m z)` for a bit of `z` with
  `0 <= b` and in range, given `gamma_taint_lmb env m f`. `api_tlmb_add_binding`,
  `api_tlmb_add_binding_loc`: well-formedness, and weak and exact over-approximation statements whose premise bounds the new
  function `f'` pointwise by `f` outside the written zone and by `f` or `t` (weak) or `t` (exact) inside.
  `taint-verified/rocq/TaintTypes.v:196-200` `taint-verified/rocq/TaintTypes.v:208-267`
  `taint-verified/rocq/Extract.v:73-79`
- [C41] `api_ts_to_lmb`: well-formedness, and `gamma_single_prov env st m1 m2 prov cd` implies
  `gamma_taint_lmb env (ts_to_lmb env st) prov` (over-approximation of the provenance).
  `taint-verified/rocq/TaintTypes.v:712-723` `taint-verified/rocq/Extract.v:84-85`
- [C42] `api_z_bottom`, `api_z_top`: well-formedness, and the exact facts that bottom holds of no bit and
  top of every bit of a base `b >= 0` (C16). `api_z_inject`: exact
  equation, `gamma (tz_inject b s) b' p` iff `b' = b` and `gamma_itvs s p`, with no premise.
  `taint-verified/rocq/TaintZone.v:634-643` `taint-verified/rocq/TaintZone.v:673-674`
  `taint-verified/rocq/Extract.v:17-24`
- [C43] `api_z_add`: exact equation only for a `TZMap` input (`tz_add_map_iff`); no listed statement
  describes `tz_add` on a `TZTop` zone, where the definition adds or removes the base in a `BSFin` list and
  leaves `BSTop` unchanged.
  `taint-verified/rocq/TaintZone.v:725-728` `taint-verified/rocq/TaintZone.v:442-455` `taint-verified/rocq/Extract.v:25-27`
- [C44] `api_z_join`: over-approximation of the union only (a bit of `z1` or `z2` is in the join); no
  listed statement bounds the join from above. A join of a `TZTop` with a `TZMap` is a `TZTop` over the
  union of bases, which covers whole bases.
  `taint-verified/rocq/TaintZone.v:816-819` `taint-verified/rocq/TaintZone.v:487-496` `taint-verified/rocq/Extract.v:30-32`
- [C45] `api_z_diff`: over-approximation, a bit of `z1` not in `z2` is in the difference (`tz_diff_sound`) and the difference is
  included in `z1` (`tz_diff_map`); no listed statement says that a bit of `z2` is removed. The definition
  returns `z1` unchanged when `z1` is a `TZTop`.
  `taint-verified/rocq/TaintZone.v:1067-1070` `taint-verified/rocq/TaintZone.v:1098-1100`
  `taint-verified/rocq/TaintZone.v:520-525` `taint-verified/rocq/Extract.v:36-39`
- [C46] `api_z_narrow`: over-approximation, the intersection is included in the narrow (`tz_narrow_sound`); nothing bounds it
  from above. `TZTop BSTop` narrowed with `TZMap m` gives `TZMap m`.
  `taint-verified/rocq/TaintZone.v:933-936` `taint-verified/rocq/TaintZone.v:501-512` `taint-verified/rocq/Extract.v:33-35`
- [C47] `api_z_is_included`: over-approximation, true implies inclusion of concretisations, and reflexivity; false carries no
  statement. `api_z_intersects`: over-approximation, a common bit implies true; no listed statement says that true implies a
  common bit.
  `taint-verified/rocq/TaintZone.v:1139-1153` `taint-verified/rocq/TaintZone.v:1241-1244` `taint-verified/rocq/Extract.v:40-44`
- [C48] `api_z_of_bases`: exact equation, a bit is in `tz_of_bases env bases` iff `In b bases`, `0 <= b`
  and `bit_in_base env b p`; plus a covering statement for bases of known size and well-formedness.
  `taint-verified/rocq/TaintZone.v:1384-1402` `taint-verified/rocq/Extract.v:50-53`
- [C49] `api_zone_memb` (`tzone_memb`): shape none, no listed statement has it as subject. The Lemma
  `tzone_memb_spec` (memb true iff `gamma_tzone`) is not in the list; `tzone_memb` appears inside premises
  of the strong-update statements.
  `taint-verified/rocq/TaintZone.v:164-176` `taint-verified/rocq/TaintState.v:686-694`
- [C50] `api_ss_empty`, `api_ss_add`, `api_ss_union`, `api_ss_inter`, `api_ss_included`, `api_ss_mem`: shape
  none, no listed statement has them as subject; the Lemmas `ss_add_in`, `ss_union_in`, `ss_inter_in` and
  `ss_included_spec` describe them but are not in the list.
  `taint-verified/rocq/TaintTypes.v:353` `taint-verified/rocq/TaintTypes.v:404` `taint-verified/rocq/TaintTypes.v:437`
  `taint-verified/rocq/TaintTypes.v:478` `taint-verified/rocq/Extract.v:436` `taint-verified/rocq/ExtractDiff.v:149-154`
- [C51] `api_ts_empty`: well-formedness and over-approximation `ts_empty_sound` (same memory, flag false; C21). `api_ts_top`:
  well-formedness and over-approximation, `ts_top_sound`, `ts_top_prov_sound`, and `ts_is_included t ts_top = true` for a
  well-formed `t`; every pair is related.
  `taint-verified/rocq/TaintState.v:294-297` `taint-verified/rocq/TaintState.v:324-340`
  `taint-verified/rocq/TaintState.v:561-562` `taint-verified/rocq/Extract.v:90-91` `taint-verified/rocq/Extract.v:95-97`
- [C52] `api_ts_join`, `api_ts_widen`: well-formedness and over-approximation, the relation (and, for join,
  the provenance relation) of either argument implies that of the result, with both arguments well
  formed; `ts_widen` is `ts_join` and no statement speaks of stabilisation. Re-exported as
  `api_ts_join_sound`.
  `taint-verified/rocq/TaintState.v:300-309` `taint-verified/rocq/TaintState.v:380-449`
  `taint-verified/rocq/TaintState.v:52-53` `taint-verified/rocq/TaintApi.v:445-448`
  `taint-verified/rocq/Extract.v:92-93` `taint-verified/rocq/Extract.v:98-103`
- [C53] `api_ts_narrow`: over-approximation under extra premises; `ts_narrow_sound` concludes `gamma_single_prov` of the narrow from: `prov`
  consistent; every Direct bit in both data zones; every Indirect bit in both control zones; and
  `cd = true` implies both `tainted_call` or a common assume. The Indirect premise (both control zones) is
  stronger than what `gamma_single_prov` of each argument gives (data or control).
  `taint-verified/rocq/TaintState.v:452-461` `taint-verified/rocq/TaintTypes.v:623` `taint-verified/rocq/Extract.v:104`
- [C54] `api_ts_is_included`: over-approximation, true implies inclusion of the relation and of the provenance relation;
  reflexive. `api_ts_intersects`: over-approximation, a bit of `ts_data` or `ts_control` that lies in `z` makes it true.
  `taint-verified/rocq/TaintState.v:498-541` `taint-verified/rocq/TaintState.v:570-574`
  `taint-verified/rocq/TaintApi.v:451-455` `taint-verified/rocq/Extract.v:105-110`
- [C55] `api_ts_bit_taint` (over-approximation) is the subject of `gamma_single_rel_untainted_agree` and
  `gamma_single_prov_taint_le` (C24). `api_ts_is_in_tainted_scope` (shape none) appears only inside other statements,
  for example `ts_filter_assumes_active`.
  `taint-verified/rocq/Extract.v:81-82` `taint-verified/rocq/TaintDomain.v:124-128`
- [C56] `api_ts_write`: well-formedness and over-approximation; a weak write never removes a bit (`ts_write_weak_never_untaints`),
  and weak, strong and provenance soundness. Premise beyond well-formedness: a pointwise description of the
  new memories, bits outside `lv_zone` unchanged (strong: outside `tzone_memb lv_zone`), bits inside
  unchanged (weak only) or equal when `dt = false` and `ct = false`.
  `taint-verified/rocq/TaintState.v:635-733` `taint-verified/rocq/Extract.v:113-117`
- [C57] `api_ts_remove_bases`: over-approximation, with the premise that every in-range bit of a removed base agrees in
  the two memories; well-formedness.
  `taint-verified/rocq/TaintState.v:935-939` `taint-verified/rocq/TaintState.v:895-896` `taint-verified/rocq/Extract.v:120`
  `taint-verified/rocq/Extract.v:124`
- [C58] `api_ts_filter_memexec`: well-formedness only (and `hc_eq`); no listed relational statement of its own. The
  statements that mention it speak of zone membership (`ts_filter_memexec_extended_keeps_taint`,
  `ts_filter_memexec_extended_key_agree`) or of one instance
  (`fixed_taint_memexec_acsl_taint_dropped_satisfies_spec`).
  `taint-verified/rocq/TaintState.v:884-904` `taint-verified/rocq/TaintEngineHooks.v:79-84`
  `taint-verified/rocq/TaintEngineHooks.v:135-141` `taint-verified/rocq/NegativeWitnesses.v:232-233`
- [C59] `api_ts_reuse_memexec`: over-approximation, `ts_reuse_memexec_sound`: from `cur_in` relating the input memories with
  `cd`, `prev_out` relating the output memories with flag `false`, and outputs equal to inputs outside
  `bases`, the result relates the outputs with `cd`. The premise on `prev_out` is an assumption about the
  cached call that the stage does not establish.
  `taint-verified/rocq/TaintState.v:953-960` `taint-verified/rocq/Extract.v:125`
- [C60] `api_mt_empty`, `api_mt_top`, `api_mt_widen`, `api_mt_narrow`: well-formedness only (and `hc_eq` for
  narrow); no listed statement on `gamma_multi_rel` for widen or narrow. `api_mt_join`: well-formedness and
  over-approximation of either argument, per namespace. `api_mt_is_included`: over-approximation, true implies inclusion per
  namespace; reflexive.
  `taint-verified/rocq/TaintState.v:1290-1293` `taint-verified/rocq/TaintState.v:1362-1383`
  `taint-verified/rocq/TaintState.v:1405-1425` `taint-verified/rocq/TaintState.v:1490-1514`
  `taint-verified/rocq/Extract.v:126-137`
- [C61] `api_mt_is_tainted`: if the result is Untainted, for `names = []` or `ns` in `names`, every
  in-range bit of `z` with `b >= 0` agrees (over-approximation for the Untainted answer); no listed
  statement checks the Direct / Indirect answer against `gamma_multi_prov`.
  `taint-verified/rocq/TaintState.v:1741-1748` `taint-verified/rocq/TaintApi.v:458-465` `taint-verified/rocq/Extract.v:144`
- [C62] `api_mt_taint_names_by_kind`: over-approximation of the provenance; when the result is `OTValue res` and `gamma_multi_prov` holds, a Direct
  bit of `z` puts `ns` in the direct names, an Indirect bit in the direct or indirect names. `MTTop`
  gives `OTTop`, about which nothing is stated.
  `taint-verified/rocq/TaintState.v:1822-1829` `taint-verified/rocq/TaintState.v:1129-1136` `taint-verified/rocq/Extract.v:145`
- [C63] `api_mt_remove_bases`: exact equation with the pure form (`hc_eq`) only; relational content through `mt_leave_scope_nonrec_sound`.
  `api_mt_relate`: shape none; the constant `BSFin []`. `api_mt_filter`: well-formedness only (and `hc_eq`); it
  appears in a premise of `mt_reuse_extended_key_sound`.
  `taint-verified/rocq/TaintState.v:1522-1551` `taint-verified/rocq/TaintState.v:1138-1139`
  `taint-verified/rocq/TaintEngineHooks.v:213-227` `taint-verified/rocq/Extract.v:138-140`
- [C64] `api_mt_reuse`: over-approximation, `mt_reuse_sound` with the premises of C59 per namespace; `mt_reuse_extended_sound`
  for the base list `memexec_extend_bases c_out logic_written` with a frame outside both lists; and
  `mt_reuse_extended_key_sound`, which adds the premise that `mt_filter` over the extended key bases gives
  the same state for `cur_in` and `prev_in`, and makes the `prev_out` premise conditional on
  `gamma_multi_rel_on` of `prev_in` over those bases.
  `taint-verified/rocq/TaintState.v:1646-1653` `taint-verified/rocq/TaintEngineHooks.v:97-107`
  `taint-verified/rocq/TaintEngineHooks.v:193-227` `taint-verified/rocq/Extract.v:143` `taint-verified/rocq/Extract.v:189-192`
- [C65] `api_ts_eval_deps`: over-approximation, if both flags are false and `gamma_single_rel` holds (any flag), every in-range
  bit of `deps_data` or `deps_indirect` agrees; and a tainted bit of `deps_indirect` sets `et_ctrl`.
  `api_et_kind`: shape none, no listed statement mentions it.
  `taint-verified/rocq/TaintDomain.v:59-66` `taint-verified/rocq/TaintDomain.v:86-90`
  `taint-verified/rocq/TaintDomain.v:54-57` `taint-verified/rocq/Extract.v:147-148`
- [C66] `api_ts_filter_assumes`: well-formedness and a statement that the scope is kept; `ts_filter_assumes_active` (tainted call, or an assume not
  post-dominated by `cur_stmt`, keeps the scope); `ts_scope_kept_if_not_closing`.
  `taint-verified/rocq/TaintDomain.v:113-128` `taint-verified/rocq/TaintEngineHooks.v:358-362`
  `taint-verified/rocq/Extract.v:149-150` `taint-verified/rocq/Extract.v:195`
- [C67] `api_ts_assume`: well-formedness and over-approximation, `ts_assume_sound`: from the relation with `cd` on unchanged
  memories to the relation with `cd'`, under the premise that `cd' = true` implies a differing in-range bit
  of `exp_zone`, a tainted call, or an assume not post-dominated by `cur_stmt`. That premise is where the
  caller ties branch divergence to the condition.
  `taint-verified/rocq/TaintDomain.v:154-155` `taint-verified/rocq/TaintDomain.v:172-180`
  `taint-verified/rocq/TaintApi.v:468-476` `taint-verified/rocq/Extract.v:151-152`
- [C68] `api_ts_assign_aux`: over-approximation, strong (`lv_is_singleton = true`) and weak (`false`) soundness. Premises
  describe the new memories: bits outside `lv_data` unchanged, and bits of `lv_data` equal whenever
  `cd = false` and every bit of `lv_indirect`, `deps_data` and `deps_indirect` agrees before the write.
  `bridge_ni_sassign_strong` / `_weak` instantiate them for CompCert `Sassign`.
  `taint-verified/rocq/TaintDomain.v:304-348` `taint-verified/rocq/TaintCompCertBridge.v:867-905`
  `taint-verified/rocq/Extract.v:153` `taint-verified/rocq/Extract.v:156-157`
- [C69] `api_ts_assign`, `api_ts_assign_loc`: well-formedness only (and `hc_eq` for `ts_assign`); no listed
  statement concludes a relation for either. `ts_assign` is `ts_assign_aux` after `ts_filter_assumes`, and
  `ts_partition_merge_assign_sound` covers it only on `ts_merge_partitions` of a list.
  `taint-verified/rocq/TaintDomain.v:230-262` `taint-verified/rocq/TaintEngineHooks.v:335-341`
  `taint-verified/rocq/Extract.v:154-155` `taint-verified/rocq/Extract.v:208`
- [C70] `api_ts_start_call`: well-formedness and a statement on the flag only, `ts_start_call_callee_taint_sound`: a differing in-range
  bit of `callee_zone` sets `ts_tainted_call` of the result. No listed statement concludes a relation for
  its result; `bridge_ni_scall_tainted_callee` uses it only in a premise (the callee summary `post_call`
  must include it), and `refute_buggy_taint_recursive_args_swap_clobbers` proves that the result fails
  `gamma_single_rel` on one swapped-argument instance.
  `taint-verified/rocq/TaintDomain.v:391-419` `taint-verified/rocq/TaintCompCertBridge.v:1452-1472`
  `taint-verified/rocq/NegativeWitnesses.v:146-149`
  `taint-verified/rocq/Extract.v:158-159` `taint-verified/rocq/Extract.v:297`
- [C71] `api_ts_finalize_call`: well-formedness and over-approximation, `ts_finalize_call_sound`: if `post` relates the memories
  with flag `false`, and `cd = true` implies `pre` in a tainted scope, the result relates them with `cd`.
  `refute_buggy_taint_recursive_addr_taken_drops_copy` proves a failure on one recursive instance.
  `taint-verified/rocq/TaintDomain.v:439-449` `taint-verified/rocq/NegativeWitnesses.v:174-177`
  `taint-verified/rocq/Extract.v:160-161` `taint-verified/rocq/Extract.v:299`
- [C72] `api_ts_rename_bases`: well-formedness and over-approximation, with premises: non-negative substitution
  pairs; the renamed memories copy each source into its destination; sources that are not destinations
  agree; other bases unchanged.
  `taint-verified/rocq/TaintDomain.v:576-596` `taint-verified/rocq/Extract.v:162-163`
- [C73] `api_ts_start_recursive_call`: well-formedness and over-approximation with the renaming premises of C72;
  `cd' = true` implies a tainted call, an assume not post-dominated by `call_stmt`, or a differing bit of
  `callee_zone`; and every in-range bit is either in no formal zone (equal to the renamed memory) or in
  formal zones that all carry the same `deps d`, equal when `cd' = false` and the bits of `d` agree.
  `taint-verified/rocq/TaintDomain.v:791-794` `taint-verified/rocq/TaintDomain.v:806-838` `taint-verified/rocq/Extract.v:164-165`
- [C74] `api_ts_finalize_recursive_call`: well-formedness and over-approximation with premises: `pre` relates the
  pre-call memories, `post` relates the post-call memories with flag `false`, `cd_final` implies `pre` in
  scope, withdrawn bases come back from the pre-call memories, renamed copies from the post-call memories,
  renaming sources that are neither destinations nor withdrawn agree in the two final memories, and other
  bases equal the post-call memories.
  `taint-verified/rocq/TaintDomain.v:923-925` `taint-verified/rocq/TaintDomain.v:935-954` `taint-verified/rocq/Extract.v:166-167`
- [C75] `api_mt_assign`, `api_mt_assume`, `api_mt_start_call`, `api_mt_finalize_call`: exact equation with
  the pure form (`hc_eq`) only; no well-formedness and no relational statement. The Frama-C-facing wrappers
  `api_mt_assign_hc_opt` and `api_mt_assume_hc_opt` (`taint-verified/rocq/TaintApi.v:732-745`, extracted in
  `taint-verified/rocq/Extract.v:470-471` in place of `api_mt_assign_hc` and `api_mt_assume_hc`) return `st`
  on `None` and call `TaintCexp.mt_assign_hc`/`mt_assume_hc` on `Some`; their listed statements are exact
  equations only (`*_none`, `*_some` and `*_eq`, equating them with `api_mt_assign`/`api_mt_assume` on `Some`
  under `wf_taint_hc_hooks` and well-formed inputs), with no well-formedness conclusion and no relational
  statement.
  `taint-verified/rocq/TaintCexp.v:558-604` `taint-verified/rocq/Extract.v:217-220`
  `taint-verified/rocq/TaintApi.v:756-806` `taint-verified/rocq/Extract.v:259-264`
- [C76] `api_mt_start_recursive_call`, `api_mt_finalize_recursive_call`: well-formedness and per-namespace
  over-approximation lifting C73 and C74; for an `MTTop` input the scope premise is `True`.
  `taint-verified/rocq/TaintDomain.v:1078-1094` `taint-verified/rocq/TaintDomain.v:1191-1266`
  `taint-verified/rocq/TaintApi.v:520-582` `taint-verified/rocq/Extract.v:168-171`
- [C77] `api_mt_enter_scope` and `api_mt_enter_scope_hc`: shape none, no listed statement mentions `mt_enter_scope` or
  `mt_enter_scope_hc`; there is no `hc_eq` equation between them.
  `taint-verified/rocq/TaintDomain.v:1362-1375` `taint-verified/rocq/TaintCexp.v:273-290`
  `taint-verified/rocq/ExtractDiff.v:198` `taint-verified/rocq/Extract.v:461` `taint-verified/rocq/ExtractDiff.v:249`
- [C78] `api_mt_leave_scope`: well-formedness and over-approximation; with `is_recursive = true` the identity, sound with no
  premise; with `false`, sound when every in-range bit of the removed variables agrees.
  `taint-verified/rocq/TaintDomain.v:1381-1404` `taint-verified/rocq/TaintApi.v:507-510` `taint-verified/rocq/Extract.v:172-174`
- [C79] `api_ts_acsl_taint`: well-formedness and over-approximation, if the new memories equal the old ones outside
  `over_z` the result relates them (over-approximation; bits of `over_z` may change freely).
  `api_ts_acsl_untaint`: well-formedness only; no listed relational statement.
  `taint-verified/rocq/TaintDomain.v:1551-1552` `taint-verified/rocq/TaintDomain.v:1614-1627`
  `taint-verified/rocq/Extract.v:177` `taint-verified/rocq/Extract.v:180-181`
- [C80] `api_mt_acsl_taint`, `api_mt_acsl_untaint`: exact equation with the pure form (`hc_eq`) only. Well-formedness of their `_hc` forms
  follows from `reduce_taint_pred_hc_wf` on a `TPLeaf`, whose reduction is `mt_acsl_taint_hc` or
  `mt_acsl_untaint_hc`.
  `taint-verified/rocq/TaintCexp.v:667-697` `taint-verified/rocq/TaintCexp.v:1035-1038`
  `taint-verified/rocq/TaintCexp.v:1114-1116` `taint-verified/rocq/Extract.v:223-224`
- [C81] `api_ts_logic_assign`: well-formedness and over-approximation, with premises: `pre_st` relates the pre-state
  memories, `cur_st` relates the current memories with `cd`, and each bit is unchanged or in `dst_zone`
  and equal when `cd = false`, the bits of `lhs_indirect` agree in the pre-state memories, and the bits of
  every `from_zones` element agree there. `api_mt_logic_assign`: exact equation with the pure form (`hc_eq`) only.
  `taint-verified/rocq/TaintDomain.v:1648-1673` `taint-verified/rocq/TaintApi.v:489-504`
  `taint-verified/rocq/TaintCexp.v:710-714` `taint-verified/rocq/Extract.v:182-183` `taint-verified/rocq/Extract.v:225`
- [C82] `api_ts_auto_taint_buf`, `api_mt_auto_taint_buf`: well-formedness and a covering statement, for a
  base `b >= 0` of known size `sz` every bit `0 <= p < sz` is in `ts_data` of the result (for the multi
  form: input `MTMap`, `0 <= ns`). Shape: well-formedness and a statement on the abstract zone; the only
  relational statement on `ts_auto_taint_buf` is one instance,
  `fixed_taint_auto_taint_arg_only_first_byte_satisfies_spec`.
  `taint-verified/rocq/TaintDomain.v:1533-1544` `taint-verified/rocq/TaintDomain.v:1569-1597`
  `taint-verified/rocq/NegativeWitnesses.v:368-370` `taint-verified/rocq/Extract.v:175-176`
  `taint-verified/rocq/Extract.v:178-179`
- [C83] The six upstream models `api_mt_leave_scope_upstream`, `api_ts_filter_upstream`,
  `api_ts_is_included_upstream`, `api_ts_start_call_upstream`, `api_ts_logic_assign_upstream`,
  `api_ts_auto_taint_buf_upstream`: shape none; their only listed statements are `refute_buggy_*`
  theorems, each on one concrete instance.
  `taint-verified/rocq/ExtractDiff.v:208-213` `taint-verified/rocq/NegativeWitnesses.v:106-108`
  `taint-verified/rocq/NegativeWitnesses.v:226-227` `taint-verified/rocq/NegativeWitnesses.v:247-250`
  `taint-verified/rocq/NegativeWitnesses.v:277-278` `taint-verified/rocq/NegativeWitnesses.v:296-299`
  `taint-verified/rocq/NegativeWitnesses.v:336-338` `taint-verified/rocq/NegativeWitnesses.v:354-356`
- [C84] `api_memexec_extend_bases`: exact equation, `In b` of the result iff `In b c_bases` or
  `In b logic_written`. `api_ss_scope_closes_at`: exact equation, false iff no assume of the (well-formed) set is
  post-dominated by `cur`. `api_ts_scope_closes_at`: no statement of its own, used in `ts_scope_kept_if_not_closing`.
  `api_mt_scope_closes_at`: shape none, no listed statement mentions it; `MTTop` gives false.
  `taint-verified/rocq/TaintEngineHooks.v:49-51` `taint-verified/rocq/TaintEngineHooks.v:343-362`
  `taint-verified/rocq/TaintEngineHooks.v:320-325` `taint-verified/rocq/Extract.v:185` `taint-verified/rocq/Extract.v:194-195`
- [C85] `api_partitions_must_merge`: sufficient conditions for the answer true: true when a partition's state leaves a tainted scope at `cur`
  (`partitions_must_merge_if_scope_closed`) and whenever some listed assume `s` has `postdom cur s = true`
  (`partitions_must_merge_conservative_true`). `api_ts_merge_partitions`: well-formedness and over-approximation, the relation
  of any member implies that of the merge.
  `taint-verified/rocq/TaintEngineHooks.v:376-402` `taint-verified/rocq/TaintEngineHooks.v:486-488`
  `taint-verified/rocq/Extract.v:196-198` `taint-verified/rocq/Extract.v:201`
- [C86] `api_ts_partition_merge_assign`: over-approximation, weak and strong, with premises: the merged state relates
  `m1 m2 cd`; `cd = true` implies a tainted call or an assume of the merged state not post-dominated by
  `cur`; and the description of the new memories of C68.
  `taint-verified/rocq/TaintEngineHooks.v:427-475` `taint-verified/rocq/TaintApi.v:685-703`
  `taint-verified/rocq/Extract.v:199-200`
- [C87] `api_ts_slevel_postdom_fixed`: exact equation, it equals `ts_assign` on `ts_join st_f st_t` with the
  joined target zones and `lv_is_singleton = false`; plus one positive instance.
  `taint-verified/rocq/TaintEngineHooks.v:496-501` `taint-verified/rocq/NegativeWitnesses.v:411-414`
  `taint-verified/rocq/Extract.v:202` `taint-verified/rocq/Extract.v:315`
- [C88] Shape none: `api_mk_taint_hc_hooks` (record constructor), `api_tz_to_list` (`None` on `TZTop`),
  `api_ss_elements`, `api_mt_all_assumes` (`[]` on `MTTop`), `api_mt_bindings`: no listed statement has
  them as subject; `ss_elements` appears in `partitions_must_merge_if_scope_closed`.
  `api_tzone_of_map_hc`: well-formedness only, with intern the identity.
  `taint-verified/rocq/TaintApi.v:301-339` `taint-verified/rocq/TaintCexp.v:768-778`
  `taint-verified/rocq/TaintCexp.v:1172-1175` `taint-verified/rocq/Extract.v:234`
- [C89] `api_mt_find_ns`: shape none, no statement of its own (`MTTop` gives `ts_top`); it appears in
  `mt_assign_interference_sound` and `eval_taint_leaf_sound`.
  `taint-verified/rocq/TaintCexp.v:780-784` `taint-verified/rocq/Extract.v:228` `taint-verified/rocq/Extract.v:232`
- [C90] `api_tz_add_hc`, `api_tz_join_hc`, `api_tz_narrow_hc`, `api_tz_diff_hc`, `api_tz_is_included_hc`,
  `api_tz_intersects_hc`: exact equations with the pure operation, under the premises intern = identity,
  fast equality sound, value equality sound (as applicable), and well-formed inputs.
  `taint-verified/rocq/TaintZone.v:684-687` `taint-verified/rocq/TaintZone.v:766-771` `taint-verified/rocq/TaintZone.v:867-872`
  `taint-verified/rocq/TaintZone.v:1019-1024` `taint-verified/rocq/TaintZone.v:1122-1126` `taint-verified/rocq/TaintZone.v:1225-1229`
  `taint-verified/rocq/TaintApi.v:316-328`
- [C91] Exact `hc_eq` equations under `wf_taint_hc_hooks h` and well-formed inputs for `api_mt_join_hc`,
  `api_mt_narrow_hc`, `api_mt_is_included_hc`, `api_mt_remove_bases_hc`, `api_mt_filter_hc`,
  `api_mt_reuse_hc`, `api_mt_assign_hc`, `api_mt_assume_hc`, `api_mt_start_call_hc`,
  `api_mt_finalize_call_hc`, `api_mt_start_recursive_call_hc`, `api_mt_finalize_recursive_call_hc`,
  `api_mt_leave_scope_hc`, `api_mt_acsl_taint_hc`, `api_mt_acsl_untaint_hc`, `api_mt_logic_assign_hc` and
  `api_mt_auto_taint_buf_hc`.
  `taint-verified/rocq/Extract.v:128-129` `taint-verified/rocq/Extract.v:135` `taint-verified/rocq/Extract.v:138-139`
  `taint-verified/rocq/Extract.v:141` `taint-verified/rocq/Extract.v:217-227` `taint-verified/rocq/TaintApi.v:706-713`
- [C92] `api_mt_widen_hc`, `api_mt_is_tainted_hc`, `api_mt_assume_interference_hc`: shape none, no listed statement
  mentions them. `api_mt_assign_interference_hc`: exact equation with the pure flags computed on
  `ns_private` after filtering assumes, under the premise `tz_is_bottom pub_z = false`; nothing is stated
  for a bottom `pub_z` (the definition gives `(false, false)`) and no statement ties the flags to memories.
  `taint-verified/rocq/TaintApi.v:346` `taint-verified/rocq/TaintApi.v:354` `taint-verified/rocq/TaintCexp.v:789-816`
  `taint-verified/rocq/Extract.v:228`
- [C93] `api_mt_logic_assign_deps_hc`: well-formedness only (`LDAddress` items are skipped).
  `api_mt_logic_assign_deps_hc_opt` (`taint-verified/rocq/TaintApi.v:747-754`, extracted in
  `taint-verified/rocq/Extract.v:472` in place of `api_mt_logic_assign_deps_hc`) returns `st` on `None` and
  delegates to `TaintCexp.mt_logic_assign_deps_hc` on `Some`: exact equations `*_none` / `*_some` and
  `wf_multi` preservation `*_wf` only (`taint-verified/rocq/TaintApi.v:808-838`,
  `taint-verified/rocq/Extract.v:265-267`). `api_join_auto_target`: associativity only.
  `api_mt_apply_auto_taint_hc`: well-formedness only; `AutoTop` taints `tz_top` directly in the namespace.
  `taint-verified/rocq/TaintCexp.v:838-880` `taint-verified/rocq/TaintCexp.v:921-938` `taint-verified/rocq/Extract.v:229-231`
- [C94] `api_eval_taint_pred_hc`: shape none for the evaluator as a whole, no listed statement for the predicate evaluator as a whole.
  `eval_taint_leaf_sound` is an over-approximation for one positive leaf evaluating to `TFalse`, for a bit of `over_z` and a
  namespace of the leaf: `ATDirect` gives `prov b p <> Direct`, `ATIndirect` gives Indirect implies the bit
  is in `ts_data`, `ATBoth` gives `m1 b p = m2 b p`. Nothing covers `TTrue`, negative leaves or
  `TPAnd` / `TPOr` / `TPNot`.
  `taint-verified/rocq/TaintCexp.v:1004-1024` `taint-verified/rocq/TaintCexp.v:1050-1061` `taint-verified/rocq/Extract.v:232`
- [C95] `api_reduce_taint_pred_hc`: well-formedness only.
  `taint-verified/rocq/TaintCexp.v:1114-1116` `taint-verified/rocq/TaintApi.v:716-718` `taint-verified/rocq/Extract.v:233`

## 5. Fidelity to upstream

- [C96] The stage records eight defects, named on its `WITNESS` lines: the recursive unscope, Mem_exec
  ACSL taint, `is_included`, `start_call` callee, two `logic_assign` defects, auto-taint first byte, and
  slevel one-sided branch defects. Each `refute_buggy_*` theorem is paired with a `fixed_*` theorem.
  `taint-verified/rocq/NegativeWitnesses.v:5-12` `taint-verified/rocq/Extract.v:295-315`
- [C97] Recursive unscope: `mt_leave_scope_upstream` is `mt_remove_bases vars st`, a transcription of upstream
  `leave_scope`, which removes the variables' bases with no recursion test. Its refutation is a relational
  failure on one instance. Two further refutations target exported operations, not `_upstream` models:
  `ts_start_call` with swapped arguments and `ts_finalize_call` with an address-taken copy.
  `taint-verified/rocq/TaintDomain.v:1721-1723` `upstream:plugins/eva/src/domains/taint_domain.ml:763-775`
  `taint-verified/rocq/NegativeWitnesses.v:106-108` `taint-verified/rocq/NegativeWitnesses.v:146-149`
  `taint-verified/rocq/NegativeWitnesses.v:174-177`
- [C98] Mem_exec ACSL taint: `ts_filter_upstream` keeps the listed bases, clears the assumes and keeps
  `tainted_call`, as upstream `filter` does. The refutation uses `m_zero` for both memories, so only the
  flag clause of `gamma_single_rel` can fail: it exercises the clearing of assumes, not the loss of bases
  outside the cache key. The base side is covered by `TaintEngineHooks` statements, among them
  `memexec_unextended_key_partial_array_unsound` on `ts_reuse_memexec` with an unextended key.
  `taint-verified/rocq/TaintDomain.v:1728-1735` `upstream:plugins/eva/src/domains/taint_domain.ml:787-796`
  `taint-verified/rocq/NegativeWitnesses.v:226-230` `taint-verified/rocq/TaintEngineHooks.v:269-283`
- [C99] `is_included`: `ts_is_included_upstream` compares only the two zones, as upstream does; the refutation
  shows inclusion true while the relation with flag `true` holds of the first state and fails for the
  second.
  `taint-verified/rocq/TaintDomain.v:1740-1742` `upstream:plugins/eva/src/domains/taint_domain.ml:233-235`
  `taint-verified/rocq/NegativeWitnesses.v:247-250`
- [C100] `start_call` callee: `ts_start_call_upstream` is `ts_start_call` with an empty callee zone; upstream
  `start_call` sets `tainted_call` from the scope alone. The refutation is an equation on the
  `ts_tainted_call` flag, not a relational failure.
  `taint-verified/rocq/TaintDomain.v:1747-1749` `upstream:plugins/eva/src/domains/taint_domain.ml:476-480`
  `taint-verified/rocq/NegativeWitnesses.v:277-278`
- [C101] `logic_assign`: `ts_logic_assign_upstream` joins `dst_zone` into `ts_data` iff a from-zone meets
  the data or control zone of `pre_st`, as upstream `logic_assign_per_taint` joins `loc_zone` into
  `locs_data` when a `\from` location meets the state. The first refutation is relational (flag `true`).
  The second is an equation on `tz_intersects` of the control zone: since `gamma_single_rel` treats data
  and control alike (C18), the difference this witness names is not expressed by that relation.
  `taint-verified/rocq/TaintDomain.v:1756-1761` `upstream:plugins/eva/src/domains/taint_domain.ml:708-730`
  `taint-verified/rocq/NegativeWitnesses.v:296-299` `taint-verified/rocq/NegativeWitnesses.v:336-338`
- [C102] Auto-taint first byte, candidate: `ts_auto_taint_buf_upstream` joins bits 0 to 7 of the given base.
  Upstream `arg_to_zone` makes a location from the addresses of the argument value with size
  `Bit_utils.sizeof_pointed` of the formal's type and takes its valid write bits. The model fixes offset 0
  and 8 bits, so it coincides with that zone only when the argument points at offset 0 of one base and the
  pointed type is 8 bits wide, the `char` pointer case its comment names.
  `taint-verified/rocq/TaintDomain.v:1766-1773` `upstream:plugins/eva/src/domains/taint_domain.ml:506-513`
- [C103] Slevel one-sided branch: `ts_slevel_postdom_upstream` joins `ts_assign` applied separately to two
  traces. Its comment cites `taint_domain.ml:417-436, 444-459`; at this commit those lines lie inside
  `assign_aux` (412-449) and `assign` (451-458), and a search of the file at this commit finds neither
  `partition` nor `slevel`: the model states a hypothesis about Eva's engine, refuted on one instance.
  `taint-verified/rocq/TaintDomain.v:1775-1786` `upstream:plugins/eva/src/domains/taint_domain.ml:412-458`
  `taint-verified/rocq/NegativeWitnesses.v:396-399`
- [C104] The harness comment states that no operation of the extraction is compared there with a function
  of stock Frama-C (parts B to D run stock Frama-C against a C99 oracle). The fidelity of the `_upstream`
  models therefore rests on reading.
  `taint-verified/diff/diff_probe.ml:1016-1026`
- [C105] Transcriptions in which I found no difference: `ts_join` / `ts_narrow` with upstream
  `join` / `narrow`, `ts_intersects` with `intersects`, `ts_filter_assumes` with
  `filter_active_tainted_assumes`, `ts_assume` with `assume` (statement present), and `ts_finalize_call`
  with `finalize_call`.
  `taint-verified/rocq/TaintState.v:41-70` `upstream:plugins/eva/src/domains/taint_domain.ml:214-230`
  `taint-verified/rocq/TaintState.v:90-91` `upstream:plugins/eva/src/domains/taint_domain.ml:238-240`
  `taint-verified/rocq/TaintDomain.v:105-152` `upstream:plugins/eva/src/domains/taint_domain.ml:358-364`
  `upstream:plugins/eva/src/domains/taint_domain.ml:460-474` `taint-verified/rocq/TaintDomain.v:384-389`
  `upstream:plugins/eva/src/domains/taint_domain.ml:544-548`
- [C106] `ts_assign_aux` computes the data flag as `ts_data` meeting `deps_data` and the control flag as
  scope, or `lv_indirect` tainted, or `ts_control` meeting `deps_data`, or `deps_indirect` tainted, then
  joins, subtracts (singleton) or keeps, as upstream `assign_aux` does. `ts_start_call` filters assumes,
  empties them, sets `tainted_call`, and folds `ts_assign_aux` over the arguments with the lvalue
  `(formal zone, bottom, true)`, as upstream does with `lval_deps` of `Var vi, NoOffset`; the one
  difference is the callee term (C100).
  `taint-verified/rocq/TaintDomain.v:49-52` `taint-verified/rocq/TaintDomain.v:220-228`
  `upstream:plugins/eva/src/domains/taint_domain.ml:426-449` `taint-verified/rocq/TaintDomain.v:370-379`
  `upstream:plugins/eva/src/domains/taint_domain.ml:476-488` `upstream:plugins/eva/src/domains/taint_domain.ml:375-379`
- [C107] Multi-state transcriptions without difference: `mt_join` keeps one-sided keys and `mt_narrow` drops
  them, as upstream `join` / `narrow`; `mt_is_included` compares keys found only in the first map with
  `ts_empty`, as upstream `is_included` uses `find_or_empty`; `mt_is_tainted`, `mt_taint_names_by_kind`
  and `mt_relate` follow `is_tainted`, `taint_names_by_kind` and `relate`.
  `taint-verified/rocq/TaintState.v:1001-1084` `upstream:plugins/eva/src/domains/taint_domain.ml:289-327`
  `taint-verified/rocq/TaintState.v:1086-1139` `upstream:plugins/eva/src/domains/taint_domain.ml:1193-1236`
  `upstream:plugins/eva/src/domains/taint_domain.ml:785`
- [C108] `mt_finalize_call` merges the two maps with `ts_empty` for a missing side and drops results that
  are empty, as upstream does; it omits upstream's addition of the `auto` namespace under
  `-eva-taint-auto`, which the stage offers as the separate operation `mt_auto_taint_buf` in a
  caller-chosen namespace (candidate structural difference).
  `taint-verified/rocq/TaintDomain.v:1345-1360` `upstream:plugins/eva/src/domains/taint_domain.ml:632-660`
  `taint-verified/rocq/TaintDomain.v:1562-1567`
- [C109] `mt_enter_scope` follows upstream `enter_scope` given the private zones; the choice of private
  variables by type qualifier is left to the caller.
  `taint-verified/rocq/TaintDomain.v:1362-1375` `upstream:plugins/eva/src/domains/taint_domain.ml:745-761`
- [C110] `eval_taint_leaf_hc` returns `TUnknown` on a hit and `TFalse` otherwise (inverted for a negative
  leaf) and `TUnknown` on `MTTop`; upstream `evaluate_taint_term` likewise returns only Unknown or False
  and `evaluate_taint_predicate` Unknown on Top. `eval_taint_pred_hc` has upstream's three-valued tables.
  Upstream also returns Unknown when the term zone cannot be evaluated; in Rocq the zone is an input.
  `taint-verified/rocq/TaintCexp.v:981-1024` `upstream:plugins/eva/src/domains/taint_domain.ml:1045-1096`
- [C111] Recorded in comments, without a negative witness: `mt_acsl_taint` creates missing namespaces,
  whereas upstream `reduce_by_taint_predicate` maps over existing keys; `mt_logic_assign` merges the keys
  of both states, whereas upstream `logic_assign` maps over the current state's keys.
  `taint-verified/rocq/TaintDomain.v:1450-1464` `upstream:plugins/eva/src/domains/taint_domain.ml:1021-1026`
  `taint-verified/rocq/TaintDomain.v:1501-1518` `upstream:plugins/eva/src/domains/taint_domain.ml:732-741`
- [C112] Candidate: for a positive leaf `reduce_taint_pred_hc` joins `over_z`, whereas upstream
  `reduce_by_taint_predicate` joins the under-approximation `under`; a comment says `over_z` is used for
  soundness, with no witness.
  `taint-verified/rocq/TaintCexp.v:1035-1038` `upstream:plugins/eva/src/domains/taint_domain.ml:1008-1018`
  `taint-verified/rocq/TaintDomain.v:1452`
- [C113] Candidate: `ts_top` has `ts_tainted_call = true`, whereas upstream `top` has `tainted_call = false`.
  `taint-verified/rocq/TaintState.v:28-29` `upstream:plugins/eva/src/domains/taint_domain.ml:206-211`
- [C114] Candidate: `ts_reuse_memexec` keeps the assumes and `tainted_call` of `cur_in`, whereas upstream
  `reuse` is `join (remove_bases bases current_input) previous_output`, and `join` unions the assume sets
  and takes the disjunction of `tainted_call`.
  `taint-verified/rocq/TaintState.v:832-839` `upstream:plugins/eva/src/domains/taint_domain.ml:800-805`
  `upstream:plugins/eva/src/domains/taint_domain.ml:214-218`
- [C115] Candidate: `mt_reuse` resets a namespace present only in `prev_out` to its two zones with
  `ss_empty` and `false`, whereas the upstream multi `join` keeps a one-sided entry unchanged.
  `taint-verified/rocq/TaintState.v:1181-1192` `upstream:plugins/eva/src/domains/taint_domain.ml:289-297`
- [C116] Candidate: `ts_assign` and `ts_assume` always filter assumes at a given statement, whereas upstream
  `assign` and `assume` return the state unchanged when `Position.stmt pos` is `None`; at the Frama-C-facing
  multi-state boundary, `api_mt_assign_hc_opt` and `api_mt_assume_hc_opt` handle the `None` case by returning
  `st` unchanged.
  `taint-verified/rocq/TaintDomain.v:142-152` `taint-verified/rocq/TaintDomain.v:230-233`
  `taint-verified/rocq/TaintApi.v:725-745` `upstream:plugins/eva/src/domains/taint_domain.ml:451-463`
- [C117] Candidate: upstream `logic_assign_per_taint` returns the state unchanged when the pre-state taint
  is empty and for `Frees` / `Allocates` clauses, and skips `Address` dependencies. `ts_logic_assign` takes
  no clause kind and has no empty-taint test: with an empty `pre_st` and `cur_st` in a tainted scope it
  still joins `dst_zone` into `ts_control`. Its comment lists the scope case as part of the fix of #45. At
  the Frama-C-facing multi-state boundary, `api_mt_logic_assign_deps_hc_opt` returns `st` unchanged on `None`
  (a non-`assigns` clause).
  `taint-verified/rocq/TaintDomain.v:1477-1499` `taint-verified/rocq/TaintApi.v:725-728`
  `taint-verified/rocq/TaintApi.v:747-754` `upstream:plugins/eva/src/domains/taint_domain.ml:708-723`
- [C118] Candidate: upstream auto-taint picks targets by function name, counts `%` in a `scanf` format, and
  taints the result of `getchar` / `getc`; the Rocq takes the target (`AutoNone`, `AutoTop`,
  `AutoBases`) from the caller. Upstream `dont_taint_singleton` removes singleton-valued lvalues from the
  dependencies when `ignore_singletons ()` holds; in Rocq the dependencies are an input.
  `upstream:plugins/eva/src/domains/taint_domain.ml:14-38` `upstream:plugins/eva/src/domains/taint_domain.ml:490-492`
  `upstream:plugins/eva/src/domains/taint_domain.ml:552-589` `upstream:plugins/eva/src/domains/taint_domain.ml:414-424`
  `taint-verified/rocq/TaintCexp.v:909-927`

## 6. Limits of what is proved

- [C119] A caller must supply hooks satisfying `wf_taint_hc_hooks` for any `hc_eq` equation to apply; the
  harness notes that a fast equality answering true for different maps changes results.
  `taint-verified/rocq/TaintTypes.v:581-589` `taint-verified/diff/diff_probe.ml:1081-1083`
- [C120] A caller supplies every semantic input: `deps`, `lval_info`, `postdom`, `callee_zone`, `subst`,
  `withdrawal`, private zones, `over_z` / `under_z`, `from_zones`, `lhs_indirect`, namespaces and
  auto-taint targets. The soundness statements take facts about the concrete memories stated in terms of
  these inputs as premises; only the Clight bridge derives some of them from CompCert evaluation.
  `taint-verified/rocq/TaintDomain.v:304-319` `taint-verified/rocq/TaintDomain.v:1658-1673`
  `taint-verified/rocq/TaintCompCertBridge.v:867-905`
- [C121] The choice between recursive and non-recursive transfers is the caller's: `mt_leave_scope` with
  `is_recursive = true` returns the state unchanged, the recursive variants need a renaming `subst` and a
  `withdrawal` list, and the non-recursive `ts_start_call` / `ts_finalize_call` fail the relation on the
  recursion instances of C97.
  `taint-verified/rocq/TaintDomain.v:1377-1379` `taint-verified/rocq/TaintDomain.v:776-789`
  `taint-verified/rocq/TaintDomain.v:917-921` `taint-verified/rocq/NegativeWitnesses.v:146-149`
- [C122] The reuse statements assume that the cached `prev_out` relates the actual outputs with flag
  `false` and that the call changes nothing outside the given bases; these are obligations on Mem_exec,
  not proved here.
  `taint-verified/rocq/TaintState.v:953-960` `taint-verified/rocq/TaintEngineHooks.v:97-107`
- [C123] Extraction: `Extract Inductive` maps `positive`, `Z` and `N` to `Zarith_shim.z`, `nat` to OCaml
  `int` and `comparison` to `int`; 72 `Extract Inlined Constant` directives send Z, Pos and N arithmetic
  to `Zarith_shim` and `Init.Nat.add` to OCaml `(+)`; there is no `Extract Constant`, and `ExtrOcamlBasic`
  is imported. `ExtractDiff.v` repeats the same directives verbatim. Rocq `nat` values therefore become
  bounded OCaml `int` values.
  `taint-verified/rocq/Extract.v:2` `taint-verified/rocq/Extract.v:320-340` `taint-verified/rocq/Extract.v:342-413`
  `taint-verified/rocq/ExtractDiff.v:22-42` `taint-verified/rocq/ExtractDiff.v:44-115`
- [C124] The Clight bridge covers two terminating big-step executions (`exec_stmt` with an outcome);
  diverging executions are outside it. It also requires the two memories to have the same permissions and
  maps bits to bytes by `p / 8`; it imports the x86_64 `Archi`.
  `taint-verified/rocq/TaintCompCertBridge.v:797-824` `taint-verified/rocq/TaintCompCertBridge.v:33`
  `taint-verified/rocq/TaintCompCertBridge.v:51-62`
- [C125] The bridge theorems in the `Print Assumptions` list are `clight_taint_rel_*` (untainted byte and
  temporary agreement, join, weaken), the expression / lvalue / list non-interference theorems,
  `bridge_ts_eval_deps_byte_agree`, `clight_confined_pair_sound`, `bridge_confined_sloop`, `bridge_ni_*` for
  `Sskip`, `Sset`, `Sassign`, `Ssequence`, `Sifthenelse`, `Sloop`, internal function calls and `Scall`, and
  two examples. I read the statements of the first ones and of `bridge_ni_sskip`, `bridge_ni_sset`,
  `bridge_ni_sassign_strong` and the two `Scall` theorems only.
  `taint-verified/rocq/Extract.v:269-293` `taint-verified/rocq/TaintCompCertBridge.v:273-340`
  `taint-verified/rocq/TaintCompCertBridge.v:827-905` `taint-verified/rocq/TaintCompCertBridge.v:1403-1472`
- [C126] Absent relational statements a reader might expect: none for `mt_assign`, `mt_assume`,
  `mt_start_call`, `mt_finalize_call`, `mt_enter_scope`, `mt_acsl_taint`, `mt_acsl_untaint`,
  `mt_logic_assign`, `api_mt_assign_hc_opt`, `api_mt_assume_hc_opt`, `api_mt_logic_assign_deps_hc_opt`,
  `mt_widen`, `mt_narrow`, `mt_filter`, `ts_assign`, `ts_assign_loc`, `ts_acsl_untaint`,
  for the result of `ts_start_call`, and for `eval_taint_pred_hc` beyond one leaf (C60, C69, C70, C75, C77,
  C79 to C81, C93, C94).
  `taint-verified/rocq/Extract.v:12-315`
- [C127] Absent precision statements: none says that a join is least, that `tz_diff` removes the bits of
  `z2`, that `tz_narrow` is below its arguments, that `tz_intersects` true implies a common bit, or that
  widening stabilises.
  `taint-verified/rocq/TaintZone.v:816-819` `taint-verified/rocq/TaintZone.v:933-936`
  `taint-verified/rocq/TaintZone.v:1067-1070` `taint-verified/rocq/TaintZone.v:1241-1244`
- [C128] Absent multi-namespace statements: the relation is per namespace, so no statement relates the
  private and public namespaces to a secure-flow property; `mt_assign_interference_sound` is an equation
  on two flags.
  `taint-verified/rocq/TaintTypes.v:681-686` `taint-verified/rocq/TaintCexp.v:810-816`
- [C129] A `TZTop` zone cannot shrink under a strong update: `tz_diff` returns a `TZTop` first argument
  unchanged and `tz_add` leaves `TZTop BSTop` unchanged.
  `taint-verified/rocq/TaintZone.v:520-525` `taint-verified/rocq/TaintZone.v:442-455`
- [C130] `mt_all_assumes` returns `[]` for `MTTop`; if a caller builds the input of
  `partitions_must_merge` (a list of assume lists) with it, a top state contributes no assume statement.
  No listed statement mentions `mt_all_assumes`.
  `taint-verified/rocq/TaintCexp.v:768-772` `taint-verified/rocq/TaintEngineHooks.v:330-332`
- [C131] The two `Scall` bridge theorems take the callee's behaviour as a premise. With an untainted callee
  expression: any two `eval_funcall` runs of a function give final memories related by `post_call` with
  flag `false`, with the same permissions, and equal results when `res_tk` is Untainted. With a tainted
  callee: every run of any function leaves each byte outside the zones of `post_call`, and the
  permissions, unchanged, and `post_call` must include both `ts_start_call (...) (ct_mem pre)` and
  `ct_mem pre`; the result temporary is then marked Indirect.
  `taint-verified/rocq/TaintCompCertBridge.v:1403-1419` `taint-verified/rocq/TaintCompCertBridge.v:1452-1472`
