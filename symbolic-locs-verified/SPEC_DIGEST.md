# Specification digest: `symbolic-locs-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/symbolic-locs-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `symbolic-locs-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage presents itself as a model of the Eva "symbolic-locations" domain of Frama-C 34.0~beta,
  files symbolic_locs.ml and hcexprs.ml (`symbolic-locs-verified/rocq/SymLocTypes.v:1-2`,
  `symbolic-locs-verified/rocq/SymLocState.v:3`, `symbolic-locs-verified/rocq/SymLocDomain.v:4`). At the
  pinned commit the interface of symbolic_locs.ml exports only the leaf domain D, with value Cvalue.V.t and
  location Precise_locs.precise_location, and `registered`
  (`upstream:plugins/eva/src/domains/symbolic_locs.mli:12-16`). The differential report of the stage
  records the Frama-C version it ran as 35.0~~dev (`symbolic-locs-verified/diff/diff_report.json:1`).
- [C2] The upstream state is the record `memory` with fields values (key to Cvalue.V), zones (key to
  Memory_zone), deps and syntactic_deps (base to key set)
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:147-155`). The Rocq record sl_state has the same four
  fields, named sl_values, sl_zones, sl_deps and sl_syn (`symbolic-locs-verified/rocq/SymLocTypes.v:2301-2308`).
- [C3] Upstream K2V is Hptmap.Make over the hash-consed keys K.HCE
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:23`); K2Z and B2K are bound to Hcexprs.HCEToZone and
  BaseToHCESet (`upstream:plugins/eva/src/domains/symbolic_locs.ml:141-142`,
  `upstream:plugins/eva/src/domains/hcexprs.ml:145-149`,
  `upstream:plugins/eva/src/domains/hcexprs.ml:187-189`). The Rocq kmap is a Patricia tree indexed by the
  structural hash sym_expr_hash of the key, each leaf a sorted collision bucket
  (`symbolic-locs-verified/rocq/SymLocTypes.v:1555-1565`); bmap is a Patricia tree from base id to a list of
  keys (`symbolic-locs-verified/rocq/SymLocTypes.v:2011-2021`). Hash-consing is replaced by a record of
  hooks, sl_hc_hooks, supplied by the caller (`symbolic-locs-verified/rocq/SymLocTypes.v:2261-2273`).
- [C4] Upstream keys are `E of Exp.t | LV of Lval.t` over Eva_ast terms, and an lvalue is never stored
  under E (`upstream:plugins/eva/src/domains/hcexprs.ml:12-13`,
  `upstream:plugins/eva/src/domains/hcexprs.ml:85-90`). Rocq keys are sym_expr with the eight constructors
  EConstInt, EConstFloat, ELVar, ELMem, EAddrOf, EUnOp, EBinOp, ECast
  (`symbolic-locs-verified/rocq/SymLocTypes.v:52-60`); there is no E/LV tag, and is_lval is true exactly on
  ELVar and ELMem (`symbolic-locs-verified/rocq/SymLocTypes.v:62-66`).
- [C5] C types are collapsed to scalar_ty: TyInt bits signed, TyFloat is_double, TyPtr
  (`symbolic-locs-verified/rocq/SymLocTypes.v:37-40`). A pointer type carries no pointee type and there is no
  struct, union or array type; field and index offsets exist only in the raw input of the lowering, which
  turns them into byte arithmetic on an address (`symbolic-locs-verified/rocq/SymLocsCexp.v:476-498`).
- [C6] unop has UNeg, UBitNot, ULNot, and binop has arithmetic, bitwise, BShl, BShr and six comparisons
  (`symbolic-locs-verified/rocq/SymLocTypes.v:42-50`). The raw lowering input sl_raw_binop has no shift
  constructor and lower_arith_binop maps no operator to BShl or BShr
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:322-328`, `symbolic-locs-verified/rocq/SymLocsCexp.v:379-396`).
  The Eva_ast forms StartOf and SizeOfArray (`upstream:plugins/eva/src/ast/eva_ast_deps.ml:39-42`) have no
  sym_expr counterpart.
- [C7] Abstract values are those of the sibling Cvalue model: aval := CvalTypes.cval, conc :=
  CvalTypes.cval_conc, gamma_aval := CvalTypes.gamma_cval, wf_aval := CvalTypes.wf_cval
  (`symbolic-locs-verified/rocq/SymLocTypes.v:430-441`). wf_state forbids a stored CVTop value and
  sl_add_key_hc leaves the state unchanged for one (`symbolic-locs-verified/rocq/SymLocTypes.v:2318-2320`,
  `symbolic-locs-verified/rocq/SymLocState.v:298-305`); the upstream model sl_widen_upstream stores the
  cv_widen result with no such test (`symbolic-locs-verified/rocq/SymLocDomain.v:1034`).
  Upstream values are Cvalue.V, whose type is Top of a base set and an origin, or Map
  (`upstream:src/kernel/services/abstract_interp/cvalue.mli:21-31`,
  `upstream:src/kernel/services/abstract_interp/addresses.mli:48-51`). The definitions of cval, gamma_cval,
  wf_cval, zone and gamma_zone are in sibling stages and were not read for this digest.
- [C8] The concrete side is a memory model, not C: cmem maps a (base, offset) cell to an optional conc and
  has a liveness flag per base (`symbolic-locs-verified/rocq/SymLocTypes.v:517-522`); cell returns None on a
  dead base (`symbolic-locs-verified/rocq/SymLocTypes.v:524-525`); cm_write changes one cell and cm_kill
  clears the liveness of a list of bases (`symbolic-locs-verified/rocq/SymLocTypes.v:527-534`).
- [C9] raw_eval (`symbolic-locs-verified/rocq/SymLocTypes.v:536-571`): an integer constant is wrapped to its
  width; ELVar vid reads cell (vid, 0); ELMem reads the one cell at the pointer's base and offset whatever its
  type; the vol flags play no part; EAddrOf (ELVar vid) is CCPtr vid 0 with no liveness test; EAddrOf of a
  non-lvalue is None; None propagates. eval_addr gives (vid, 0) for ELVar and the pointer's base and offset
  for ELMem (`symbolic-locs-verified/rocq/SymLocTypes.v:573-583`).
- [C10] Concrete operators (`symbolic-locs-verified/rocq/SymLocTypes.v:467-515`): integer results are wrapped
  by wrap_int and have no overflow case; division and modulo use Z.quot and Z.rem and give None on a zero
  divisor; pointer plus or minus an integer adds the integer to, or subtracts it from, the offset unscaled; == and != go through
  conc_eq, which is None for pointers into different bases and for floats
  (`symbolic-locs-verified/rocq/SymLocTypes.v:459-465`); order comparisons and unary operators are defined on
  integers only; casts are defined int to int, float to float of the same precision and pointer to pointer;
  shifts and all float arithmetic evaluate to None.
- [C11] Scaling by the element size is done in the lowering, as a multiplication in TyInt 64 true of the
  index cast to that type (`symbolic-locs-verified/rocq/SymLocsCexp.v:347-352`,
  `symbolic-locs-verified/rocq/SymLocsCexp.v:422-437`); a field offset adds bit_offset / 8 and is rejected
  for a bitfield or when bit_offset mod 8 <> 0 (`symbolic-locs-verified/rocq/SymLocsCexp.v:480-489`).
- [C12] Upstream computes the zone of a key with Eva_ast.PreciseDepsOf, zone_of_exp and
  indirect_zone_of_lval (`upstream:plugins/eva/src/domains/symbolic_locs.ml:357-374`,
  `upstream:plugins/eva/src/ast/eva_ast_deps.ml:31-68`). The Rocq counterparts expr_zone and indirect_zone
  take a location oracle loc (`symbolic-locs-verified/rocq/SymLocTypes.v:710-733`); neither is named in the
  Extraction command of `Extract.v` (`symbolic-locs-verified/rocq/Extract.v:471-505`) or `ExtractDiff.v`
  (`symbolic-locs-verified/rocq/ExtractDiff.v:222-353`), so every zone the extracted code stores is given by
  its caller.
- [C13] Parts of upstream D with no Rocq model: get_locs and get_val
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:459-473`), the reductness, initialized and escaping
  filter of update (`upstream:plugins/eva/src/domains/symbolic_locs.ml:484-486`), top_query and the alarm
  sets returned by extract (`upstream:plugins/eva/src/domains/symbolic_locs.ml:549-564`), relate
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:576`), project
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:602`), and initialize_variable_using_type and
  initialize_variable (`upstream:plugins/eva/src/domains/symbolic_locs.ml:614-615`). The Rocq files mention
  alarms only in comments (`symbolic-locs-verified/rocq/SymLocDomain.v:132-133`).
- [C14] Extraction is split into two files under identical directives: `Extract.v` exports the 34 Frama-C-facing
  roots (5 `SymLocTypes` hash/equality helpers and 29 `SymLocApi.api_*` operations,
  `symbolic-locs-verified/rocq/Extract.v:461-505`), while `ExtractDiff.v` exports all 131 roots for the
  differential harness (the same 5 `SymLocTypes` helpers plus all 126 `SymLocApi.api_*` definitions,
  `symbolic-locs-verified/rocq/SymLocApi.v:1-6`, `symbolic-locs-verified/rocq/SymLocApi.v:412-435`,
  `symbolic-locs-verified/rocq/ExtractDiff.v:219-353`). Six of the differential-only names, the `*_upstream`
  definitions, model the upstream behaviour rather than the verified domain
  (`symbolic-locs-verified/rocq/SymLocApi.v:174-186`, `symbolic-locs-verified/rocq/ExtractDiff.v:308-313`).
- [C15] SymLocCompCertBridge.v defines its own state clight_sl_state, a list of Clight expressions with
  abstract values, and its own concretisation clight_gamma over Clight.eval_expr
  (`symbolic-locs-verified/rocq/SymLocCompCertBridge.v:580-589`); the name SymLocTypes occurs in that file
  only in the Require of line 32 (`symbolic-locs-verified/rocq/SymLocCompCertBridge.v:32`). No theorem
  relates sl_state, raw_eval or cmem to Clight, so the bridge says nothing about the extracted operations
  (34 roots in `Extract.v`, 131 in `ExtractDiff.v`).

## 2. Concretisation

- [C16] gamma_state s st holds when, for every key k bound to v in sl_values and to z in sl_zones,
  key_valid st k v z holds (`symbolic-locs-verified/rocq/SymLocTypes.v:2329-2333`). A key bound in only one
  of the two maps is not constrained; sl_deps and sl_syn play no part.
- [C17] key_valid st k v z (`symbolic-locs-verified/rocq/SymLocTypes.v:888-893`) has two parts: raw_eval st k
  = Some c with gamma_aval v c and nd st c; and footprint z k st, which says that every memory agreeing with
  st on the cells of z gives k the same raw_eval result (`symbolic-locs-verified/rocq/SymLocTypes.v:638-641`,
  `symbolic-locs-verified/rocq/SymLocTypes.v:629-630`). A binding therefore also asserts that k evaluates
  (is not None) in st.
- [C18] nd st c (`symbolic-locs-verified/rocq/SymLocTypes.v:598-604`) requires a pointer to point into a live
  base, and holds of every integer, float and garbled value (branch `_ => True`, line 603). Liveness of the
  pointed base is the only dangling notion; a cell holds Some c or None, with no separate uninitialized or
  escaping state.
- [C19] Top: sl_top is the four empty maps and sl_empty is defined as sl_top
  (`symbolic-locs-verified/rocq/SymLocState.v:25-28`); sl_top_sound states gamma_state sl_top st for every
  st (`symbolic-locs-verified/rocq/SymLocState.v:44`). Upstream top is also the four empty maps, and empty
  returns it (`upstream:plugins/eva/src/domains/symbolic_locs.ml:199-206`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:452`).
- [C20] Bottom: the record sl_state has no bottom constructor or flag
  (`symbolic-locs-verified/rocq/SymLocTypes.v:2303-2308`), and no definition of the stage names a bottom
  state. Upstream narrow returns its first argument and never bottom
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:316-317`), and Rocq sl_narrow returns s1
  (`symbolic-locs-verified/rocq/SymLocState.v:1053-1054`).
- [C21] A missing key stands for top in both: the comment on sl_top
  (`symbolic-locs-verified/rocq/SymLocState.v:25`) and the K2V.join and K2V.is_included comments upstream
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:29-30`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:67-73`).
- [C22] Memory relations used as premises: agree_on, agree_outside, zones_disjoint
  (`symbolic-locs-verified/rocq/SymLocTypes.v:629-636`), live_same and base_frame
  (`symbolic-locs-verified/rocq/SymLocTypes.v:895-901`), bases_agree
  (`symbolic-locs-verified/rocq/SymLocDomain.v:933-936`), cm_rename and involutive
  (`symbolic-locs-verified/rocq/SymLocDomain.v:416-419`, `symbolic-locs-verified/rocq/SymLocDomain.v:433`).
  The transfer statements either keep the memory st (update, add_key, filter, rebuild, extract), fix it to
  cm_write st b p c (store, assign with a value) or to cm_kill (leave_scope, free), or quantify over every st'
  in one of these relations (kill, remove_bases, overwrite, enter_scope, recursion, reuse)
  (`symbolic-locs-verified/rocq/SymLocApi.v:284-374`).
- [C23] entry_sound st e is key_valid of the entry's key, value and zone; entry_wf sc e is wf_aval of the
  value and wf_zone of the zone (`symbolic-locs-verified/rocq/SymLocDomain.v:71-82`).
- [C24] The soundness proofs rely on sibling statements about values and zones: cv_join_sound,
  cv_widen_sound and cv_is_included_sound (`symbolic-locs-verified/rocq/SymLocState.v:980`,
  `symbolic-locs-verified/rocq/SymLocState.v:1031`, `symbolic-locs-verified/rocq/SymLocState.v:1111`),
  z_join_sound and z_is_included_sound (`symbolic-locs-verified/rocq/SymLocState.v:944`,
  `symbolic-locs-verified/rocq/SymLocState.v:1115`), z_intersects_sound
  (`symbolic-locs-verified/rocq/SymLocState.v:446`). Their statements were not read here.
- [C25] gamma_state_volatile_stable (`symbolic-locs-verified/rocq/SymLocTypes.v:2335-2342`): when no zone of
  the state covers a cell flagged volatile, and the memory changes only on volatile cells with the same
  liveness, the state stays valid.

## 3. Well-formedness

- [C26] wf_state sc s (`symbolic-locs-verified/rocq/SymLocTypes.v:2313-2327`) has eight clauses: the two
  kmaps are canonical (wf_kmap) and the two bmaps are canonical (wf_bmap); every stored value satisfies
  wf_aval sc, is a CVMap, has a key with expr_is_volatile = false, and has a zone; every stored zone
  satisfies wf_zone and is a ZMap; for a key with value and zone, every base of a cell in gamma_zone of its
  zone lists the key in sl_deps; every base of key_vars k ++ aval_base_list v lists the key in sl_syn.
- [C27] The indexes need only contain the inverse maps and may contain more
  (`symbolic-locs-verified/rocq/SymLocTypes.v:2310-2312`). Upstream states as invariant that values and zones
  have exactly the same keys and that both indexes can be rebuilt
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:156-158`); wf_state requires that every value key has a
  zone, not the converse (`symbolic-locs-verified/rocq/SymLocTypes.v:2318-2321`).
- [C28] A canonical kmap is a well-formed Patricia tree whose buckets are non-empty, sorted, and hold only
  keys whose sym_expr_hash is the leaf index (`symbolic-locs-verified/rocq/SymLocTypes.v:1604-1609`); a
  canonical bmap holds non-empty sorted key lists (`symbolic-locs-verified/rocq/SymLocTypes.v:2060-2062`).
- [C29] Audited preservation theorems for wf_state (`symbolic-locs-verified/rocq/Extract.v:45-90`,
  `symbolic-locs-verified/rocq/Extract.v:104-142`) cover sl_top, remove_key(s), add_key (extra premises
  wf_aval sc v and wf_zone z, `symbolic-locs-verified/rocq/SymLocState.v:354-356`), kill, remove_bases,
  remove_by_deps, remove_by_syn, prune, join, widen, narrow, update and assume (premise Forall entry_wf),
  store_value and assign (wf_zone of both zones, wf_aval of the value), logic_assign, enter_scope,
  leave_scope, free, overwrite, start_call, finalize_call, rebuild (from wf_bindings) and reuse (current
  input wf_state, previous output wf_bindings).
- [C30] The _hc preservation theorems carry the extra premise wf_sl_hc_hooks h
  (`symbolic-locs-verified/rocq/SymLocState.v:311-313`, `symbolic-locs-verified/rocq/SymLocsCexp.v:38-40`,
  `symbolic-locs-verified/rocq/SymLocsCexp.v:227-229`, `symbolic-locs-verified/rocq/SymLocsCexp.v:263-265`,
  `symbolic-locs-verified/rocq/SymLocsCexp.v:289-291`). wf_sl_hc_hooks asks that the three intern functions
  are the identity, that a fast-equality answer true implies equal lookups at every index, and that a
  value-equality answer true implies equality (`symbolic-locs-verified/rocq/SymLocTypes.v:2275-2284`).
- [C31] filter does not preserve wf_state: its result has empty indexes
  (`symbolic-locs-verified/rocq/SymLocDomain.v:737-744`), and only the weaker wf_bindings (the clauses on
  values and zones, `symbolic-locs-verified/rocq/SymLocDomain.v:724-732`) is shown to be preserved
  (`symbolic-locs-verified/rocq/SymLocDomain.v:767-768`, `symbolic-locs-verified/rocq/SymLocDomain.v:784-785`).
  rebuild returns a wf_state from a wf_bindings input (`symbolic-locs-verified/rocq/SymLocDomain.v:833`).
- [C32] sl_sorted is ksorted of sl_values and of sl_zones, with no condition on the values, the zones
  or the indexes (`symbolic-locs-verified/rocq/SymLocState.v:1135-1136`); it is what the update and assume soundness
  theorems require of the state (`symbolic-locs-verified/rocq/SymLocDomain.v:104-106`), and it is preserved
  by top, remove_key(s), add_key and combine (`symbolic-locs-verified/rocq/SymLocState.v:1138-1166`).
- [C33] The parameter sc of wf_state is the one passed to wf_aval, cv_join and cv_widen
  (`symbolic-locs-verified/rocq/SymLocState.v:955-956`, `symbolic-locs-verified/rocq/SymLocState.v:1004-1006`);
  no statement says which sc the OCaml caller must pass, and sl_find_sound fixes it to 0 in one branch of its
  disjunctive premise (`symbolic-locs-verified/rocq/SymLocState.v:47-48`).

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C34] api_ty_int, api_ty_float, api_ty_ptr, api_econst_int, api_econst_float, api_elvar, api_elmem,
  api_eaddrof, api_eunop, api_ebinop, api_ecast are constructor wrappers
  (`symbolic-locs-verified/rocq/SymLocApi.v:22-39`). Statement: none. Shape: none.
- [C35] api_is_lval (`symbolic-locs-verified/rocq/SymLocApi.v:41`): raw_eval_lval (audited,
  `symbolic-locs-verified/rocq/Extract.v:29`) states that when is_lval lv = true, raw_eval st lv is cell st b
  p for eval_addr st lv = Some (b, p), and None when eval_addr is None
  (`symbolic-locs-verified/rocq/SymLocTypes.v:585-591`). Shape: exact equation. Premise: is_lval lv = true.
- [C36] api_expr_ty and api_expr_is_volatile (`symbolic-locs-verified/rocq/SymLocApi.v:42-43`): none.
  expr_is_volatile is read by wf_state (`symbolic-locs-verified/rocq/SymLocTypes.v:2319`) and by the guard of
  add_key (`symbolic-locs-verified/rocq/SymLocState.v:296`); under EAddrOf it looks only inside an ELMem
  pointer (`symbolic-locs-verified/rocq/SymLocTypes.v:97-101`).
- [C37] api_sym_expr_cmp and api_sym_expr_eqb (`symbolic-locs-verified/rocq/SymLocApi.v:44-45`):
  sym_expr_cmp_refl, sym_expr_cmp_eq (Eq iff equal), sym_expr_cmp_antisym (CompOpp), sym_expr_cmp_trans (on
  Lt), sym_expr_eqb_eq and sym_expr_eq_dec (`symbolic-locs-verified/rocq/SymLocTypes.v:269-370`, audited at
  `symbolic-locs-verified/rocq/Extract.v:23-28`). Shape: exact equations. No premises.
- [C38] api_sym_expr_hash and api_key_vars (`symbolic-locs-verified/rocq/SymLocApi.v:46-47`): none. The hash
  enters the canonicity predicate wf_kmap (`symbolic-locs-verified/rocq/SymLocTypes.v:1606-1609`); key_vars
  enters the syntactic-index clause of wf_state (`symbolic-locs-verified/rocq/SymLocTypes.v:2325-2327`).
- [C39] api_conc_int, api_conc_ptr and api_conc_view (`symbolic-locs-verified/rocq/SymLocApi.v:53-54`,
  `symbolic-locs-verified/rocq/SymLocApi.v:57-67`): none. api_conc_view returns (4, (0, 0)) for every
  CCGarbled value (line 66).
- [C40] api_conc_float (`symbolic-locs-verified/rocq/SymLocApi.v:55`): float64_signed_zeros_distinct and
  float32_signed_zeros_distinct (`symbolic-locs-verified/rocq/SymLocTypes.v:606-617`) state only that the bit
  patterns 0 and 2^63 (resp. 2^31) give different conc values. Shape: closed instances.
- [C41] api_wrap_int (`symbolic-locs-verified/rocq/SymLocApi.v:69`): wrap_int_bitfield_3 (wrap_int 300 3
  false = 4) and wrap_int_bitfield_5_signed (wrap_int 17 5 true = -15)
  (`symbolic-locs-verified/rocq/SymLocTypes.v:619-623`). Shape: two closed instances, no general statement.
  For bits <= 0 wrap_int returns its input unchanged (`symbolic-locs-verified/rocq/SymLocTypes.v:446`).
- [C42] api_eval_unop, api_eval_binop, api_eval_cast and api_conc_eq
  (`symbolic-locs-verified/rocq/SymLocApi.v:70-75`): none; they are the definitions of the concrete semantics.
- [C43] api_mem_make (`symbolic-locs-verified/rocq/SymLocApi.v:84-86`): api_mem_make_cell
  (`symbolic-locs-verified/rocq/SymLocApi.v:270-272`): api_mem_cell of the built memory is None on a listed
  dead base and otherwise the first matching entry of the cell list
  (`symbolic-locs-verified/rocq/SymLocApi.v:77-81`). Shape: exact equation. No premises.
- [C44] api_mem_write, api_mem_kill, api_mem_cell, api_raw_eval and api_eval_addr
  (`symbolic-locs-verified/rocq/SymLocApi.v:88-92`): apart from raw_eval_lval (C35) and, for api_mem_cell
  on a memory built by api_mem_make, api_mem_make_cell (C43), no statement is about them alone;
  they appear as the concrete side of api_extract_sound, api_assign_value_sound, api_leave_scope_sound and
  api_free_sound (`symbolic-locs-verified/rocq/SymLocApi.v:284-287`,
  `symbolic-locs-verified/rocq/SymLocApi.v:332-352`).
- [C45] api_aval_int, api_aval_ints, api_aval_ptr, api_aval_join, api_aval_is_included, api_aval_bases
  (`symbolic-locs-verified/rocq/SymLocApi.v:98-103`): none in this stage. api_aval_ints and api_aval_ptr
  build CVMap literals directly, with base 0 for integers
  (`symbolic-locs-verified/rocq/SymLocApi.v:99-100`); no statement of the stage names them.
- [C46] api_zone_bottom, api_zone_base, api_zone_range, api_zone_join, api_zone_intersects,
  api_zone_bases (`symbolic-locs-verified/rocq/SymLocApi.v:105-110`): none in this stage. api_zone_range
  builds z_inject b (IItvList [(lo, hi)]) with no test of lo <= hi in its definition (line 107).
- [C47] api_top (`symbolic-locs-verified/rocq/SymLocApi.v:116`): api_top_wf (wf_state sc for every sc) and
  api_top_sound (gamma_state api_top st for every st) (`symbolic-locs-verified/rocq/SymLocApi.v:278-282`).
  Shape: over-approximation (all memories). No premises.
- [C48] api_empty (`symbolic-locs-verified/rocq/SymLocApi.v:117`): no theorem names it; it is sl_empty,
  defined as sl_top (`symbolic-locs-verified/rocq/SymLocState.v:28`), so the sl_top statements apply by
  unfolding.
- [C49] api_find (`symbolic-locs-verified/rocq/SymLocApi.v:118`): no API theorem; sl_find_sound (audited,
  `symbolic-locs-verified/rocq/Extract.v:47`) states that sl_find k s = Some v implies raw_eval st k = Some c
  with gamma_aval v c and nd st c (`symbolic-locs-verified/rocq/SymLocState.v:47-50`). Shape:
  over-approximation. Premises: gamma_state s st, and either wf_state 0 s or a zone bound to k.
- [C50] api_find_zone, api_keys, api_cardinal, api_deps_of, api_syn_of
  (`symbolic-locs-verified/rocq/SymLocApi.v:119-123`): none. api_cardinal counts the keys of sl_values only,
  through a nat (`symbolic-locs-verified/rocq/SymLocApi.v:121`).
- [C51] api_add_key (`symbolic-locs-verified/rocq/SymLocApi.v:125-126`): api_add_key_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:290-293`): gamma_state of the result in the same memory st.
  Shape: over-approximation. Premises: wf_kmap of sl_values and sl_zones, gamma_state s st, and key_valid st
  k v z for the new binding. Preservation: sl_add_key_wf with wf_aval sc v and wf_zone z
  (`symbolic-locs-verified/rocq/SymLocState.v:354-356`).
- [C52] api_remove_key (`symbolic-locs-verified/rocq/SymLocApi.v:127`): sl_remove_key_wf and
  sl_remove_key_sound (same memory; premises wf_kmap of both key maps and gamma_state)
  (`symbolic-locs-verified/rocq/SymLocState.v:175-176`, `symbolic-locs-verified/rocq/SymLocState.v:198-200`).
  Shape: over-approximation.
- [C53] api_kill (`symbolic-locs-verified/rocq/SymLocApi.v:128`): api_kill_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:295-299`): gamma_state (api_kill z s) st'. Shape:
  over-approximation of every post-memory st'. Premises: wf_state, wf_zone z, gamma_state s st,
  agree_outside z st st' (cells outside z unchanged) and live_same st st'.
- [C54] api_remove_bases (`symbolic-locs-verified/rocq/SymLocApi.v:129`): sl_remove_bases_sound
  (`symbolic-locs-verified/rocq/SymLocState.v:536-540`): gamma_state of the result in every st' with
  base_frame D st st' (only bases of D may change, in cells or liveness). Shape: over-approximation.
  Premises: wf_state, gamma_state s st.
- [C55] api_prune (`symbolic-locs-verified/rocq/SymLocApi.v:130`): sl_prune_sound (same memory) and
  sl_prune_keeps_only (every remaining value key satisfies keep)
  (`symbolic-locs-verified/rocq/SymLocState.v:623-629`). Shape: over-approximation plus a syntactic
  property. Premise: wf_state.
- [C56] api_join (`symbolic-locs-verified/rocq/SymLocApi.v:132`): api_join_sound_l and api_join_sound_r
  (`symbolic-locs-verified/rocq/SymLocApi.v:301-309`): gamma of either input implies gamma of the join.
  Shape: over-approximation. Premises: wf_state sc of both inputs, with the same sc passed to the join.
- [C57] api_widen (`symbolic-locs-verified/rocq/SymLocApi.v:133-134`): api_widen_sound_l and
  api_widen_sound_r (`symbolic-locs-verified/rocq/SymLocApi.v:311-319`), same shape and premises as join, for
  every hints list. No statement about termination of iterated widening.
- [C58] api_narrow (`symbolic-locs-verified/rocq/SymLocApi.v:135`): sl_narrow_sound
  (`symbolic-locs-verified/rocq/SymLocState.v:1059-1061`): gamma of both inputs implies gamma of the result,
  which is s1. Shape: over-approximation of the intersection. Premises: gamma_state of both inputs in st.
- [C59] api_is_included (`symbolic-locs-verified/rocq/SymLocApi.v:136`): api_is_included_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:321-325`): a true answer implies that gamma s1 st entails gamma s2
  st. Shape: soundness of a true answer only. Premises: wf_state sc of both inputs. sl_is_included_top
  (`symbolic-locs-verified/rocq/SymLocState.v:1127`) says every state is included in sl_top.
- [C60] api_entry (`symbolic-locs-verified/rocq/SymLocApi.v:142`): record constructor. Statement: none.
- [C61] api_interesting_exp (`symbolic-locs-verified/rocq/SymLocApi.v:143-144`):
  interesting_exp_not_comparison and interesting_exp_not_address
  (`symbolic-locs-verified/rocq/SymLocDomain.v:59-65`): false on a comparison and on an address-of. Shape:
  exact equations on syntax. Its two predicate arguments have no stated meaning.
- [C62] api_update (`symbolic-locs-verified/rocq/SymLocApi.v:146`): api_update_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:327-330`): gamma_state of the result in the same st. Shape:
  over-approximation. Premises: sl_sorted s (not wf_state), entry_sound st of every entry, gamma_state s st.
  sl_update_wf needs Forall entry_wf (`symbolic-locs-verified/rocq/SymLocDomain.v:94-95`).
- [C63] api_assume (`symbolic-locs-verified/rocq/SymLocApi.v:147`): sl_assume_wf and sl_assume_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:123-130`), the update statements, since sl_assume is sl_update
  (`symbolic-locs-verified/rocq/SymLocDomain.v:118-121`). The assumed condition is not an argument.
- [C64] api_extract (`symbolic-locs-verified/rocq/SymLocApi.v:148`): api_extract_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:284-288`): api_extract k s = Some v implies api_raw_eval st k =
  Some c with gamma_aval v c and nd st c. Shape: over-approximation. Premises: wf_state, gamma_state s st.
  A None answer carries no statement.
- [C65] api_store_value (`symbolic-locs-verified/rocq/SymLocApi.v:150-151`): sl_store_value_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:223-230`): gamma_state of the result in cm_write st b p c, for
  both values of exact. Shape: over-approximation. Premises: wf_state, wf_zone of z_lv and z_ind,
  gamma_state s st, eval_addr st lv = Some (b, p), cm_live st b = true, gamma_zone z_lv b p, addr_footprint
  z_ind lv st, gamma_aval v c, nd st c.
- [C66] api_store_indeterminate (`symbolic-locs-verified/rocq/SymLocApi.v:152-153`):
  sl_store_indeterminate_sound (`symbolic-locs-verified/rocq/SymLocDomain.v:265-270`), the kill statement:
  every st' with agree_outside z_lv st st' and live_same st st'.
- [C67] api_assign (`symbolic-locs-verified/rocq/SymLocApi.v:154-156`): api_assign_value_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:332-342`) only for ov = Some v, volatile = false, scalar = true,
  with the premises of C65 plus Forall entry_wf and Forall entry_sound for the update entries. The other
  cases have sl_assign_invalidate_sound (`symbolic-locs-verified/rocq/SymLocDomain.v:290-296`): premise
  volatile || negb scalar = true or ov = None; every st' with agree_outside z_lv st st' and live_same.
- [C68] api_logic_assign (`symbolic-locs-verified/rocq/SymLocApi.v:157`): sl_logic_assign_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:315-320`), the kill statement.
- [C69] api_enter_scope (`symbolic-locs-verified/rocq/SymLocApi.v:159`): sl_enter_scope_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:342-345`): gamma in every st' with base_frame vars st st'.
  Shape: over-approximation. Premises: wf_state, gamma_state s st.
- [C70] api_leave_scope and api_free (`symbolic-locs-verified/rocq/SymLocApi.v:160-161`):
  api_leave_scope_sound and api_free_sound (`symbolic-locs-verified/rocq/SymLocApi.v:344-352`): gamma in
  api_mem_kill vars st (resp. bs). Shape: over-approximation for the one post-memory in which only the
  liveness of the listed bases changes. Premises: wf_state, gamma_state s st.
- [C71] api_overwrite (`symbolic-locs-verified/rocq/SymLocApi.v:162`): sl_overwrite_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:396-400`): gamma in every st' with base_frame bs st st' and
  live_same st st'; the live_same premise excludes any change of liveness.
- [C72] api_start_call (`symbolic-locs-verified/rocq/SymLocApi.v:164-165`): for rec_bases = None,
  sl_start_call_sound (`symbolic-locs-verified/rocq/SymLocDomain.v:653-656`), same memory, premises Forall
  entry_sound, gamma_state, wf_state. For Some D, api_start_recursive_call_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:361-367`), with in addition Forall entry_wf, involutive sg, sg b =
  b for b outside D, and base_frame D (cm_rename sg st) st'.
- [C73] api_finalize_call (`symbolic-locs-verified/rocq/SymLocApi.v:166-167`): for None,
  sl_finalize_call_sound (`symbolic-locs-verified/rocq/SymLocDomain.v:702-704`) holds because the result is
  post itself; for Some D, api_finalize_recursive_call_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:354-359`) with the renaming premises of C72.
- [C74] api_filter (`symbolic-locs-verified/rocq/SymLocApi.v:169`): sl_filter_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:798-801`), same memory, premises wf_kmap of both key maps;
  sl_filter_bindings for wf_bindings. Shape: over-approximation.
- [C75] api_rebuild (`symbolic-locs-verified/rocq/SymLocApi.v:170`): sl_rebuild_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:861-862`), same memory, no well-formedness premise;
  sl_rebuild_wf from wf_bindings (`symbolic-locs-verified/rocq/SymLocDomain.v:833`).
- [C76] api_reuse (`symbolic-locs-verified/rocq/SymLocApi.v:171-172`): api_reuse_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:369-374`): gamma (api_reuse B cur prev) st_out. Premises:
  wf_state cur, wf_bindings prev, gamma cur st_in, gamma prev st_out0, base_frame B st_in st_out, bases_agree
  B st_out0 st_out. Shape: over-approximation of a memory that agrees with the new input outside B and with
  the cached output on B.
- [C77] api_leave_scope_upstream, api_free_upstream, api_start_call_upstream, api_finalize_call_upstream,
  api_reuse_upstream, api_widen_upstream (`symbolic-locs-verified/rocq/SymLocApi.v:174-186`): no soundness
  statement, by design (comment at lines 174-175). Five of them are the subject of refute_* theorems
  (`symbolic-locs-verified/rocq/Extract.v:238-260`); api_widen_upstream only of a companion instance
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:506-509`). Shape: none (negative statements only).
- [C78] api_hc_default (`symbolic-locs-verified/rocq/SymLocApi.v:192`): no audited statement.
  sl_hc_default_wf is a Lemma (`symbolic-locs-verified/rocq/SymLocTypes.v:2292-2295`), absent from the Print
  Assumptions list of SymLocTypes (`symbolic-locs-verified/rocq/Extract.v:22-42`).
- [C79] api_add_key_hc, api_remove_key_hc, api_kill_hc, api_remove_bases_hc, api_prune_hc
  (`symbolic-locs-verified/rocq/SymLocApi.v:193-202`): sl_add_key_hc_sound/_wf, sl_remove_key_hc_sound/_wf,
  sl_kill_hc_sound/_wf, sl_remove_bases_hc_sound/_wf, sl_prune_hc_sound/_wf (audited,
  `symbolic-locs-verified/rocq/Extract.v:48-75`), with the shapes and premises of C51 to C55 plus
  wf_sl_hc_hooks h; sl_remove_key_hc_sound needs wf_kmap, not wf_state
  (`symbolic-locs-verified/rocq/SymLocState.v:181-183`). No keeps_only statement exists for prune_hc.
- [C80] api_join_hc and api_widen_hc (`symbolic-locs-verified/rocq/SymLocApi.v:203-206`):
  api_join_hc_sound_l (`symbolic-locs-verified/rocq/SymLocApi.v:376-379`), sl_join_hc_sound_r, and
  sl_widen_hc_sound_l and _r (`symbolic-locs-verified/rocq/SymLocState.v:988-990`,
  `symbolic-locs-verified/rocq/SymLocState.v:1025-1041`), as C56 and C57 plus wf_sl_hc_hooks h.
- [C81] api_is_included_hc (`symbolic-locs-verified/rocq/SymLocApi.v:207-208`): api_is_included_hc_sound
  (`symbolic-locs-verified/rocq/SymLocApi.v:381-385`), as C59 plus wf_sl_hc_hooks h.
- [C82] api_update_hc (`symbolic-locs-verified/rocq/SymLocApi.v:209-210`): sl_update_hc_sound
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:49-52`): same memory; premises wf_sl_hc_hooks, wf_state,
  Forall entry_wf, Forall entry_sound, gamma_state. Unlike api_update_sound it assumes wf_state and entry_wf.
- [C83] api_assume_hc (`symbolic-locs-verified/rocq/SymLocApi.v:211-212`): no theorem names it; its body is
  sl_update_hc (`symbolic-locs-verified/rocq/SymLocsCexp.v:35-36`), so C82 applies by unfolding.
- [C84] api_store_value_hc (`symbolic-locs-verified/rocq/SymLocApi.v:213-215`): sl_store_value_hc_wf and
  sl_store_value_hc_sound (`symbolic-locs-verified/rocq/SymLocsCexp.v:98-100`,
  `symbolic-locs-verified/rocq/SymLocsCexp.v:125-132`), as C65 plus wf_sl_hc_hooks.
- [C85] api_store_indeterminate_hc and api_logic_assign_hc (`symbolic-locs-verified/rocq/SymLocApi.v:216-217`,
  `symbolic-locs-verified/rocq/SymLocApi.v:226-227`): no theorem names them; both are sl_kill_hc
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:73-74`, `symbolic-locs-verified/rocq/SymLocsCexp.v:201-202`),
  covered by sl_kill_hc_sound (`symbolic-locs-verified/rocq/SymLocState.v:422-426`).
- [C86] api_assign_hc (`symbolic-locs-verified/rocq/SymLocApi.v:218-221`): no theorem names it;
  sl_assign_lval_hc with Some lv is that function (`symbolic-locs-verified/rocq/SymLocsCexp.v:93-94`), so the
  statements of C87 cover it by unfolding.
- [C87] api_assign_lval_hc (`symbolic-locs-verified/rocq/SymLocApi.v:222-225`):
  api_assign_lval_hc_value_sound (`symbolic-locs-verified/rocq/SymLocApi.v:387-397`) for olv = Some lv, ov =
  Some v, volatile = false, scalar = true, with the premises of C67 plus wf_sl_hc_hooks;
  sl_assign_lval_hc_invalidate_sound (`symbolic-locs-verified/rocq/SymLocsCexp.v:181-187`) for olv = None, or
  volatile || negb scalar = true, or ov = None, over every st' with agree_outside z_lv and live_same;
  sl_assign_lval_hc_wf (`symbolic-locs-verified/rocq/SymLocsCexp.v:110-114`).
- [C88] api_logic_assign_dispatch_hc (`symbolic-locs-verified/rocq/SymLocApi.v:228-230`):
  api_logic_assign_dispatch_free_hc_sound (`symbolic-locs-verified/rocq/SymLocApi.v:399-403`) covers only
  is_free = true: gamma in api_mem_kill bs st, under the premise that bs is contained in bs' whenever
  free_bases = Some bs'. When free_bases = None the result is sl_top
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:220-222`) and that premise holds for every bs. No theorem names
  the is_free = false branch, which is sl_logic_assign_hc, i.e. sl_kill_hc (line 225). Preservation:
  sl_logic_assign_dispatch_hc_wf (`symbolic-locs-verified/rocq/SymLocsCexp.v:227-229`).
- [C89] api_enter_scope_hc, api_leave_scope_hc and api_free_hc
  (`symbolic-locs-verified/rocq/SymLocApi.v:231-236`): no theorem names them; all three are
  sl_remove_bases_hc (`symbolic-locs-verified/rocq/SymLocsCexp.v:204-211`), covered by
  sl_remove_bases_hc_sound with a base_frame premise (`symbolic-locs-verified/rocq/SymLocState.v:523-527`).
  The cm_kill form of C70 is not restated for them.
- [C90] api_overwrite_hc (`symbolic-locs-verified/rocq/SymLocApi.v:237-238`): no theorem names it; it is
  sl_remove_by_deps_hc (`symbolic-locs-verified/rocq/SymLocsCexp.v:213-214`), covered by
  sl_remove_by_deps_hc_sound (`symbolic-locs-verified/rocq/SymLocState.v:559-563`).
- [C91] api_start_call_hc (`symbolic-locs-verified/rocq/SymLocApi.v:239-241`): sl_start_call_hc_wf and
  sl_start_recursive_call_hc_sound (`symbolic-locs-verified/rocq/SymLocsCexp.v:263-277`), the latter for Some
  D only. For None no theorem names it; the result is sl_update_hc (lines 250-252), covered by C82.
- [C92] api_finalize_call_hc (`symbolic-locs-verified/rocq/SymLocApi.v:242-244`): sl_finalize_call_hc_wf and
  sl_finalize_recursive_call_hc_sound (`symbolic-locs-verified/rocq/SymLocsCexp.v:289-300`) for Some D; for
  None the result is post (`symbolic-locs-verified/rocq/SymLocsCexp.v:258-259`) and no theorem names it.
- [C93] api_filter_hc, api_rebuild_hc and api_reuse_hc (`symbolic-locs-verified/rocq/SymLocApi.v:245-251`):
  sl_filter_hc_bindings and sl_filter_hc_sound (`symbolic-locs-verified/rocq/SymLocDomain.v:767-768`,
  `symbolic-locs-verified/rocq/SymLocDomain.v:788-790`), sl_rebuild_hc_wf and sl_rebuild_hc_sound
  (`symbolic-locs-verified/rocq/SymLocDomain.v:822-823`, `symbolic-locs-verified/rocq/SymLocDomain.v:849-850`),
  sl_reuse_hc_wf and sl_reuse_hc_sound (`symbolic-locs-verified/rocq/SymLocDomain.v:921-923`,
  `symbolic-locs-verified/rocq/SymLocDomain.v:938-944`), as C74 to C76 plus wf_sl_hc_hooks.
- [C94] api_lower_cexp_tagged, api_lower_cexp, api_lower_clval_tagged and api_lower_clval
  (`symbolic-locs-verified/rocq/SymLocApi.v:253-258`): the audited statements are syntactic only:
  lower_clval_is_lval, lower_cexp_bool_cast_rejected, lower_cexp_inexact_float32_rejected,
  lower_coffset_bitfield_rejected, lower_coffset_unaligned_rejected, lower_coffset_preserves_ptr,
  lower_caddr_is_ptr (`symbolic-locs-verified/rocq/SymLocsCexp.v:532-602`). Shape: none on concrete values.
  The input type sl_cexp has no evaluation function in the stage
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:330-345`), so no statement says that a lowered key evaluates
  like the C expression it comes from.
- [C95] api_zone_of_bit_entries (`symbolic-locs-verified/rocq/SymLocApi.v:259-260`):
  zone_of_bit_entries_wf (`symbolic-locs-verified/rocq/SymLocsCexp.v:654-655`) for the exported fold.
  zone_of_bit_entry_sound (`symbolic-locs-verified/rocq/SymLocsCexp.v:671-673`) concerns the helper for one
  base with Some rs and premise 0 <= b: the byte floor(bit / 8) of a bit inside a listed range is in the
  zone. Shape: well-formedness only for the export; nothing for None entries, for b < 0 (z_bottom, line 615)
  or for the fold over several entries.
- [C96] api_state_cmp and api_state_eqb (`symbolic-locs-verified/rocq/SymLocApi.v:261-262`):
  sl_state_cmp_refl and sl_state_eqb_refl (`symbolic-locs-verified/rocq/SymLocsCexp.v:887`,
  `symbolic-locs-verified/rocq/SymLocsCexp.v:903`). Shape: reflexivity only; no antisymmetry, no
  transitivity, and no statement that eqb = true implies equal or equally concretised states.
- [C97] api_state_hash and api_values_sorted (`symbolic-locs-verified/rocq/SymLocApi.v:263-264`): none. The
  comment on sl_state_hash says it is consistent with sl_state_cmp
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:820`); no theorem states it.
- [C98] Statements that assume another component: every _hc statement assumes wf_sl_hc_hooks of hooks that
  an OCaml adapter supplies (`symbolic-locs-verified/rocq/SymLocTypes.v:2261-2262`); every statement on
  values uses gamma_cval and wf_cval of the sibling Cvalue model
  (`symbolic-locs-verified/rocq/SymLocTypes.v:440-441`); the recursion statements take the engine's base
  substitution to be an involution that fixes the bases outside D
  (`symbolic-locs-verified/rocq/SymLocDomain.v:406-409`, `symbolic-locs-verified/rocq/SymLocApi.v:356`).
- [C135] Frama-C-facing compositions (`symbolic-locs-verified/rocq/SymLocApi.v:412-485`, audited at
  `symbolic-locs-verified/rocq/Extract.v:196-200`, extracted at `symbolic-locs-verified/rocq/Extract.v:501-505`
  and `symbolic-locs-verified/rocq/ExtractDiff.v:349-353`): `api_join_hc_fast` and `api_widen_hc_fast`
  short-circuit on a caller-supplied `eq s1 s2` and have `api_join_hc_fast_sound_l`/`_r` and
  `api_widen_hc_fast_sound_l`/`_r` (over-approximation; the `_r` theorems add the premise that `eq a b = true`
  implies equal `sl_values` and `sl_zones`); `api_extract_opt` wraps `sl_extract` for `option sym_expr` with
  `api_extract_opt_sound` (over-approximation when returning `Some v`); `api_expr_fkind` (extracts `TyFloat`
  from `expr_ty`) and `api_zone_top` (`ZTop CvalTypes.BSTop 0`) have no standalone theorem.

## 5. Fidelity to upstream

- [C99] Transcriptions: add_key leaves the state unchanged when the value or the zone cannot be enumerated,
  as upstream does by catching Error_Top (`symbolic-locs-verified/rocq/SymLocState.v:290-306`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:246-250`); kill returns top when the written zone is not
  a ZMap, as fold_overwritten does on Error_Top (`symbolic-locs-verified/rocq/SymLocState.v:403-406`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:337-340`); the killed keys are those indexed in deps
  under a base of the written zone whose own zone intersects it
  (`symbolic-locs-verified/rocq/SymLocState.v:394-401`, `upstream:plugins/eva/src/domains/symbolic_locs.ml:324-336`).
- [C100] Further transcriptions: update removes the key and then adds it
  (`symbolic-locs-verified/rocq/SymLocDomain.v:84-86`, `upstream:plugins/eva/src/domains/symbolic_locs.ml:495-497`);
  store_value kills, then binds lv only when the store is not exact and z_lv does not intersect the address
  zone (`symbolic-locs-verified/rocq/SymLocDomain.v:153-159`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:502-511`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:357-367`); overwrite uses only the deps index
  (`symbolic-locs-verified/rocq/SymLocDomain.v:388-390`, `upstream:plugins/eva/src/domains/symbolic_locs.ml:607-611`);
  is_included checks the value and the zone of every key of the second state
  (`symbolic-locs-verified/rocq/SymLocState.v:1063-1072`, `upstream:plugins/eva/src/domains/symbolic_locs.ml:208-210`,
  `upstream:plugins/eva/src/domains/hcexprs.ml:151-159`); interesting_exp and its helper follow the
  upstream match constructor by constructor (lvalue, cast, unary, non-comparison binary, others false),
  with the two cardinality tests of upstream lines 109 and 119 replaced by the caller's predicates
  imprecise_val and imprecise_loc (`symbolic-locs-verified/rocq/SymLocDomain.v:27-57`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:104-123`).
- [C101] Paraphrases in which an upstream computation becomes a parameter: the cardinal_zero_or_one test of
  store_value becomes the caller's exact flag (`symbolic-locs-verified/rocq/SymLocDomain.v:156`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:506`); the is_volatile query and the is_scalar test
  become the flags volatile and scalar (`symbolic-locs-verified/rocq/SymLocDomain.v:165-175`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:518-534`); the zones from enumerate_valid_bits and
  PreciseDepsOf become the arguments z_lv and z_ind (`upstream:plugins/eva/src/domains/symbolic_locs.ml:357-360`).
- [C102] NegativeWitnesses.v catalogues eight stems (`symbolic-locs-verified/rocq/NegativeWitnesses.v:16-25`):
  memexec_stale_reuse, memexec_merge_crash, free_dangling, recursive_finalize_stale and recursive_start_stale
  with class=bug, leave_scope_syntactic and assign_self_reference with class=precond, and widen_orphan_zone
  with class=cand. The classes are the stage's own labels; the theorem naming scheme (refute_,
  fixed_..._satisfies_spec, companion_) is at lines 6-12.
- [C103] memexec_stale_reuse: reuse_sound_spec (`symbolic-locs-verified/rocq/NegativeWitnesses.v:117-126`) is
  refuted for sl_reuse_upstream (`symbolic-locs-verified/rocq/NegativeWitnesses.v:169-180`), the model of
  D.reuse as the merge of Memory.diff into the rebuilt previous output
  (`symbolic-locs-verified/rocq/SymLocDomain.v:1023-1026`, `upstream:plugins/eva/src/domains/symbolic_locs.ml:583-586`).
  The verified sl_reuse replays only bindings whose zone and value bases lie in B
  (`symbolic-locs-verified/rocq/SymLocDomain.v:873-901`).
- [C104] memexec_merge_crash: reuse_total_spec (`symbolic-locs-verified/rocq/NegativeWitnesses.v:193-202`,
  requiring `exists s, reuse B cur prev = Some s` with soundness of `s` on `st_out`, proved for `sl_reuse` by
  `fixed_memexec_merge_crash_satisfies_spec` via `sl_reuse_sound` at
  `symbolic-locs-verified/rocq/NegativeWitnesses.v:203-210`) is refuted for `sl_reuse_upstream`
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:219-223`) through sl_merge_upstream returning
  None when a key is bound in both states (`symbolic-locs-verified/rocq/SymLocDomain.v:1005-1021`), the model
  of K2V.merge, whose decide function is assert false
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:59-63`, `upstream:plugins/eva/src/domains/symbolic_locs.ml:425-429`).
- [C105] free_dangling: free_sound_spec (`symbolic-locs-verified/rocq/NegativeWitnesses.v:233-236`) is
  refuted for sl_free_upstream, the identity (`symbolic-locs-verified/rocq/NegativeWitnesses.v:242-250`,
  `symbolic-locs-verified/rocq/SymLocDomain.v:384-386`); upstream v_deps marks Allocated bases with "TODO:
  handle free" (`upstream:plugins/eva/src/domains/symbolic_locs.ml:220`). The text of module D
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:432-621`) defines no function named free; what the
  Domain_builder.Complete included at line 450 provides was not read.
- [C106] recursive_finalize_stale and recursive_start_stale: refute_recursive_finalize_stale and
  refute_recursive_start_stale (`symbolic-locs-verified/rocq/NegativeWitnesses.v:345-355`,
  `symbolic-locs-verified/rocq/NegativeWitnesses.v:378-391`) are about sl_finalize_call_upstream, which
  returns post, and sl_start_call_upstream, which uses the syntactic index only
  (`symbolic-locs-verified/rocq/SymLocDomain.v:675-683`, `symbolic-locs-verified/rocq/SymLocDomain.v:716-718`);
  these mirror finalize_call and start_recursive_call (`upstream:plugins/eva/src/domains/symbolic_locs.ml:538-547`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:343-349`).
- [C107] leave_scope_syntactic (precond): refute_leave_scope_syntactic
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:417-428`) is about sl_leave_scope_upstream =
  sl_remove_by_syn (`symbolic-locs-verified/rocq/SymLocDomain.v:364-367`), the model of
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:455-457`. The comment says that the upstream behaviour
  is sound only because the engine re-evaluates the address with the main memory domain
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:401-406`); that assumption is in a comment, not in a
  statement.
- [C108] assign_self_reference (precond): the refuted function sl_store_value_unguarded
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:457-459`, `symbolic-locs-verified/rocq/NegativeWitnesses.v:470-490`)
  lacks the intersection guard; it is defined only in NegativeWitnesses.v and is not extracted. Upstream
  add_lv has the guard (`upstream:plugins/eva/src/domains/symbolic_locs.ml:361-364`), so this entry records
  why the guard is needed, not a behaviour of upstream.
- [C109] widen_orphan_zone (cand): companion_widen_orphan_zone_upstream
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:506-509`) shows the model of Memory.widen leaving a zone
  for a key with no value; the comment says this is not a soundness defect (lines 501-505). The model keeps
  the zones and indexes of the second state (`symbolic-locs-verified/rocq/SymLocDomain.v:1028-1037`), as
  upstream does (`upstream:plugins/eva/src/domains/symbolic_locs.ml:311-314`).
- [C110] The catalogue names the upstream file src/plugins/eva/domains/symbolic_locs.ml
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:2`); at the pinned commit the file is
  plugins/eva/src/domains/symbolic_locs.ml. There the catalogue's ranges begin on Memory.filter (407),
  K2V.merge (59-63), Memory.merge (425), v_deps (215-220), remove_variables (343-349),
  start_recursive_call and start_call (538-545), leave_scope (455-457), add_lv (357), Memory.widen
  (311-314), finalize_call (547) and D.reuse (583)
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:407-411`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:425-429`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:583-600`). The ranges 425-432 and 583-605 extend
  past the end of the function they start on (`upstream:plugins/eva/src/domains/symbolic_locs.ml:430-432`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:602-605`).
- [C111] Candidate (enter_scope): upstream D.enter_scope returns the state unchanged
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:454`); sl_enter_scope removes every key gathered for the
  entering bases (`symbolic-locs-verified/rocq/SymLocDomain.v:334-336`). No witness stem covers enter_scope
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:18-25`).
- [C112] Candidate (volatile keys): sl_add_key_hc never stores a key with expr_is_volatile = true
  (`symbolic-locs-verified/rocq/SymLocState.v:296`), which also filters update entries
  (`symbolic-locs-verified/rocq/SymLocDomain.v:85-86`); upstream add_key has no volatility test
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:246-250`), and its only volatility test is on the
  assigned lvalue (`upstream:plugins/eva/src/domains/symbolic_locs.ml:529`).
- [C113] Candidate (scalar flag): sl_assign takes the indeterminate path when scalar is false whether ov is a
  value or a copy (`symbolic-locs-verified/rocq/SymLocDomain.v:170`); upstream tests is_scalar only for Copy
  and calls store_value directly for Assign (`upstream:plugins/eva/src/domains/symbolic_locs.ml:518-524`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:532-534`). The two agree when the caller passes scalar =
  true for Assign.
- [C114] Candidate (join): sl_combine_hc intersects the value map and the zone map separately; it removes
  the value binding of a key whose joined value is CVTop and, independently, the zone binding of a key
  whose joined zone is ZTop (`symbolic-locs-verified/rocq/SymLocState.v:646-671`), so a key may keep a zone
  with no value; the comment of NegativeWitnesses.v says the verified sl_widen prunes both maps
  (`symbolic-locs-verified/rocq/NegativeWitnesses.v:504-505`). It unions the indexes of the original inputs
  (`symbolic-locs-verified/rocq/SymLocState.v:672-677`); upstream keeps the V.join result whatever it is
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:29-36`) and unions the indexes after removing the keys
  present in only one input (`upstream:plugins/eva/src/domains/symbolic_locs.ml:301-308`). Upstream also
  returns m1 when values and zones are equal (line 299), a test `sl_join_hc` does not make; the Frama-C-facing
  wrapper `api_join_hc_fast` adds a caller-supplied equality shortcut
  (`symbolic-locs-verified/rocq/SymLocApi.v:412-414`).
- [C115] Candidate (widening hints): sl_widen and its upstream model both pass the caller's sc and hints to
  cv_widen (`symbolic-locs-verified/rocq/SymLocState.v:1004-1006`,
  `symbolic-locs-verified/rocq/SymLocDomain.v:1030-1034`); upstream Memory.widen ignores its _wh argument and
  K2V.widen calls V.widen v1 v2 without the optional ?size and ?hint
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:38-43`, `upstream:plugins/eva/src/domains/symbolic_locs.ml:311`,
  `upstream:src/kernel/services/abstract_interp/addresses.mli:59`); Cvalue.V also includes
  Offsetmap_lattice_with_isotropy.S (`upstream:src/kernel/services/abstract_interp/cvalue.mli:33-35`), which
  was not read, so the widen signature is taken from Addresses only. sl_widen also joins the zones where
  upstream keeps those of m2 (`symbolic-locs-verified/rocq/SymLocState.v:1002-1006`). The upstream model
  sl_widen_upstream does not reproduce the early return of m1 when values and zones are equal
  (`symbolic-locs-verified/rocq/SymLocDomain.v:1030-1037`,
  `upstream:plugins/eva/src/domains/symbolic_locs.ml:312-313`), while the Frama-C-facing wrapper
  `api_widen_hc_fast` adds a caller-supplied equality shortcut on the verified side
  (`symbolic-locs-verified/rocq/SymLocApi.v:416-418`).
- [C116] Candidate (indexed bases): upstream indexes syntactically only non-global variables
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:125-132`) and, for values, only non-global Var and
  Allocated bases, not Null, Absolute or CLogic_Var (`upstream:plugins/eva/src/domains/symbolic_locs.ml:214-226`);
  Rocq key_vars lists every ELVar id and aval_base_list every base of the CVMap
  (`symbolic-locs-verified/rocq/SymLocTypes.v:823-841`), including base 0 that api_aval_ints uses for
  integers (`symbolic-locs-verified/rocq/SymLocApi.v:99`); upstream Cvalue.V holds integers under the NULL
  base (`upstream:src/kernel/services/abstract_interp/cvalue.mli:23-26`), which v_deps does not index. A
  remove_bases list holding a global base or base 0 removes more keys than upstream would.
- [C117] Candidate (rebuild): sl_rebuild skips a value key that has no zone
  (`symbolic-locs-verified/rocq/SymLocDomain.v:804-814`), where upstream rebuild aborts the analysis
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:254-265`); under wf_bindings every value key has a zone
  (`symbolic-locs-verified/rocq/SymLocDomain.v:729-731`), so the two differ only on ill-formed input.
- [C118] Candidate (reuse precision): sl_reuse replays a binding of the previous output only when every base
  of its zone and of its value is in B (`symbolic-locs-verified/rocq/SymLocDomain.v:875-879`,
  `symbolic-locs-verified/rocq/SymLocDomain.v:889-890`); an integer value built as by api_aval_ints has base 0
  (`symbolic-locs-verified/rocq/SymLocApi.v:99`), so it is replayed only when 0 is in B. Upstream reuse merges
  every binding of the rebuilt previous output (`upstream:plugins/eva/src/domains/symbolic_locs.ml:583-586`).
- [C119] Candidate (order and hash): sym_expr_cmp orders different constructors by a tag in which ELVar and
  ELMem come after the two constant constructors and before the others
  (`symbolic-locs-verified/rocq/SymLocTypes.v:155-187`); upstream HCE compare puts every LV before every E
  (`upstream:plugins/eva/src/domains/hcexprs.ml:41-45`). sl_state_cmp compares the trees as lists in hash
  order (`symbolic-locs-verified/rocq/SymLocsCexp.v:810-815`) and its comment calls this a match of
  Memory.compare (lines 807-809), which compares K2V then K2Z
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:182-184`); the fields compared match, the order
  relation is another one. sl_state_hash mixes only the key hashes of sl_values
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:821-824`); upstream hashes K2V.hash and K2Z.hash
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:193`).
- [C120] Candidate (logic_assign with Frees): upstream logic_assign kills the location whatever the assigns
  clause (`upstream:plugins/eva/src/domains/symbolic_locs.ml:618-620`); sl_logic_assign_dispatch_hc returns
  sl_top or removes the freed bases when is_free is set (`symbolic-locs-verified/rocq/SymLocsCexp.v:216-225`).
  Its comment describes a Frees dispatch moved into Rocq (lines 216-217); no function of upstream
  symbolic_locs.ml returns top or removes bases for a Frees clause.
- [C121] Candidate (zone sources): sl_store_value uses the one argument z_lv as the killed zone and,
  joined with z_ind, as the zone of the new binding (`symbolic-locs-verified/rocq/SymLocDomain.v:153-159`);
  upstream kills with the store's location (`upstream:plugins/eva/src/domains/symbolic_locs.ml:503-505`)
  and recomputes the lvalue's zone from the valuation's get_locs in add_lv, then joins it with the
  indirect zone (`upstream:plugins/eva/src/domains/symbolic_locs.ml:358-367`). The two coincide when the
  caller passes for z_lv the zone of the store's location and the valuation agrees with it.
- [C122] Candidate (float eliminator): Extract.v (and identically ExtractDiff.v) realises
  BinarySingleNaN.binary_float as the OCaml float type with its eliminator replaced by a function that always
  returns Float_shim.f_nan (`symbolic-locs-verified/rocq/Extract.v:398-403`,
  `symbolic-locs-verified/rocq/ExtractDiff.v:156-161`); an extracted pattern match on a binary_float would not
  compute its Rocq definition. Whether the extracted code of this stage reaches such a match was not checked.

## 6. Limits of what is proved

- [C123] entry_sound, that is key_valid for each update entry including that its zone is a footprint of its
  key (`symbolic-locs-verified/rocq/SymLocDomain.v:81-82`), is a premise of every update, assume, assign and
  start_call soundness statement (`symbolic-locs-verified/rocq/SymLocApi.v:327-329`), and no extracted operation
  establishes it. expr_zone_footprint and indirect_zone_addr_footprint show that the syntactic zones are
  footprints under loc_sound (`symbolic-locs-verified/rocq/SymLocTypes.v:792-805`), and loc_sound is itself a
  premise on the location oracle (`symbolic-locs-verified/rocq/SymLocTypes.v:735-741`).
- [C124] The caller must establish the store premises gamma_zone z_lv b p, addr_footprint z_ind lv st,
  gamma_aval v c and nd st c (`symbolic-locs-verified/rocq/SymLocApi.v:336-339`): that z_lv covers the
  written cell, that z_ind covers what the address of lv reads, and that the stored value is in v and not
  dangling.
- [C125] The concrete memory has no access width: ELMem reads one cell whatever its scalar type
  (`symbolic-locs-verified/rocq/SymLocTypes.v:541-545`) and a write changes one cell
  (`symbolic-locs-verified/rocq/SymLocTypes.v:527-530`). The statements therefore do not distinguish a zone
  that covers the first byte of a multi-byte access from one that covers all its bytes, and do not model a
  write that overlaps part of a key's bytes; zone_of_bit_entry_sound speaks of one bit's byte at a time
  (`symbolic-locs-verified/rocq/SymLocsCexp.v:671-673`).
- [C126] Integer evaluation in the model wraps (`symbolic-locs-verified/rocq/SymLocTypes.v:443-453`), so
  key_valid of an arithmetic key says nothing of signed overflow or other alarms. Upstream extract returns
  Alarmset.none when the key is found, on the ground that the alarms were emitted when the key was evaluated
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:551-564`); api_extract_sound states value membership
  only (`symbolic-locs-verified/rocq/SymLocApi.v:284-287`).
- [C127] Upstream binds a key in update only for a value that is initialized and not escaping
  (`upstream:plugins/eva/src/domains/symbolic_locs.ml:484-486`); cmem has no such notion besides the
  liveness of a pointed base (`symbolic-locs-verified/rocq/SymLocTypes.v:598-604`), so filtering such values
  is left to the caller.
- [C128] For recursion the caller must pass in rec_bases the substituted and withdrawn bases together with
  their shadow copies (`symbolic-locs-verified/rocq/SymLocDomain.v:632-635`); the renaming premises
  (`symbolic-locs-verified/rocq/SymLocApi.v:354-366`) are the stage's model of Frama-C's substitution and are
  not derived from the engine.
- [C129] For reuse the caller must pass a B such that the new output agrees with the new input outside B and
  with the cached output on B (base_frame and bases_agree, `symbolic-locs-verified/rocq/SymLocApi.v:369-373`);
  the previous output need only satisfy wf_bindings, as a filter result does.
- [C130] Extraction realisations (`Extract.v`, identical in `ExtractDiff.v`,
  `symbolic-locs-verified/rocq/ExtractDiff.v:28-217`): positive, Z and N become Zarith_shim.z, and nat and
  comparison become the OCaml int (`symbolic-locs-verified/rocq/Extract.v:270-290`); Z.div and Z.modulo are
  realised by z_fdiv and z_fmod, Z.quot and Z.rem by z_quot and z_rem
  (`symbolic-locs-verified/rocq/Extract.v:306-309`); Pos.sub and N.sub are realised as subtraction truncated
  with max 1 and max 0 (`symbolic-locs-verified/rocq/Extract.v:341`,
  `symbolic-locs-verified/rocq/Extract.v:360`); float primitives map to Float_shim and the bit-pattern
  conversions to Int32 and Int64 code (`symbolic-locs-verified/rocq/Extract.v:416-459`). These realisations
  are outside the Rocq statements; api_sym_expr_cmp and api_state_cmp return an OCaml int through the
  comparison realisation.
- [C131] Extract.v states that each audited theorem is closed or uses the four standard Stdlib.Reals axioms,
  with the CompCert Events parameters allowed in SymLocCompCertBridge.v only
  (`symbolic-locs-verified/rocq/Extract.v:13-19`); it lists 227 theorems
  (`symbolic-locs-verified/rocq/Extract.v:22-261`).
- [C132] Absent statements a reader might expect: that join and widen are upper bounds for is_included; that
  is_included is complete; that extract returns Some for a key bound in a well-formed state; that iterated
  widening terminates; that state_cmp is a total order consistent with state_hash; that lowering preserves
  evaluation (C94). None of these is among the audited names
  (`symbolic-locs-verified/rocq/Extract.v:45-200`).
- [C133] The differential harness's checks of the upstream OCaml lattice cover only top and empty, which its
  report gives as the only states buildable without running an analysis
  (`symbolic-locs-verified/diff/diff_report.json:1`).
- [C134] The bridge's assignment theorem has premises absent from api_assign_value_sound: the cast from the
  right-hand side's type is the identity, the load of the stored chunk returns the value unchanged, and
  the kept keys and the written lvalue are disjoint from the size_chunk bytes written
  (`symbolic-locs-verified/rocq/SymLocCompCertBridge.v:922-937`); these premises concern Clight states, not
  the extracted operations.
