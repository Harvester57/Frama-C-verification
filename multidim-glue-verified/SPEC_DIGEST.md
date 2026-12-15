# Specification digest: `multidim-glue-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/multidim-glue-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `multidim-glue-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage's comments name what it mirrors: `Make_Generic_Memory` of cell_memory.ml for CellMemory,
  `Make_Generic_Domain` of cell_memory.ml and multidim.ml for MultidimDomain, cell_location.ml and
  `Abstract_offset.add_index` for CellLocation, and cell_oracle.ml with `Bound.linearity` and
  `Bound.of_exp` of segmentation.ml for BoundExp
  (`multidim-glue-verified/rocq/CellMemory.v:17-18`, `multidim-glue-verified/rocq/MultidimDomain.v:14-18`,
  `multidim-glue-verified/rocq/CellLocation.v:12-14`, `multidim-glue-verified/rocq/BoundExp.v:13-15`).
- [C2] Those comments give the directory `src/plugins/eva/domains/multidim/`; at commit 9cc2d11 the files
  are under `plugins/eva/src/domains/multidim/` (`Make_Generic_Memory` is at line 120 of cell_memory.ml
  there), and the upstream citations of that directory below use that path
  (`multidim-glue-verified/rocq/CellMemory.v:18`, `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:120`).
- [C3] At this commit multidim.ml defines an index type and its arithmetic, named
  `Multidim.SimplerIndex`, ending with `of_exp` and `of_offset`; it holds no domain transfer function. The
  transfer functions that MultidimDomain models (`assign`, `assume`, `start_call`, `finalize_call`,
  `enter_scope`, `leave_scope`, `interpret_acsl_extension`, `reuse`) are in `Make_Generic_Domain` of
  cell_memory.ml (`upstream:plugins/eva/src/domains/multidim/multidim.ml:9`,
  `upstream:plugins/eva/src/domains/multidim/multidim.ml:75`,
  `upstream:plugins/eva/src/domains/multidim/multidim.ml:191-218`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:470`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:615-672`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:715-780`).
- [C4] The abstract state is the record `cm_state` with fields `cm_map : ptree cm_entry` and
  `cm_tracked : option pset`, where `cm_entry := mem * pset`; its comment says cm_map maps each base to
  (memory, referers) and cm_tracked is None (track all) or Some set. Upstream's state is the pair of
  `MemoryMap` (an Hptmap from `Base.t` to `BaseModel.t * Referers.t`) and `Tracking.t option`
  (`multidim-glue-verified/rocq/CellMemory.v:749`, `multidim-glue-verified/rocq/CellMemory.v:781-787`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:137-147`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:154-155`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:174-176`).
- [C5] Bases and variables share one integer key space: the referer set of variable x is the second
  component of the entry of base x (`cm_find_refs_set`), as upstream reads the referers of
  `Base.of_varinfo dst`. The Rocq `base_id` carries no base kind, while upstream distinguishes `Var`,
  `Null`, `Absolute`, `CLogic_Var` and `Allocated` (`multidim-glue-verified/rocq/CellMemory.v:809-813`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:253`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:203-210`).
- [C6] A key absent from `cm_map` reads as `(tm_top, ps_empty)`, as upstream `find_or_top` returns
  `Map_value.top = (BaseModel.top, Referers.empty)`; `cm_put_entry_hc` removes a key whose memory is top
  and whose referer set is empty, as upstream `MemoryMap.add` removes a top value
  (`multidim-glue-verified/rocq/CellMemory.v:800-804`, `multidim-glue-verified/rocq/CellMemory.v:960-966`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:145-146`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:164-171`).
- [C7] The per-base memory type `mem`, the bound type `mbound`, offsets `aoffset`, the concretisations
  `gamma` and `gamma_off`, `oracle_sound`, `env_incr`, `eval_bound` and the `tm_*` operations come from
  the sibling theory MultidimVerified, imported at the cited lines; this digest did not read their
  definitions. The `mem` constructors visible in this stage are MRaw, MScalar, MStruct, MDisj, MUnion and
  MArray, and the `mbound` constructors are BConst and BVar
  (`multidim-glue-verified/rocq/CellMemory.v:3-4`, `multidim-glue-verified/rocq/CellMemory.v:34-52`).
- [C8] A location `cloc` is a list of `(base_id * option aoffset)`, None standing for `Top`; upstream
  `Cell_location.t` is a `Base.Map` to `Offset.t or_top`, so a cloc may list a base twice while the
  upstream map cannot (`multidim-glue-verified/rocq/CellLocation.v:114-115`,
  `upstream:plugins/eva/src/domains/multidim/cell_location.ml:13-21`).
- [C9] Index expressions are the 10-constructor type `bexp` over integer kinds `ityp` (IUnbounded,
  ISigned bits, IUnsigned bits) instead of `Eva_ast.exp`. A stage bound is a constant or a variable plus a
  constant (BConst, BVar x c), while upstream `Bound.t` is `Const`, `Exp of exp * Z` (any expression plus
  a constant) or `Ptroffset` (`multidim-glue-verified/rocq/BoundExp.v:30-33`,
  `multidim-glue-verified/rocq/BoundExp.v:58-68`, `multidim-glue-verified/rocq/CellMemory.v:34-38`,
  `upstream:plugins/eva/src/domains/multidim/segmentation.ml:92-95`).
- [C10] Hash-consing is replaced by `cm_hc`, a record of eight hooks (intern and fast_eq for maps,
  referer sets, memories and entries). Most writing operations of CellMemory and MultidimDomain have an
  `_hc` form and a plain form that passes `cm_hc_id`, whose interns are identities and whose fast_eq
  hooks answer false; `cm_filter_ps_hc`, `cm_overwrite_ps_hc` and the cexp transfers are exported in
  `_hc` form only, and the reads (`cm_get`, `cm_extract`, `cm_find_*`) take no hooks
  (`multidim-glue-verified/rocq/MultidimGlueApi.v:87-90`, `multidim-glue-verified/rocq/MultidimGlueApi.v:109-110`,
  `multidim-glue-verified/rocq/MultidimGlueApi.v:157-158`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:255-258`). Upstream
  persistent caches and the `MultidimFastImprecise` choice between `fast_join` and `precise_join` have
  no counterpart: `cm_join_hc` always takes a bioracle (`multidim-glue-verified/rocq/CellMemory.v:751-766`,
  `multidim-glue-verified/rocq/CellMemory.v:2911-2924`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:187-188`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:426-432`).
- [C11] The memory-model configuration (upstream slice limit and disjunctive invariants) is an opaque
  `cfg` built by the sibling `api_mk_cfg`, and widening hints are a caller function
  `base_id -> list Z` instead of `Widen.getWidenHints kf stmt`
  (`multidim-glue-verified/rocq/Extract.v:362`, `multidim-glue-verified/rocq/CellMemory.v:2926-2927`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:123-128`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:434-436`).
- [C12] MultidimGlueCexp lowers a raw offset syntax `md_raw_offset` whose volatility flags, array flags,
  index `bexp` and optional Cvalue interval are supplied by the caller; its header says this logic was
  moved out of `verified_multidim.ml`, a file this digest did not read
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:1-9`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:64-70`).

## 2. Concretisation

- [C13] `gamma_cm e st cs` holds when, for every base b, `gamma e (cm_find_mem st b) (cs b)`, with
  `cstore := base_id -> ctree`; the relation is base-wise and goes through the sibling `gamma` on each
  base's memory (`multidim-glue-verified/rocq/CellMemory.v:838-842`).
- [C14] The referer sets and `cm_tracked` do not occur in `gamma_cm`; besides `wf_cm_state`, which
  requires them to be well-formed sets, they are constrained by `ref_inv` and `tracked_top_inv`
  (`multidim-glue-verified/rocq/CellMemory.v:789-792`, `multidim-glue-verified/rocq/CellMemory.v:841-847`,
  `multidim-glue-verified/rocq/CellMemory.v:1795-1796`).
- [C15] Top: `cm_top := mk_cm_state pt_empty None`, and `cm_top_sound` states `gamma_cm e cm_top cs`
  for every e and cs, through `tm_top_sound` on the missing-key default
  (`multidim-glue-verified/rocq/CellMemory.v:794`, `multidim-glue-verified/rocq/CellMemory.v:863-864`).
- [C16] Bottom: cm_state has no bottom element and no statement says that a `gamma_cm` is empty. The
  operations that can fail return `option cm_state` (`cm_reinforce_hc`, `dom_assume_hc`,
  `md_cexp_assume_step_hc`), and no theorem relates a None result to concrete values; the harness domain
  keeps the input state when `api_glue_dom_assume` returns None
  (`multidim-glue-verified/rocq/CellMemory.v:1710-1712`, `multidim-glue-verified/rocq/MultidimDomain.v:83-90`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:255-258`, `multidim-glue-verified/diff/diff_probe.ml:385-387`).
- [C17] `gamma_cm` does not relate the environment e to the store cs: the value of variable x in e is
  not tied to `cs x`. Symbolic bounds are read through e, for example `eval_bound e (BVar x c)` in the
  conclusion of `guard_no_wrap_sound` (`multidim-glue-verified/rocq/CellMemory.v:841-842`,
  `multidim-glue-verified/rocq/BoundExp.v:530-534`).
- [C18] `gamma_cloc e loc b p` holds when some `(b, ooff)` is in loc and either ooff is None, a branch
  that holds of every path p, or `gamma_off e off p` (`multidim-glue-verified/rocq/CellLocation.v:158-166`).
- [C19] `be_eval`: BEConst c is c and BEVar x is `e x`; BENeg, BEAdd, BESub and BECast apply `ityp_eval`,
  which leaves ISigned and IUnbounded values unchanged and reduces IUnsigned values modulo `2 ^ bits`
  only when bits > 0. Signed overflow and conversion to a narrower signed type are the identity in the
  model (`multidim-glue-verified/rocq/BoundExp.v:35-42`, `multidim-glue-verified/rocq/BoundExp.v:81-92`).
- [C20] `BEAddrOf b idxs` and `BEStartOf b idxs` evaluate to b plus the sum of the evaluated indices,
  with no scaling by element size; `BEAddrDiff` evaluates to the difference of the two index sums;
  `BEOther vs` evaluates to 0 in every environment, so statements about BEOther describe the constant 0
  (`multidim-glue-verified/rocq/BoundExp.v:77-94`).
- [C21] `path_in_bounds t p` requires `0 <= i` and, for a known length n, `i < n` on each `PIdx i` step
  into a `TArr`; it is True for the empty path, for a non-index step and for an index step into a
  non-array type, and an unknown length (None) gives no upper bound
  (`multidim-glue-verified/rocq/CellLocation.v:24-34`).
- [C22] `co_eval_exp` returns a singleton interval for a constant and for an operation whose operands
  project to singletons, `o x` for a variable, and `IvalSpec.top` otherwise, including for BEAddrOf,
  BEStartOf, BEAddrDiff and BEOther (`multidim-glue-verified/rocq/BoundExp.v:415-416`,
  `multidim-glue-verified/rocq/BoundExp.v:451-476`).

## 3. Well-formedness

- [C23] `wf_cm_state st` has three clauses: `wf_ptree (cm_map st)`; every referer set stored in the map
  is `wf_pset`; `cm_tracked` is None or a `wf_pset`. It says nothing about the memories
  (`multidim-glue-verified/rocq/CellMemory.v:789-792`).
- [C24] `ref_inv st`: for every base b and variable x, if x is in `mem_vars (cm_find_mem st b)` then b is
  in the referer set of x. It is one-directional (a referer set may list bases that no longer mention x).
  `mem_vars` collects the variables of BVar bounds in array starts and segment bounds, recursively
  (`multidim-glue-verified/rocq/CellMemory.v:34-52`, `multidim-glue-verified/rocq/CellMemory.v:844-847`).
- [C25] `tracked_top_inv st`: every base not covered by `cm_tracked st` has memory `tm_top`. Since
  `cm_covers_base None b = true`, it holds of every state whose cm_tracked is None
  (`multidim-glue-verified/rocq/CellMemory.v:815-819`, `multidim-glue-verified/rocq/CellMemory.v:1794-1796`).
- [C26] `cm_hc_spec hc` requires every intern hook to be the identity and every fast_eq hook to imply
  equality (equal `pt_find` on all keys for maps and sets); `cm_hc_id` satisfies it, every theorem
  about an `_hc` operation has it as a premise except `md_cexp_finalize_call_hc_wf`, whose operation
  takes no hooks, and nothing checks that hooks passed to `api_glue_mk_cm_hc` satisfy it
  (`multidim-glue-verified/rocq/CellMemory.v:768-779`, `multidim-glue-verified/rocq/MultidimGlueApi.v:71-80`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:310-311`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:329-330`).
- [C27] Preservation of wf_cm_state is audited for the `_hc` forms only (plus `cm_top_wf`): write_base,
  update_var_references, update_references, write, write_opt (Some result), set, replace, erase,
  reinforce (Some result), segmentation_hint, remove, set_tracking, filter_ps, join, widen, narrow,
  overwrite_ps and overwrite_sound_op (`multidim-glue-verified/rocq/Extract.v:43`,
  `multidim-glue-verified/rocq/Extract.v:46`, `multidim-glue-verified/rocq/Extract.v:49`,
  `multidim-glue-verified/rocq/Extract.v:54`, `multidim-glue-verified/rocq/Extract.v:57`,
  `multidim-glue-verified/rocq/Extract.v:60`, `multidim-glue-verified/rocq/Extract.v:63-67`,
  `multidim-glue-verified/rocq/Extract.v:82`, `multidim-glue-verified/rocq/Extract.v:85`,
  `multidim-glue-verified/rocq/Extract.v:92`, `multidim-glue-verified/rocq/Extract.v:97-98`,
  `multidim-glue-verified/rocq/Extract.v:111`, `multidim-glue-verified/rocq/Extract.v:116-117`).
- [C28] Preservation of ref_inv is audited for both forms of write_base, update_var_references,
  update_references, write, write_opt, set, replace, erase, reinforce (Some result), segmentation_hint,
  remove, set_tracking, join, widen, narrow and overwrite_sound_op, and for the `_hc` form of filter_ps
  and overwrite_ps; each takes wf_cm_state and ref_inv of the input
  (`multidim-glue-verified/rocq/Extract.v:47-48`, `multidim-glue-verified/rocq/Extract.v:50-51`,
  `multidim-glue-verified/rocq/Extract.v:55-56`, `multidim-glue-verified/rocq/Extract.v:58-59`,
  `multidim-glue-verified/rocq/Extract.v:61-62`, `multidim-glue-verified/rocq/Extract.v:68-77`,
  `multidim-glue-verified/rocq/Extract.v:83-84`, `multidim-glue-verified/rocq/Extract.v:86-87`,
  `multidim-glue-verified/rocq/Extract.v:93`, `multidim-glue-verified/rocq/Extract.v:99-102`,
  `multidim-glue-verified/rocq/Extract.v:112-113`, `multidim-glue-verified/rocq/Extract.v:118-120`).
- [C29] `cm_overwrite_ps_hc_ref_inv` needs ref_inv of on_st only, not of by_st: the installed memories
  are written through `cm_write_base_hc`, which registers the variables of the memory it writes
  (`multidim-glue-verified/rocq/CellMemory.v:1158-1171`, `multidim-glue-verified/rocq/CellMemory.v:3328-3330`,
  `multidim-glue-verified/rocq/CellMemory.v:3366-3368`).
- [C30] `tracked_top_inv` is established only by `cm_set_tracking_hc_tracked_top` and
  `cm_set_tracking_tracked_top`, which need cm_hc_spec and wf of the input but no tracked_top_inv. The
  lemma `cm_write_base_hc_tracked_top` is not named in Extract.v, and no theorem states that join, widen,
  narrow, overwrite, filter, remove or the dom_* operations preserve tracked_top_inv
  (`multidim-glue-verified/rocq/CellMemory.v:1798-1802`, `multidim-glue-verified/rocq/CellMemory.v:2119-2141`,
  `multidim-glue-verified/rocq/Extract.v:88-89`).
- [C31] Every dom_* operation has audited `_hc_wf`, `_hc_ref_inv` and plain `_ref_inv` theorems. In the
  cexp layer, assume_step, assign and start_call have `_hc_wf` and `_hc_ref_inv`; finalize_call,
  logic_assign and init_var have only a wf theorem; init_var_type has none
  (`multidim-glue-verified/rocq/Extract.v:126-156`, `multidim-glue-verified/rocq/Extract.v:168-176`).
- [C32] The join, widen and narrow wf and ref_inv theorems require wf (and for ref_inv, ref_inv) of both
  operands; `dom_memexec_reuse_hc_wf` requires wf of by_st as well as on_st; `cm_filter_ps_hc_wf`
  requires `wf_pset keep` (`multidim-glue-verified/rocq/CellMemory.v:3059-3072`,
  `multidim-glue-verified/rocq/CellMemory.v:3284-3287`, `multidim-glue-verified/rocq/CellMemory.v:2187-2189`,
  `multidim-glue-verified/rocq/MultidimDomain.v:335-337`).

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness.

- [C33] `MultidimApi.api_mk_cfg`, `api_mv_top`, `api_mv_of_int`, `api_mv_of_itv`, `api_mv_of_bit`,
  `api_mv_to_bit`, `api_mv_to_integer`, `api_mv_is_initialized`, `api_mv_join`, `api_mv_narrow`: defined
  in the sibling MultidimVerified; no Print Assumptions command of this stage names a statement about
  them. Shape here: none (`multidim-glue-verified/rocq/Extract.v:6-7`,
  `multidim-glue-verified/rocq/Extract.v:362-371`, `multidim-glue-verified/rocq/Extract.v:21-208`).
- [C34] `api_glue_ityp_eval` (`ityp_eval`) and `api_glue_be_eval` (`be_eval`): no statement; they are
  the semantics the other statements are written against. Shape: none
  (`multidim-glue-verified/rocq/MultidimGlueApi.v:31-32`).
- [C35] `api_glue_be_vars`: `be_vars_sound`: if e' and e agree on `be_vars ex` then
  `be_eval e' ex = be_eval e ex`. Shape: exact equation; no further premise
  (`multidim-glue-verified/rocq/BoundExp.v:164-166`, `multidim-glue-verified/rocq/Extract.v:22`).
- [C36] `api_glue_be_linearity`: `be_linearity_sound`: `env_incr e e' x (Some d)` and
  `be_linearity x ex = Some k` imply `be_eval e' ex = be_eval e ex + k * d`. Shape: exact equation;
  premise env_incr; a None answer carries no statement (`multidim-glue-verified/rocq/BoundExp.v:325-328`,
  `multidim-glue-verified/rocq/Extract.v:23`).
- [C37] `api_glue_co_eval_exp`: `co_eval_exp_sound`: `oracle_sound o e` implies
  `IvalSpec.gamma (co_eval_exp o ex) (be_eval e ex)`. Shape: over-approximation. `co_eval_exp_total`
  states `co_eval_exp_opt o ex <> None` for `co_eval_exp_opt := Some (co_eval_exp o ex)` and is proved
  by `discriminate`, so it records only that the Rocq function is total
  (`multidim-glue-verified/rocq/BoundExp.v:478-479`, `multidim-glue-verified/rocq/BoundExp.v:512-517`,
  `multidim-glue-verified/rocq/Extract.v:24-25`).
- [C38] `api_glue_guard_no_wrap`: `guard_no_wrap_sound`: under oracle_sound, a true guard implies
  `0 < bits`, `0 <= e x + c < 2 ^ bits` and `eval_bound e (BVar x c) = c_unsigned bits (e x + c)`.
  Shape: exact consequences of a true answer; nothing for false
  (`multidim-glue-verified/rocq/BoundExp.v:523-534`, `multidim-glue-verified/rocq/Extract.v:26`).
- [C39] `api_glue_bound_of_exp_guarded`: `bound_of_exp_guarded_sound`: under oracle_sound, `Some bd`
  implies `eval_bound e bd = be_eval e ex`. Shape: exact equation; None carries no statement
  (`multidim-glue-verified/rocq/BoundExp.v:590-593`, `multidim-glue-verified/rocq/Extract.v:27`).
- [C40] `api_glue_incr_of_exp_guarded`: `incr_of_exp_guarded_sound`: `oracle_sound o e`,
  `e' y = e y` for y <> dst, `e' dst = be_eval e ex` and `Some d` imply `env_incr e e' dst (Some d)`.
  Shape: exact; it produces the env_incr premise of other statements
  (`multidim-glue-verified/rocq/BoundExp.v:654-659`, `multidim-glue-verified/rocq/Extract.v:28`).
- [C41] `api_glue_ao_in_bounds`: `ao_in_bounds_sound`: under oracle_sound, `ao_in_bounds o t off = true`
  and `gamma_off e off p` imply `path_in_bounds t p`. Shape: over-approximation (a property of every
  concretised path), as weak as path_in_bounds (C21) (`multidim-glue-verified/rocq/CellLocation.v:62-66`,
  `multidim-glue-verified/rocq/Extract.v:31`).
- [C42] `api_glue_add_index_checked`: `add_index_checked_sound` (every path of the result satisfies
  `path_in_bounds ty`) and `add_index_checked_gamma` (`gamma_off e base p` implies
  `gamma_off e o' (path_add_index base (eval_bound e d) p)`), both under oracle_sound. Shape:
  over-approximation (`multidim-glue-verified/rocq/CellLocation.v:86-90`,
  `multidim-glue-verified/rocq/CellLocation.v:98-102`, `multidim-glue-verified/rocq/Extract.v:32-33`).
- [C43] `api_glue_cloc_empty`, `api_glue_cloc_singleton`, `api_glue_cloc_to_singleton`,
  `api_glue_cloc_to_singleton_var`, `api_glue_cloc_of_lval_var`, `api_glue_cloc_of_lval_mem`: no
  statement. Shape: none. `cloc_of_lval_mem` maps a base of unknown type, or whose offset translation
  fails, to `(b, None)` (`multidim-glue-verified/rocq/CellLocation.v:117-149`,
  `multidim-glue-verified/rocq/CellLocation.v:244-259`).
- [C44] `api_glue_cloc_of_var`: `cloc_of_var_sound`: `gamma_cloc e (cloc_of_var b ty) b []`. Shape: one
  membership fact (the empty path at b is represented); nothing about other paths
  (`multidim-glue-verified/rocq/CellLocation.v:168-169`, `multidim-glue-verified/rocq/Extract.v:34`).
- [C45] `api_glue_cloc_bases`: `cloc_bases_sound`: `gamma_cloc e loc b p` implies
  `In b (cloc_bases loc)`. Shape: over-approximation of the bases
  (`multidim-glue-verified/rocq/CellLocation.v:175-176`, `multidim-glue-verified/rocq/Extract.v:35`).
- [C46] `api_glue_cloc_is_singleton`: `cloc_is_singleton_sound`: under oracle_sound, a true answer
  implies that any two concretisations `(b1, p1)` and `(b2, p2)` are equal. Shape: uniqueness; the
  is_weak argument does not appear in the conclusion (`multidim-glue-verified/rocq/CellLocation.v:182-187`,
  `multidim-glue-verified/rocq/Extract.v:36`).
- [C47] `api_glue_cloc_references`: `cloc_references_sound`: if e' and e agree on
  `cloc_references loc`, `gamma_cloc e loc b p` implies `gamma_cloc e' loc b p`. Shape: transfer of the
  concretisation between environments (`multidim-glue-verified/rocq/CellLocation.v:199-202`,
  `multidim-glue-verified/rocq/Extract.v:37`).
- [C48] `api_glue_cloc_append_offset_checked`: `cloc_append_offset_checked_in_bounds`: under
  oracle_sound, `Some o'`, `idx <> None` and `gamma_off e o' p` imply
  `exists p1 p2, p = p1 ++ p2 /\ path_in_bounds bt p1`. Because `path_in_bounds bt []` is True, p1 = []
  and p2 = p satisfy the conclusion for every p, so the statement as written places no constraint on p
  (vacuous-looking) (`multidim-glue-verified/rocq/CellLocation.v:24-34`,
  `multidim-glue-verified/rocq/CellLocation.v:261-266`, `multidim-glue-verified/rocq/Extract.v:38`).
- [C49] `api_glue_mk_cm_hc`, `api_glue_ps_empty`, `api_glue_ps_add_hc`, `api_glue_cm_is_empty`,
  `api_glue_cm_cardinal`, `api_glue_cm_find_mem`, `api_glue_cm_find_refs`, `api_glue_cm_get`,
  `api_glue_cm_extract`: no statement. Shape: none. `cm_get` and `cm_extract` return None only for an
  empty cloc and otherwise join (`mv_join`, `tm_smash`) the per-base reads, a None offset reading as
  `mv_top` or `tm_top` (`multidim-glue-verified/rocq/MultidimGlueApi.v:71-90`,
  `multidim-glue-verified/rocq/MultidimGlueApi.v:109-110`, `multidim-glue-verified/rocq/CellMemory.v:1502-1528`).
- [C50] `api_glue_cm_add_references` and `api_glue_cm_add_references_hc`: no theorem or lemma mentions
  `cm_add_references_ps_hc`, `cm_add_references_hc` or `cm_add_references`, not even for wf or ref_inv.
  Shape: none (`multidim-glue-verified/rocq/CellMemory.v:1025-1040`,
  `multidim-glue-verified/rocq/MultidimGlueApi.v:91-94`).
- [C51] `api_glue_mem_vars`: `mem_vars_sound` (environments that agree on `mem_vars m` give the same
  `gamma e m t`) and `mem_vars_tm_unify_subset` (the variables of a `tm_unify` result come from its
  operands). Shape: transfer and containment (`multidim-glue-verified/rocq/CellMemory.v:131-134`,
  `multidim-glue-verified/rocq/CellMemory.v:724-726`, `multidim-glue-verified/rocq/Extract.v:41-42`).
- [C52] `api_glue_cm_top`: `cm_top_wf`, `cm_top_sound` (holds of every e and cs) and `cm_top_ref_inv`.
  Shape: top (`multidim-glue-verified/rocq/CellMemory.v:858-867`, `multidim-glue-verified/rocq/Extract.v:43-45`).
- [C53] `api_glue_cm_write_base` and `_hc`: `cm_write_base_hc_wf`, `cm_write_base_hc_ref_inv`,
  `cm_write_base_ref_inv`. Shape: well-formedness only; the per-base memory lemmas used in later proofs
  (`cm_write_base_hc_mem_eq`, `_mem_neq`) are Lemmas not named in Extract.v
  (`multidim-glue-verified/rocq/CellMemory.v:1210`, `multidim-glue-verified/rocq/CellMemory.v:1243`,
  `multidim-glue-verified/rocq/CellMemory.v:1176-1177`, `multidim-glue-verified/rocq/CellMemory.v:1308-1310`,
  `multidim-glue-verified/rocq/CellMemory.v:1338-1339`, `multidim-glue-verified/rocq/Extract.v:46-48`).
- [C54] `api_glue_cm_update_var_references` (which is `cm_update_var_references_nodup`) and `_hc`: wf
  (`_hc`), ref_inv (both), and `cm_update_var_references_hc_sound` / `_sound`: cm_hc_spec, wf,
  `oracle_sound o e`, `env_incr e e' x incr`, `ref_inv st` and `gamma_cm e st cs` imply
  `gamma_cm e' (result) cs`. Shape: over-approximation under the new environment with the same store;
  premises beyond wf: an oracle sound for the old environment, env_incr and ref_inv
  (`multidim-glue-verified/rocq/MultidimGlueApi.v:98-102`, `multidim-glue-verified/rocq/CellMemory.v:1417-1449`,
  `multidim-glue-verified/rocq/Extract.v:49-53`).
- [C55] `api_glue_cm_update_references` and `_hc`: `cm_update_references_hc_wf`,
  `cm_update_references_hc_ref_inv`, `cm_update_references_ref_inv`. Shape: well-formedness only; no
  gamma statement (`multidim-glue-verified/rocq/CellMemory.v:1454-1496`,
  `multidim-glue-verified/rocq/Extract.v:54-56`).
- [C56] `api_glue_cm_set` and `_hc`: wf (`_hc`), ref_inv (both), and `cm_set_singleton_hc_sound` /
  `cm_set_singleton_sound`, stated only for a destination `[(b, Some ao)]`: oracle_sound,
  `tracked_top_inv st`, `gamma_cm e st cs`, `gamma_off e ao p` and
  `ecupd (fun _ x => leaves_sat (gamma_mval nv) x) p (cs b) t'` imply that the result concretises to the
  store updated at b to t'. Shape: over-approximation restricted to one base with a known offset
  (`multidim-glue-verified/rocq/CellMemory.v:1726-1728`, `multidim-glue-verified/rocq/CellMemory.v:1749-1755`,
  `multidim-glue-verified/rocq/CellMemory.v:1852-1887`, `multidim-glue-verified/rocq/Extract.v:63`,
  `multidim-glue-verified/rocq/Extract.v:68-69`, `multidim-glue-verified/rocq/Extract.v:78-79`).
- [C57] `api_glue_cm_replace` and `_hc`: wf (`_hc`), ref_inv (both), and `cm_replace_singleton_hc_sound`
  / `cm_replace_singleton_sound` for `[(b_dst, Some ao_dst)]` and `[(b_src, Some ao_src)]`, with premises
  oracle_sound, tracked_top_inv, gamma_cm, `gamma_off e ao_src p_src`, `cread p_src (cs b_src) r`,
  `gamma_off e ao_dst p_dst` and `ecupd (fun _ x => x = r) p_dst (cs b_dst) t'`. Shape:
  over-approximation, one-base source and destination only
  (`multidim-glue-verified/rocq/CellMemory.v:1730-1735`, `multidim-glue-verified/rocq/CellMemory.v:1757-1766`,
  `multidim-glue-verified/rocq/CellMemory.v:1903-1951`, `multidim-glue-verified/rocq/Extract.v:64`,
  `multidim-glue-verified/rocq/Extract.v:70-71`, `multidim-glue-verified/rocq/Extract.v:80-81`).
- [C58] `api_glue_cm_erase` and `_hc`: `cm_erase_hc_wf`, `cm_erase_hc_ref_inv`, `cm_erase_ref_inv`.
  Shape: well-formedness only (`multidim-glue-verified/rocq/CellMemory.v:1737-1739`,
  `multidim-glue-verified/rocq/CellMemory.v:1768-1774`, `multidim-glue-verified/rocq/Extract.v:65`,
  `multidim-glue-verified/rocq/Extract.v:72-73`).
- [C59] `api_glue_cm_reinforce` and `_hc`: wf (`_hc`) and ref_inv (both) for a Some result. Shape:
  well-formedness only; nothing for None (`multidim-glue-verified/rocq/CellMemory.v:1741-1743`,
  `multidim-glue-verified/rocq/CellMemory.v:1776-1783`, `multidim-glue-verified/rocq/Extract.v:66`,
  `multidim-glue-verified/rocq/Extract.v:74-75`).
- [C60] `api_glue_cm_segmentation_hint` and `_hc`: wf (`_hc`) and ref_inv (both). Shape: well-formedness
  only (`multidim-glue-verified/rocq/CellMemory.v:1745-1747`, `multidim-glue-verified/rocq/CellMemory.v:1785-1792`,
  `multidim-glue-verified/rocq/Extract.v:67`, `multidim-glue-verified/rocq/Extract.v:76-77`).
- [C61] `api_glue_cm_remove` and `_hc`: `cm_remove_hc_wf`, `cm_remove_hc_ref_inv`, `cm_remove_ref_inv`.
  Shape: well-formedness only (`multidim-glue-verified/rocq/CellMemory.v:1971-1972`,
  `multidim-glue-verified/rocq/CellMemory.v:1985-1986`, `multidim-glue-verified/rocq/CellMemory.v:2007-2008`,
  `multidim-glue-verified/rocq/Extract.v:82-84`).
- [C62] `api_glue_cm_set_tracking` and `_hc`: wf (`_hc`), ref_inv (both), tracked_top (both), and
  `cm_set_tracking_hc_sound` / `_sound`: `gamma_cm e st cs` implies `gamma_cm e (result) cs`. Shape:
  over-approximation with the same environment and store
  (`multidim-glue-verified/rocq/CellMemory.v:2078-2166`, `multidim-glue-verified/rocq/Extract.v:85-91`).
- [C63] `api_glue_cm_filter_ps_hc`: `cm_filter_ps_hc_wf`, `_ref_inv` and `_sound` (`gamma_cm e st cs`
  implies `gamma_cm e (result) cs`), each with premise `wf_pset keep`. Shape: over-approximation; no plain
  form is exported (`multidim-glue-verified/rocq/CellMemory.v:2187-2189`,
  `multidim-glue-verified/rocq/CellMemory.v:2213-2215`, `multidim-glue-verified/rocq/CellMemory.v:2247-2249`,
  `multidim-glue-verified/rocq/Extract.v:92-94`).
- [C64] `api_glue_cm_is_included` and `_hc`: `cm_is_included_hc_sound` / `cm_is_included_sound`: wf of
  both states, a true answer and `gamma_cm e st1 cs` imply `gamma_cm e st2 cs`. Shape: soundness of a
  true answer; nothing for false (`multidim-glue-verified/rocq/CellMemory.v:2480-2484`,
  `multidim-glue-verified/rocq/CellMemory.v:2520-2524`, `multidim-glue-verified/rocq/Extract.v:95-96`).
- [C65] `api_glue_cm_join` and `_hc`: wf (`_hc`), ref_inv (both), and `cm_join_hc_sound_l` / `_r`,
  `cm_join_sound_l` / `_r`: wf of both, `oracle_sound (bo SLeft) e` (resp. `SRight`) and
  `gamma_cm e st1 cs` (resp. st2) imply `gamma_cm e (result) cs`. Shape: over-approximation of each
  operand separately; the oracle of that side must be sound for the same environment
  (`multidim-glue-verified/rocq/CellMemory.v:3059-3062`, `multidim-glue-verified/rocq/CellMemory.v:3069-3089`,
  `multidim-glue-verified/rocq/CellMemory.v:3113-3155`, `multidim-glue-verified/rocq/Extract.v:97`,
  `multidim-glue-verified/rocq/Extract.v:99-100`, `multidim-glue-verified/rocq/Extract.v:103-106`).
- [C66] `api_glue_cm_widen` and `_hc`: the same four kinds of statement as join, for any hints function.
  Shape: over-approximation of each operand; no termination statement
  (`multidim-glue-verified/rocq/CellMemory.v:3064-3067`, `multidim-glue-verified/rocq/CellMemory.v:3091-3111`,
  `multidim-glue-verified/rocq/CellMemory.v:3157-3199`, `multidim-glue-verified/rocq/Extract.v:98`,
  `multidim-glue-verified/rocq/Extract.v:101-102`, `multidim-glue-verified/rocq/Extract.v:107-110`).
- [C67] `api_glue_cm_narrow` and `_hc`: wf (`_hc`), ref_inv (both), and `cm_narrow_hc_sound` /
  `cm_narrow_sound`: wf of both, `gamma_cm e st1 cs` and `gamma_cm e st2 cs` imply
  `gamma_cm e (result) cs`. Shape: over-approximation of the common concretisation; both premises needed
  (`multidim-glue-verified/rocq/CellMemory.v:3279-3317`, `multidim-glue-verified/rocq/Extract.v:111-115`).
- [C68] `api_glue_cm_overwrite` (which is `cm_overwrite_sound_op`), `api_glue_cm_overwrite_hc`
  (`cm_overwrite_sound_op_hc`) and `api_glue_cm_overwrite_ps_hc`: wf (needs wf of on_st and by_st),
  ref_inv (needs on_st only), and `cm_overwrite_ps_hc_sound`, `cm_overwrite_hc_sound`,
  `cm_overwrite_sound`: ref_inv on_st, `gamma_cm e on_st cs`, `e' = e` and `cs' = cs` outside the
  modified set, and `gamma e' (cm_find_mem by_st b) (cs' b)` for each modified b imply
  `gamma_cm e' (result) cs'`. Shape: over-approximation; soundness of by_st on the modified bases is a
  caller premise, and the `_ps_hc` form also needs `wf_pset mods`
  (`multidim-glue-verified/rocq/MultidimGlueApi.v:153-158`, `multidim-glue-verified/rocq/CellMemory.v:3341-3393`,
  `multidim-glue-verified/rocq/CellMemory.v:3448-3455`, `multidim-glue-verified/rocq/CellMemory.v:3482-3489`,
  `multidim-glue-verified/rocq/CellMemory.v:3503-3510`, `multidim-glue-verified/rocq/Extract.v:116-123`).
- [C69] `api_glue_dom_assign` and `_hc`: `dom_assign_hc_wf`, `dom_assign_hc_ref_inv`, `dom_assign_ref_inv`.
  Shape: well-formedness only (`multidim-glue-verified/rocq/MultidimDomain.v:49-77`,
  `multidim-glue-verified/rocq/Extract.v:126-128`).
- [C70] `api_glue_dom_assume` and `_hc`: wf (`_hc`) and ref_inv (both) for a Some result. Shape:
  well-formedness only (`multidim-glue-verified/rocq/MultidimDomain.v:96-118`,
  `multidim-glue-verified/rocq/Extract.v:129-131`).
- [C71] `api_glue_dom_start_call` and `_hc`: wf (`_hc`) and ref_inv (both). Shape: well-formedness only
  (`multidim-glue-verified/rocq/MultidimDomain.v:149-168`, `multidim-glue-verified/rocq/Extract.v:132-134`).
- [C72] `api_glue_dom_finalize_call` and `_hc`: wf (`_hc`) and ref_inv (both). Shape: well-formedness
  only (`multidim-glue-verified/rocq/MultidimDomain.v:170-187`, `multidim-glue-verified/rocq/Extract.v:135-137`).
- [C73] `api_glue_dom_enter_scope` and `_hc`: wf (`_hc`) and ref_inv (both). Shape: well-formedness only
  (`multidim-glue-verified/rocq/MultidimDomain.v:210-229`, `multidim-glue-verified/rocq/Extract.v:138-140`).
- [C74] `api_glue_dom_leave_scope` and `_hc`: wf (`_hc`) and ref_inv (both). Shape: well-formedness only
  (`multidim-glue-verified/rocq/MultidimDomain.v:231-250`, `multidim-glue-verified/rocq/Extract.v:141-143`).
- [C75] `api_glue_dom_array_partition` and `_hc`: wf (`_hc`) and ref_inv (both). Shape: well-formedness
  only (`multidim-glue-verified/rocq/MultidimDomain.v:294-311`, `multidim-glue-verified/rocq/Extract.v:144-146`).
- [C76] `api_glue_dom_eva_domain_scope` and `_hc`: wf (`_hc`), ref_inv (both), and
  `dom_eva_domain_scope_hc_sound` / `_sound` (`gamma_cm e st cs` implies `gamma_cm e (result) cs`),
  obtained from the cm_set_tracking statements it delegates to. Shape: over-approximation
  (`multidim-glue-verified/rocq/MultidimDomain.v:280-284`, `multidim-glue-verified/rocq/MultidimDomain.v:313-333`,
  `multidim-glue-verified/rocq/Extract.v:147-151`).
- [C77] `api_glue_dom_memexec_reuse` and `_hc`: wf (both input states), ref_inv (on_st) and
  `dom_memexec_reuse_hc_sound` / `_sound` with the premises of the overwrite statements (C68). Shape:
  over-approximation (`multidim-glue-verified/rocq/MultidimDomain.v:286-292`,
  `multidim-glue-verified/rocq/MultidimDomain.v:335-367`, `multidim-glue-verified/rocq/Extract.v:152-156`).
- [C78] `api_glue_cexp_bound_bounds`: `md_cexp_bound_bounds_guarded_exact` (a Some from
  bound_of_exp_guarded gives `Some (b, b)`) and `md_cexp_bound_bounds_cval_bounds` (otherwise a caller
  interval with finite min and max gives constant bounds). Shape: equations that unfold the definition;
  no statement relates the caller's interval to concrete values, so those bounds are trusted input
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:24-62`, `multidim-glue-verified/rocq/Extract.v:159-160`).
- [C79] `api_glue_cexp_aoffset_of_raw`: `md_cexp_aoffset_volatile_rejected` and
  `md_cexp_aoffset_nonarray_rejected` (both `= None`) and `md_cexp_aoffset_index_in_bounds` (a Some result
  for an index step satisfies `ao_in_bounds o ht ao = true`). Shape: structural; no gamma_off statement
  on the result (`multidim-glue-verified/rocq/MultidimGlueCexp.v:75-113`,
  `multidim-glue-verified/rocq/Extract.v:161-163`).
- [C80] `api_glue_cexp_bits_pts`: `md_cexp_bits_pts_nonempty` and `md_cexp_bits_pts_no_null`. Shape:
  structural; nothing states that `md_itv_scale8` turns a byte interval into the matching bit interval
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:119-162`, `multidim-glue-verified/rocq/Extract.v:164-165`).
- [C81] `api_glue_cexp_cloc_of_var_raw`, `api_glue_cexp_cloc_of_mem_raw`, `api_glue_cexp_cloc_of_bases`
  and `api_glue_cexp_init_var_type_hc`: no statement. Shape: none
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:179-210`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:348-351`).
- [C82] `api_glue_cexp_extract_lval`: `md_cexp_extract_lval_volatile_top` and
  `md_cexp_extract_lval_nonscalar_top`, equations for the two MDExtTop cases. Shape: equations; nothing
  about MDExtVal or MDExtBottom results (`multidim-glue-verified/rocq/MultidimGlueCexp.v:216-244`,
  `multidim-glue-verified/rocq/Extract.v:166-167`).
- [C83] `api_glue_cexp_assume_step_hc`: wf and ref_inv for a Some result. Shape: well-formedness only
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:260-276`, `multidim-glue-verified/rocq/Extract.v:168-169`).
- [C84] `api_glue_cexp_assign_hc`: wf and ref_inv. Shape: well-formedness only
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:286-300`, `multidim-glue-verified/rocq/Extract.v:170-171`).
- [C85] `api_glue_cexp_start_call_hc`: wf and ref_inv. Shape: well-formedness only
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:313-327`, `multidim-glue-verified/rocq/Extract.v:172-173`).
- [C86] `api_glue_cexp_finalize_call_hc`, `api_glue_cexp_logic_assign_hc` and `api_glue_cexp_init_var_hc`:
  one wf theorem each (`md_cexp_finalize_call_hc_wf`, `md_cexp_logic_assign_hc_wf`,
  `md_cexp_init_var_hc_wf`) and no ref_inv statement. Shape: well-formedness only
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:329-333`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:353-367`,
  `multidim-glue-verified/rocq/Extract.v:174-176`).
- [C87] `oracle_sound o e` (a sibling definition) is a premise of co_eval_exp_sound,
  guard_no_wrap_sound, bound_of_exp_guarded_sound, incr_of_exp_guarded_sound, ao_in_bounds_sound,
  add_index_checked_sound, add_index_checked_gamma, cloc_is_singleton_sound,
  cloc_append_offset_checked_in_bounds, the update_var_references and one-base set and replace
  soundness statements, and, per side as `oracle_sound (bo SLeft) e` or `(bo SRight)`, of the join and
  widen soundness statements; be_vars_sound, be_linearity_sound, cloc_of_var_sound, cloc_bases_sound
  and cloc_references_sound do not have it. The BEVar case of `co_eval_exp_sound` is discharged by that
  hypothesis alone, so it yields `IvalSpec.gamma (o x) (e x)`
  (`multidim-glue-verified/rocq/BoundExp.v:164-166`, `multidim-glue-verified/rocq/BoundExp.v:325-328`,
  `multidim-glue-verified/rocq/BoundExp.v:478-483`, `multidim-glue-verified/rocq/CellLocation.v:168-202`,
  `multidim-glue-verified/rocq/CellMemory.v:1420`, `multidim-glue-verified/rocq/CellMemory.v:1855`,
  `multidim-glue-verified/rocq/CellMemory.v:1906`, `multidim-glue-verified/rocq/CellMemory.v:3115`,
  `multidim-glue-verified/rocq/CellMemory.v:3137`).
- [C88] `env_incr e e' x incr` (a sibling definition) is destructed in the proofs into
  `forall y, y <> x -> e' y = e y` and a second component; for the increment None that component is
  proved by `exact I`, so `env_incr e e' x None` constrains only the variables other than x
  (`multidim-glue-verified/rocq/CellMemory.v:1430`, `multidim-glue-verified/rocq/CellMemory.v:3405-3408`,
  `multidim-glue-verified/rocq/BoundExp.v:333-335`).
- [C89] Restricted inputs: the set and replace soundness statements cover only one-element destinations
  (and sources) with a Some offset, and they require tracked_top_inv, which only set_tracking establishes
  and which holds trivially when cm_tracked is None (C25, C30)
  (`multidim-glue-verified/rocq/CellMemory.v:1852-1861`, `multidim-glue-verified/rocq/CellMemory.v:1903-1914`).
- [C90] Ten bridge theorems against CompCert (3.18 by the file's header) are audited.
  `bridge_glue_store_other_base` is about CompCert stores only (a store to one block leaves `tree_at` of
  the other bases), and the three guard theorems relate `guard_no_wrap 32` to `Int.add` and
  `Cop.sem_add` under the extra premise that the constant is in `[0, Int.modulus)`
  (`multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:1`,
  `multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:91-98`,
  `multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:113-152`, `multidim-glue-verified/rocq/Extract.v:179-188`).
- [C91] `bridge_glue_pointer_index_checked_in_bounds` and `bridge_glue_pointer_index_offset_in_object`
  are stated for the fixed type `m_matrix_4x4` (a 4 by 4 int matrix) and a two-step path only
  (`multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:164-187`).
- [C92] `bridge_glue_copy_then_mutate` composes cm_replace between two `cloc_of_var` locations with
  update_var_references (Some d) and concludes wf, ref_inv and `gamma_cm e' st_after cs'`, where cs' is
  the store after the copy only: the update of x is reflected in e' but not in cs'. It needs
  tracked_top_inv. `bridge_glue_scope_then_mutate` has the same shape with dom_eva_domain_scope
  (`multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:201-211`,
  `multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:233-241`).
- [C93] `bridge_glue_clight_skip_preserves` concludes `clight_store_rel ce bl m' cs /\ gamma_cm e st cs`
  from an `Sskip` execution, the second conjunct being a premise; in `bridge_glue_memexec_replay_sound`
  the conjunct `clight_store_rel ce bl m' cs'` is the premise at line 274, returned unchanged. These parts
  are vacuous-looking (`multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:259-267`,
  `multidim-glue-verified/rocq/MultidimGlueCompCertBridge.v:269-288`).

## 5. Fidelity to upstream

- [C94] The stage records nine negative witnesses: bound_unsigned_wrap, incr_unsigned_wrap,
  add_index_out_of_range, copy_loses_referers, scope_drops_referers, memexec_stale_bounds,
  linearity_addrof and oracle_addrof_crash with class bug, and narrow_drops_referers with class design.
  Each has a `refute_<stem>` theorem against a stage-written model of the upstream function and a
  `fixed_<stem>_satisfies_spec` theorem on the exported operation
  (`multidim-glue-verified/rocq/NegativeWitnesses.v:12-20`, `multidim-glue-verified/rocq/Extract.v:191-208`).
- [C95] The upstream side of each refutation is a Rocq function written by the stage, not the OCaml:
  `bound_of_exp_upstream`, `incr_of_exp_upstream`, `add_index_upstream` (the sibling `ao_add_index`),
  `cm_replace_upstream`, `cm_set_tracking_upstream`, `cm_overwrite_upstream`, `be_linearity_upstream`,
  `co_eval_exp_upstream` and `cm_narrow_upstream`; that each model matches the cited OCaml lines is a
  reading, not a theorem (`multidim-glue-verified/rocq/NegativeWitnesses.v:68-75`,
  `multidim-glue-verified/rocq/NegativeWitnesses.v:104-111`, `multidim-glue-verified/rocq/NegativeWitnesses.v:138-140`,
  `multidim-glue-verified/rocq/NegativeWitnesses.v:172-186`, `multidim-glue-verified/rocq/NegativeWitnesses.v:213-220`,
  `multidim-glue-verified/rocq/NegativeWitnesses.v:254-260`, `multidim-glue-verified/rocq/NegativeWitnesses.v:318-336`,
  `multidim-glue-verified/rocq/NegativeWitnesses.v:362-374`, `multidim-glue-verified/rocq/NegativeWitnesses.v:393-396`).
- [C96] The `fixed_*` theorems restate audited statements of section 4 under a spec name (for example
  `fixed_memexec_stale_bounds_satisfies_spec` applies `cm_overwrite_sound`), and
  `fixed_oracle_addrof_crash_satisfies_spec` holds by `discriminate` on a `Some` wrapper
  (`multidim-glue-verified/rocq/NegativeWitnesses.v:302-304`,
  `multidim-glue-verified/rocq/NegativeWitnesses.v:379-381`).
- [C97] Candidate: `co_eval_exp_upstream` returns `IvalSpec.top` for Neg, Add, Sub and Cast and None for
  BEAddrOf, BEStartOf, BEAddrDiff and BEOther, while `default_oracle` evaluates unary, binary and cast
  nodes with the Cvalue forward functions, evaluates any Lval through `get`, and const-folds the
  expression first; the refutation uses only a BEAddrDiff, which the OCaml sends to `Self.fatal` unless
  const-folding removes it
  (`multidim-glue-verified/rocq/NegativeWitnesses.v:362-377`,
  `upstream:plugins/eva/src/domains/multidim/cell_oracle.ml:22-46`).
- [C98] Candidate: `cm_overwrite_upstream` and the stage's `cm_overwrite_ps_hc` install from by_st only
  the modified bases, while upstream `overwrite` joins the diffed on-map with the whole by-map using
  `decide = v2`; since Hptmap `join` keeps a key present in one map only, this also installs keys of the
  by-map outside the modified set
  (`multidim-glue-verified/rocq/NegativeWitnesses.v:254-260`, `multidim-glue-verified/rocq/CellMemory.v:3323-3331`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:446-452`,
  `upstream:src/lib/utils/hptmap_sig.ml:316-323`).
- [C99] The harness replays ten live reproducers, among them union_padding and partition_empty_crash,
  and its report lists both with `"reproduced": true`; neither has a WITNESS line or a refute theorem in
  NegativeWitnesses.v (`multidim-glue-verified/diff/run_diff.sh:133-146`,
  `multidim-glue-verified/diff/diff_report.json:4-6`, `multidim-glue-verified/diff/diff_report.json:68-70`,
  `multidim-glue-verified/rocq/NegativeWitnesses.v:12-20`).
- [C100] Candidate: `merge_tracked_hc` returns None (track all bases) when either side is None, while
  upstream combines tracking sets with `Option.merge Tracking.union`, which keeps the Some side; this
  concerns narrow, join, widen and overwrite (`multidim-glue-verified/rocq/CellMemory.v:2883-2887`,
  `upstream:src/lib/stdlib/option.ml:40-42`, `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:401`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:432`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:444`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:452`).
- [C101] Candidate: `cm_covers_base` consults only the tracked set, while upstream `covers_base` also
  refuses volatile variables, `CLogic_Var` and `Allocated` bases and accepts `Null` and non-volatile
  `Absolute` bases whatever the tracked set (`multidim-glue-verified/rocq/CellMemory.v:815-819`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:203-210`).
- [C102] Candidate: upstream `write'` adds the variables referenced by the written location's offsets to
  the tracked set when tracking is Some, and registers the location's bases as referers of those
  variables; `cm_write_hc` leaves
  cm_tracked unchanged and `cm_write_base_hc` registers the variables of the new memory (`mem_vars`)
  instead. The model `cm_replace_upstream` has no step for upstream line 326 either
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:310-326`,
  `multidim-glue-verified/rocq/CellMemory.v:1154-1171`, `multidim-glue-verified/rocq/CellMemory.v:1586-1594`,
  `multidim-glue-verified/rocq/NegativeWitnesses.v:172-186`).
- [C103] Candidate: upstream `update_var_references` empties the referer set of dst when the increment
  is None, and upstream `remove` deletes the variable's entry; `cm_update_var_references_hc` keeps the
  referer set and `cm_remove_hc` keeps `old_refs` with memory `tm_top`
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:262-272`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:361-364`,
  `multidim-glue-verified/rocq/CellMemory.v:1346-1354`, `multidim-glue-verified/rocq/CellMemory.v:1958-1966`).
- [C104] Candidate: upstream takes the increment from any constant-foldable operand of PlusA, PlusPI,
  MinusA or MinusPI beside dst; `incr_of_exp_guarded` accepts only a literal BEConst beside `BEVar dst`,
  and adds the unsigned guard that incr_unsigned_wrap records
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:234-249`,
  `multidim-glue-verified/rocq/BoundExp.v:635-652`).
- [C105] Candidate: upstream `project`, also used as `filter`, drops the entries outside the base set and
  intersects the tracked set with it; `cm_filter_ps_hc` keeps non-empty referer sets of the other bases
  with memory `tm_top` and leaves cm_tracked unchanged
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:366-368`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:776-777`,
  `multidim-glue-verified/rocq/CellMemory.v:2168-2185`).
- [C106] Candidate: for keys present only in the second state, upstream `is_included` answers false
  (`decide_snd`, which `binary_predicate` calls on keys present only in the second map), while
  `cm_is_included_hc` passes `pt_all_mem_top`, true when every memory of the subtree satisfies
  `tm_is_top`; upstream can hold such keys, since a top memory with non-empty referers is not removed
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:146`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:383-393`,
  `upstream:src/lib/utils/hptmap_sig.ml:160-164`,
  `multidim-glue-verified/rocq/CellMemory.v:2276-2281`, `multidim-glue-verified/rocq/CellMemory.v:2293-2304`).
- [C107] Candidate beyond the recorded narrow_drops_referers: `cm_narrow_hc` takes m2 when m1 is tm_top,
  while upstream `narrow` keeps v1 for a key present in both maps (`BaseModel.narrow` is
  `fun m1 _m2 -> m1`) and, through Hptmap `join`, keeps one-sided keys
  (`multidim-glue-verified/rocq/CellMemory.v:2942-2954`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:73`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:395-401`,
  `upstream:src/lib/utils/hptmap_sig.ml:316-323`).
- [C108] Candidate: upstream `logic_assign` erases with `~weak:true`; `md_cexp_logic_assign_hc` goes
  through `dom_assign_hc`, which calls `cm_erase_hc` with `force_weak = None`, so the weak flag is
  `negb (cloc_is_singleton is_weak o dst)` and a destination for which cloc_is_singleton holds is erased
  strongly. With a cloc from `md_cexp_cloc_of_bases` every offset is None, `bm_erase` then gives tm_top,
  and `cloc_is_singleton` is false
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:674-686`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:336-340`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:201-206`,
  `multidim-glue-verified/rocq/MultidimDomain.v:40`, `multidim-glue-verified/rocq/CellMemory.v:1696-1704`,
  `multidim-glue-verified/rocq/CellMemory.v:1557-1560`, `multidim-glue-verified/rocq/CellLocation.v:134-138`).
- [C109] Candidate: upstream `initialize_variable` writes `Bit.numerical` for Top and `Bit.zero` for Zero
  through `Model.erase` alone; `md_cexp_init_var_hc` writes `bit_top` in the non-zero case and passes
  through `dom_assign_hc`, which first runs `cm_update_references_hc`. Upstream
  `initialize_variable_using_type` and `md_cexp_init_var_type_hc` differ by the same reference step
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:753-772`,
  `upstream:plugins/eva/src/domains/multidim/abstract_memory.ml:73-75`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:342-351`, `multidim-glue-verified/rocq/MultidimDomain.v:36`).
- [C110] Candidate: upstream `assign` runs `assume_valuation` before the write and builds its oracle from
  the valuation; `md_cexp_assign_hc` only tests `size_is_zero` before `dom_assign_hc`, the reduction being
  the separate export `md_cexp_assume_step_hc` (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:615-621`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:255-258`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:279-284`).
- [C111] Candidate: for an escaping variable whose narrowed value is bottom, upstream returns
  `CellValue.bottom`; `md_cexp_assume_reduce` returns `Some mv_uninit`, a sibling constant whose
  relation to `CellValue.bottom` was not read. Upstream also reduces only for `Reduced` or `Created`
  records of scalar lvalues, tests left to the caller
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:567-591`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:246-253`).
- [C112] Candidate: upstream `extract_lval` tests only scalarity; `md_cexp_extract_lval` also returns
  MDExtTop for a volatile lvalue (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:529-554`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:221-236`).
- [C113] Recorded in a comment only: on recursion `md_cexp_start_call_hc` returns cm_top where upstream
  `start_call` aborts. Upstream `finalize_call` assigns the result only when a builtin is found and a
  return variable exists; `dom_finalize_call_hc` assigns whenever `ret` is Some, and
  `md_cexp_finalize_call_hc` returns cm_top on recursion
  (`multidim-glue-verified/rocq/MultidimGlueCexp.v:302-311`,
  `upstream:plugins/eva/src/domains/multidim/cell_memory.ml:626-648`,
  `multidim-glue-verified/rocq/MultidimDomain.v:136-143`).
- [C114] Candidate: upstream applies `eva_domain_scope` only when the annotation names this domain, while
  `dom_eva_domain_scope_hc` has no domain argument. Upstream `array_partition` passes every bound
  expression to segmentation_hint and registers the location's bases as referers of the variables of
  every bound expression; `dom_array_partition_hc` drops the expressions for which
  `bound_of_exp_guarded` is None, and its writes register referers only through `cm_write_base_hc`,
  for the variables of each resulting memory
  (`upstream:plugins/eva/src/domains/multidim/cell_memory.ml:715-747`,
  `multidim-glue-verified/rocq/MultidimDomain.v:267-284`, `multidim-glue-verified/rocq/CellMemory.v:1718-1720`,
  `multidim-glue-verified/rocq/CellMemory.v:1586-1594`,
  `multidim-glue-verified/rocq/CellMemory.v:1158-1171`).
- [C115] Candidate: upstream `of_eva_offset` returns `Top` when the index is not within a known positive
  array size, including when the size is unknown, and reaches `assert false` for an index into a
  non-array; `md_cexp_aoffset_of_raw` returns None for a non-array, and `ao_in_bounds` accepts an array of
  unknown length after checking only the lower bound
  (`upstream:plugins/eva/src/domains/multidim/abstract_offset.ml:135-153`,
  `upstream:plugins/eva/src/domains/multidim/abstract_offset.ml:158-173`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:85-93`, `multidim-glue-verified/rocq/CellLocation.v:36-53`).
- [C116] Candidate: upstream `of_lval` folds with `fold_topset_ok` over the bases of the pointer value,
  with no base skipped at the cited lines, and returns `Top` on `Error_Top`; `md_cexp_bits_pts` skips
  base 0 and returns None if no other base remains or any offset is unconvertible, and
  `md_cexp_cloc_of_mem_raw` then returns None
  (`upstream:plugins/eva/src/domains/multidim/cell_location.ml:76-89`,
  `multidim-glue-verified/rocq/MultidimGlueCexp.v:132-147`, `multidim-glue-verified/rocq/MultidimGlueCexp.v:184-197`).
- [C117] Candidate: `be_linearity` passes the coefficient through a signed or unbounded `BECast`, while
  upstream `linearity` raises NonLinear for a cast or a non-negation unary operator with a non-zero
  coefficient; in the model a signed cast is the identity (C19)
  (`multidim-glue-verified/rocq/BoundExp.v:235-237`,
  `upstream:plugins/eva/src/domains/multidim/segmentation.ml:146-151`).
- [C118] Candidate: upstream `Bound.of_exp` produces `Const i` for a constant-foldable expression and
  otherwise `Exp (e, i)` for any expression that passes `check_support`;
  `bound_of_exp_guarded` produces a BVar only for a variable plus or minus a literal and otherwise a
  constant from a singleton oracle value or None, and for signed or unbounded types it emits
  `BVar x c` with no guard (`upstream:plugins/eva/src/domains/multidim/segmentation.ml:166-184`,
  `upstream:plugins/eva/src/domains/multidim/segmentation.ml:162-165`,
  `multidim-glue-verified/rocq/BoundExp.v:555-578`).
- [C119] Candidate: `cloc_to_singleton_var` returns any base whose `base_typ` is Some and type-compatible,
  while upstream `to_singleton_var` returns only a `Var` base
  (`multidim-glue-verified/rocq/CellLocation.v:140-149`,
  `upstream:plugins/eva/src/domains/multidim/cell_location.ml:44-48`).

## 6. Limits of what is proved

- [C120] A caller must establish `oracle_sound` for the environment in which an operation runs,
  `env_incr` for a variable update, `tracked_top_inv` for set and replace, and soundness of by_st on the
  modified bases for overwrite; no statement of the stage derives these from Eva's valuation or state
  (`multidim-glue-verified/rocq/CellMemory.v:1417-1424`, `multidim-glue-verified/rocq/CellMemory.v:1852-1861`,
  `multidim-glue-verified/rocq/CellMemory.v:3448-3455`).
- [C121] The is_weak argument is chosen by the caller and `cstore` maps a base to one concrete tree, so
  the concretisation describes one object per base, and whether a base stands for several objects is
  left to the caller's is_weak; the harness passes `fun _ -> false` (`multidim-glue-verified/rocq/CellMemory.v:839`,
  `multidim-glue-verified/rocq/CellLocation.v:134-138`, `multidim-glue-verified/diff/diff_probe.ml:373`).
- [C122] Extract Inductive maps unit, bool, sumbool (to bool), option, list and prod to OCaml types,
  comparison and nat to `int` (a nat `n <= 0` read as zero), and positive, Z and N to `Zarith_shim.z`
  (`multidim-glue-verified/rocq/Extract.v:219-241`).
- [C123] Extract Inlined Constant realises Z, BinPos.Pos and Corelib Pos, N and Z operations by
  `Zarith_shim` functions or inline lambdas (for example Z.testbit, Z.ones, Z.div2, Pos.sub as
  `max 1 (a - b)`, Z.to_pos and Z.to_N with `z_max`), Z.div and Z.modulo by `z_fdiv` and `z_fmod`,
  `IvalSpec.ediv_eucl` and `erem_eucl` by `z_ediv` and `z_erem`, and `Init.Nat.add` by OCaml `(+)`
  (`multidim-glue-verified/rocq/Extract.v:243-358`).
- [C124] The header comment of Extract.v counts 157 audited theorems and omits MultidimGlueCexp; the file
  holds 175 Print Assumptions commands, 18 of them under MultidimGlueCexp
  (`multidim-glue-verified/rocq/Extract.v:14-19`, `multidim-glue-verified/rocq/Extract.v:21-208`).
- [C125] The harness domain of Part E is built from plain operations only (`api_glue_dom_assign`,
  `dom_assume`, `dom_start_call`, `dom_enter_scope`, `dom_leave_scope`, `cm_join`, `cm_widen` with empty
  hints, `cm_is_included`, `cm_get`) and returns `post` from finalize_call; diff_probe.ml calls no `_hc`
  and no cexp operation (`multidim-glue-verified/diff/diff_probe.ml:312-440`).
- [C126] The header of run_diff.sh says Part D checks ref_inv and gamma_cm on the random sequences; the
  loop in diff_probe.ml checks only `check_ref_inv`, and the report records `ref_inv_failures`
  (`multidim-glue-verified/diff/run_diff.sh:8-10`, `multidim-glue-verified/diff/diff_probe.ml:851-860`,
  `multidim-glue-verified/diff/diff_probe.ml:951-952`, `multidim-glue-verified/diff/diff_report.json:1`).
- [C127] Absent: no statement about concrete values for any dom_* transfer except eva_domain_scope and
  memexec_reuse, and none for the cexp transfers; no statement that join or widen is an upper bound in an
  order, that widening terminates, or that a false answer of is_included means anything
  (`multidim-glue-verified/rocq/Extract.v:126-176`, `multidim-glue-verified/rocq/CellMemory.v:3113-3199`).
- [C128] Further obligations left to a caller: hooks built with `api_glue_mk_cm_hc` must satisfy
  `cm_hc_spec` (C26); `cm_filter_ps_hc` needs a well-formed `keep` set (C63); the domain-name test of
  `eva_domain_scope` is not modelled (C114); and base identifiers and variable identifiers must coincide,
  since the referer set of a variable is stored under the base of the same number (C5)
  (`multidim-glue-verified/rocq/CellMemory.v:768-776`, `multidim-glue-verified/rocq/CellMemory.v:2187-2189`,
  `multidim-glue-verified/rocq/MultidimDomain.v:280-281`, `multidim-glue-verified/rocq/CellMemory.v:809-813`).
