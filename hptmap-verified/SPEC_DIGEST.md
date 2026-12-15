# Specification digest: `hptmap-verified`

Written by a session that read the Rocq sources of this stage and the upstream OCaml they model, and
nothing else. A second session then tried to falsify each numbered claim; its verdicts and findings are
in `ledger/review/hptmap-verified.json`. This digest is advisory: no gate reads its prose.

Rocq sources: `hptmap-verified/` at the commit this file was added in.
Upstream: Frama-C `9cc2d1137356293066ac4a708266b283c1e7453f` (read with `git show`, as `upstream:<path>:<line>` below).

Every claim is one bullet `- [Cn] ...` and cites the file and line it was read from. A claim that could
not be read from a file is not written.

## 1. What the stage models

- [C1] The stage models the big-endian Patricia trees of upstream `Hptmap` (type `tree` with constructors
  `Empty`, `Leaf of 'key * 'value * tag` and `Branch of int * mask * tree * tree * tag`) by the Rocq
  inductive `ptree V` with constructors `Empty`, `Leaf : Z -> V -> ptree V` and
  `Branch : Z -> Z -> ptree V -> ptree V -> ptree V`; the Rocq constructors carry no tag field.
  `hptmap-verified/rocq/HptTree.v:21-24` `upstream:src/lib/utils/hptmap.ml:105-112`
- [C2] A Rocq `Branch p b l r` stores a bit index `b` and lookup tests `Z.testbit u b`; an upstream
  `Branch` stores a mask that is a power of two (a single one bit) and lookup tests `id land mask = 0`.
  `hptmap-verified/rocq/HptTree.v:50-51` `upstream:src/lib/utils/hptmap.ml:98-104`
  `upstream:src/lib/utils/hptmap.ml:237-238`
- [C3] Rocq keys are integers `Z` compared with `Z.eqb` at leaves, and the tree is indexed on
  `encode_key k`, a zig-zag encoding (`2k` for `k >= 0`, `-2k-1` for `k < 0`); upstream keys are an
  abstract `Key.t` indexed on `Key.id : t -> int`, which the interface requires to be non-negative and to
  reflect `Key.equal`, and `wrap_Leaf` asserts `Key.id k >= 0`.
  `hptmap-verified/rocq/HptKeyBits.v:16-17` `hptmap-verified/rocq/HptTree.v:46-55`
  `upstream:src/lib/utils/hptmap.mli:31-35` `upstream:src/lib/utils/hptmap.ml:742-745`
- [C4] `mask_prefix u b` is `Z.shiftl (Z.shiftr u (b + 1)) (b + 1)`, which clears bits `0..b`, and
  `match_prefix u p b` is `mask_prefix u b =? p`; upstream `Big_Endian.mask i m = i land (lnot (2*m-1))`
  clears the bit of `m` and every lower bit, and `match_prefix k p m` is `mask k m = p`.
  `hptmap-verified/rocq/HptKeyBits.v:109-113` `upstream:src/lib/utils/hptmap.ml:35-36`
  `upstream:src/lib/utils/hptmap.ml:74-75`
- [C5] `branch_bit p1 p2` is `Z.log2 (Z.lxor p1 p2)`, the index of the highest differing bit; upstream
  `branching_bit` returns the mask of that bit, computed by or-ing right shifts of `p0 lxor p1` and taking
  `(succ v) lsr 1`. `hptmap-verified/rocq/HptKeyBits.v:115-116` `upstream:src/lib/utils/hptmap.ml:43-57`
- [C6] `Extract.v` extracts `hptmap_core_rocq.ml` from 32 Frama-C-called identifiers (`encode_key`,
  `pt_is_empty`, `pt_singleton_hc`, `pt_is_singleton`, `pt_find`, `pt_mem`, `pt_add_hc`, `pt_remove_hc`,
  `pt_replace_hc`, `pt_min_binding`, `pt_filter_hc`, `pt_filter_map_hc`, `pt_map`, `pt_map_hc`,
  `pt_mapi`, `pt_fold`, `pt_cardinal`, `pt_of_list_hc`, `pt_merge_hc`, `pt_join_hc`,
  `pt_generic_join_hc`, `pt_inter_hc`, `pt_inter_with_shape_hc`, `pt_diff_with_shape_hc`,
  `pt_partition_with_shape_hc`, `pt_replace_key_hc`, `decide_fast_inclusion`,
  `decide_fast_intersection`, `pt_binary_predicate`, `pt_compare`, `pt_comp_prefixes` and
  `pt_prefix_match`); `ExtractDiff.v` extracts `hptmap_diff_rocq.ml` for the differential harness under
  the same directives from 96 identifiers, adding the pure variants (`pt_empty`, `pt_singleton`,
  `pt_add`, `pt_remove`, `pt_replace`, `pt_max_binding`, `pt_filter`, `pt_filter_map`, `pt_mapi_hc`,
  `pt_fold_rev`, `pt_to_list`, `pt_of_list`, `pt_generic_merge(_hc)`, `pt_merge`, `pt_join`,
  `pt_generic_join`, `pt_inter`, `pt_diff(_hc)`, `pt_inter_with_shape`, `pt_diff_with_shape`,
  `pt_partition_with_shape`, `pt_widen(_hc)`, `pt_replace_key`, `pt_is_included`, `pt_equal`,
  `pt_intersects`), `decode_key`, the set operations `ps_*`, and the four `*_buggy` defect models
  (`generic_merge` is an internal upstream function, not in the signature).
  `hptmap-verified/rocq/Extract.v:293-325` `hptmap-verified/rocq/ExtractDiff.v:158-254`
  `upstream:src/lib/utils/hptmap_sig.ml:38-206`
  `upstream:src/lib/utils/hptmap_sig.ml:210-375` `upstream:src/lib/utils/hptmap.ml:1038`
- [C7] The set operations `ps_*` model upstream `Hptset.Make`: `pset` is `ptree unit` and every `ps_*`
  operation is defined from a `pt_*` operation, as upstream `Hptset` instantiates `Hptmap.Make` with
  `Datatype.Unit` values. `hptmap-verified/rocq/HptSet.v:11-101` `upstream:src/lib/utils/hptset.ml:104-109`
- [C8] Hash-consing is replaced by a parameter `intern : ptree V -> ptree V` on every `_hc` variant (for
  example `pt_singleton_hc` applies `intern` to the new leaf), and each non-`_hc` operation passes
  `fun x => x`; upstream `wrap_Leaf`/`wrap_Branch` allocate a tag and merge the node into a
  hash-consing table. `hptmap-verified/rocq/HptTree.v:71-76` `hptmap-verified/rocq/HptTree.v:628-633`
  `upstream:src/lib/utils/hptmap.ml:706-763`
- [C9] Physical equality tests are replaced by caller-supplied boolean callbacks `fast_eq` on trees and
  `val_fast_eq` on values, as stated in the header comment of `HptCombine.v`; upstream compares trees and
  values with `==` (for example `idempotent && s == t`).
  `hptmap-verified/rocq/HptCombine.v:6-16` `upstream:src/lib/utils/hptmap.ml:1129`
- [C10] The model has no tags, no compositional booleans and no caches: no Rocq definition takes a
  `cache_type`, a `symmetric` flag or a tag, whereas upstream builds caches per call site and stores a
  tag with a compositional boolean in every non-empty node.
  `hptmap-verified/rocq/HptCombine.v:699-709` `hptmap-verified/rocq/HptCombine.v:747-757`
  `upstream:src/lib/utils/hptmap.ml:80-96` `upstream:src/lib/utils/hptmap.ml:345-412`
- [C11] `Extract.v` contains no identifier named after upstream `iter`, `for_all`, `exists`,
  `find_check_missing`, `find_key`, `to_seq`, `cached_fold`, `fold2_join_heterogeneous`,
  `symmetric_binary_predicate`, `on_singleton`, `cached_map`, `endo_map`, `pretty_prefix`,
  `find_prefix` or `clear_caches`; `ExtractDiff.v` likewise omits all of them except
  `pt_pretty_prefix_match_buggy`, which models only the match test inside `pretty_prefix`.
  `hptmap-verified/rocq/Extract.v:293-325` `hptmap-verified/rocq/ExtractDiff.v:158-254`
  `upstream:src/lib/utils/hptmap_sig.ml:61-206` `upstream:src/lib/utils/hptmap_sig.ml:259-375`
  `upstream:src/lib/utils/hptmap.ml:979-995`
- [C12] Rocq generalises the value types: `pt_mapi`, `pt_map` and `pt_filter_map` map `ptree A` to
  `ptree B`, and `pt_generic_merge_hc` combines `ptree A` and `ptree B` into `ptree C`; upstream `map` and
  `filter_map` have type `... -> t -> t` over the single value type of the functor.
  `hptmap-verified/rocq/HptTreeOps.v:8-9` `hptmap-verified/rocq/HptTreeOps.v:49-57`
  `hptmap-verified/rocq/HptCombine.v:32-41` `upstream:src/lib/utils/hptmap_sig.ml:251-257`
- [C13] Partial upstream functions become total: `pt_find` returns `option V` and `pt_min_binding` /
  `pt_max_binding` return `option (Z * V)`, where upstream `find`, `min_binding` and `max_binding` raise
  `Not_found`. `hptmap-verified/rocq/HptTree.v:54-55` `hptmap-verified/rocq/HptTreeOps.v:287-299`
  `upstream:src/lib/utils/hptmap.ml:226-240` `upstream:src/lib/utils/hptmap.ml:294-304`

## 2. Concretisation

- [C14] For this stage the concretisation of a tree `t` is the finite map `k |-> pt_find k t`, where
  `pt_find k t` is `pt_find_aux k (encode_key k) t`. `hptmap-verified/rocq/HptTree.v:46-55`
- [C15] `Leaf k' v` stands for the map `{k' |-> v}`: lookup compares the raw key with `Z.eqb k k'`, and
  `pt_find_singleton` states `pt_find k' (pt_singleton k v) = if k' =? k then Some v else None`.
  `hptmap-verified/rocq/HptTree.v:49` `hptmap-verified/rocq/HptTreeOps.v:326-328`
- [C16] `Branch p b l r` stands for the lookup of `r` when bit `b` of `encode_key k` is set and of `l`
  otherwise; the prefix `p` is never read by `pt_find_aux`, so on a tree that is not well formed a
  `Leaf k` placed in the subtree that bit `b` of `encode_key k` does not select is unreachable. Upstream
  `find` likewise takes branches without checking the prefix. `hptmap-verified/rocq/HptTree.v:46-52`
  `upstream:src/lib/utils/hptmap.ml:218-240`
- [C17] `pt_mem k t` is defined by matching `pt_find k t` against `Some _`, and `pt_mem_iff` states
  `pt_mem k t = true <-> exists v, pt_find k t = Some v` with no well-formedness premise.
  `hptmap-verified/rocq/HptTree.v:57-61` `hptmap-verified/rocq/HptTreeOps.v:336-337`
- [C18] The meaning determines a well-formed tree: `wf_ne_canonical` and `wf_ptree_canonical` state that
  two well-formed trees with `pt_find k t1 = pt_find k t2` for all `k` are equal (`t1 = t2`).
  `hptmap-verified/rocq/HptTree.v:307-310` `hptmap-verified/rocq/HptTree.v:414-417`
- [C19] Bottom is `Empty`; there is no top: each of the three constructors binds finitely many keys and
  no definition represents a map that binds every key. `hptmap-verified/rocq/HptTree.v:21-24`
- [C20] `Empty` stands for the empty map (`pt_find_aux` returns `None` on it, and `pt_find_empty` states
  `pt_find k pt_empty = None` with no premise), and under well-formedness only `Empty` has an empty
  concretisation: `pt_is_empty_iff` states `wf_ptree t -> (pt_is_empty t = true <-> forall k, pt_find k t = None)`.
  `hptmap-verified/rocq/HptTree.v:48` `hptmap-verified/rocq/HptTreeOps.v:323-324`
  `hptmap-verified/rocq/HptTreeOps.v:345-347`
- [C21] Without well-formedness a non-`Empty` tree can have an empty concretisation: the stage proves that
  its model `hpt01_m2_buggy` has `pt_cardinal` 0, `pt_is_empty` false and is not `wf_ptree`.
  `hptmap-verified/rocq/NegativeWitnesses.v:75-85`
- [C22] For sets, `k` belongs to `s` when `ps_mem k s = true`, with `ps_mem := pt_mem`, and the unaudited
  lemma `ps_mem_find_iff` relates it to `pt_find k s = Some tt`.
  `hptmap-verified/rocq/HptSet.v:26` `hptmap-verified/rocq/HptSet.v:108-112`
- [C23] The list view agrees with the lookup under well-formedness: `pt_to_list_In_iff` states
  `In (k, v) (pt_to_list t) <-> pt_find k t = Some v`. `hptmap-verified/rocq/HptTreeOps.v:408-410`

## 3. Well-formedness

- [C24] The invariant is `wf_ptree t`: either `t = Empty` (`wf_empty`) or `wf_ne t` (`wf_some`); `wf_ne`
  has no case for `Empty`, so `Empty` occurs only at the root of a well-formed tree.
  `hptmap-verified/rocq/HptTree.v:86-109`
- [C25] Clause `wf_leaf`: every `Leaf k v` satisfies `wf_ne` with no condition on `k` or `v`.
  `hptmap-verified/rocq/HptTree.v:87`
- [C26] Clauses on the node itself of `wf_branch`: `0 <= b`, `0 <= p` and `mask_prefix p b = p`, that is
  the bits `0..b` of the prefix are zero; upstream states the same normal form as an assumption in a
  comment. `hptmap-verified/rocq/HptTree.v:88-91` `upstream:src/lib/utils/hptmap.ml:61-73`
- [C27] Clauses on the children of `wf_branch`: both children satisfy `wf_ne` (so neither is `Empty`), and
  `ne_bit l < b` and `ne_bit r < b`, where `ne_bit` is `-1` on a leaf and the stored bit on a branch.
  `hptmap-verified/rocq/HptTree.v:92-95` `hptmap-verified/rocq/HptTree.v:39-44`
- [C28] Prefix and bit clauses of `wf_branch`: `match_prefix (ne_prefix l) p b = true`,
  `match_prefix (ne_prefix r) p b = true`, `Z.testbit (ne_prefix l) b = false` and
  `Z.testbit (ne_prefix r) b = true`, where `ne_prefix` is `encode_key k` on a leaf and the stored
  prefix on a branch. `hptmap-verified/rocq/HptTree.v:96-99` `hptmap-verified/rocq/HptTree.v:32-37`
- [C29] From the clauses the unaudited lemmas `wf_ne_find_l` and `wf_ne_find_r` derive that every key bound
  in `l` (resp. `r`) has `encode_key k` matching `p` at `b` with bit `b` false (resp. true).
  `hptmap-verified/rocq/HptTree.v:146-176`
- [C30] Preservation of the invariant is stated for `pt_add`, `pt_remove`, `pt_replace` and their `_hc`
  variants, `pt_filter`, `pt_filter_map`, `pt_mapi`, `pt_mapi_hc`, `pt_map`, `pt_empty`, `pt_singleton`,
  `pt_of_list` and `pt_of_list_hc`. `hptmap-verified/rocq/Extract.v:16-17`
  `hptmap-verified/rocq/Extract.v:20-21` `hptmap-verified/rocq/Extract.v:24-25`
  `hptmap-verified/rocq/Extract.v:28-34` `hptmap-verified/rocq/Extract.v:40-41`
  `hptmap-verified/rocq/Extract.v:51-52`
- [C31] Preservation is also stated, as a conjunct of the lookup statement, for `pt_generic_merge_hc`,
  `pt_merge_hc`, `pt_join_hc`, `pt_generic_join_hc`, `pt_inter_hc`, `pt_diff_hc`, `pt_widen_hc`,
  `pt_inter_with_shape` and `pt_diff_with_shape`, and separately for `pt_join`, `pt_inter` and `pt_diff`.
  `hptmap-verified/rocq/HptCombine.v:315-316` `hptmap-verified/rocq/HptCombine.v:725-726`
  `hptmap-verified/rocq/HptCombine.v:773-774` `hptmap-verified/rocq/HptCombine.v:873-874`
  `hptmap-verified/rocq/HptCombine.v:921-922` `hptmap-verified/rocq/HptCombine.v:1014-1015`
  `hptmap-verified/rocq/HptPredicates.v:33-34`
  `hptmap-verified/rocq/HptCombine.v:1103-1105` `hptmap-verified/rocq/HptCombine.v:1126-1128`
  `hptmap-verified/rocq/Extract.v:58` `hptmap-verified/rocq/Extract.v:62` `hptmap-verified/rocq/Extract.v:65`
- [C32] For sets, preservation is stated for `ps_empty`, `ps_singleton`, `ps_add`, `ps_remove`,
  `ps_filter`, `ps_of_list`, `ps_union`, `ps_inter` and `ps_diff` (non-`_hc` forms only).
  `hptmap-verified/rocq/HptSet.v:127-145` `hptmap-verified/rocq/HptSet.v:184-187`
  `hptmap-verified/rocq/HptSet.v:206-209` `hptmap-verified/rocq/HptSet.v:228-231`
- [C33] The lookup statements of `pt_add`, `pt_remove` and `pt_replace` assume `wf_ptree t` of their
  input, and the binary statements (merge family, predicates, comparison) assume `wf_ptree` of both inputs.
  `hptmap-verified/rocq/HptTree.v:748-750` `hptmap-verified/rocq/HptTree.v:871-873`
  `hptmap-verified/rocq/HptTree.v:1069-1072`
  `hptmap-verified/rocq/HptCombine.v:315` `hptmap-verified/rocq/HptCombine.v:725`
  `hptmap-verified/rocq/HptPredicates.v:752` `hptmap-verified/rocq/HptPredicates.v:1020`
  `hptmap-verified/rocq/HptLattice.v:561`
- [C34] Statements without a well-formedness premise include `pt_find_mapi`, `pt_find_map`, `pt_mem_iff`,
  `pt_cardinal_length`, `pt_fold_to_list`, `wf_pt_of_list`, `pt_find_of_list` and `wf_pt_replace_key`.
  `hptmap-verified/rocq/HptTreeOps.v:252-253` `hptmap-verified/rocq/HptTreeOps.v:258-259`
  `hptmap-verified/rocq/HptTreeOps.v:336-337`
  `hptmap-verified/rocq/HptTreeOps.v:389-390` `hptmap-verified/rocq/HptTreeOps.v:398-400`
  `hptmap-verified/rocq/HptTreeOps.v:559-560` `hptmap-verified/rocq/HptTreeOps.v:582-583`
  `hptmap-verified/rocq/HptPredicates.v:532-534`
- [C35] `pt_of_list` and `pt_replace_key` need no input invariant because both start from `Empty`: the
  first adds the list bindings with `pt_add_hc`, the second folds `pt_add_with_hc` over `t` into `Empty`.
  `hptmap-verified/rocq/HptTreeOps.v:311-319` `hptmap-verified/rocq/HptPredicates.v:502-508`

## 4. Top-level statements

For each exported operation, one line: the statement audited by `Print Assumptions`, its shape
(over-approximation, under-approximation, exact equation, well-formedness only, none), and its premises
beyond well-formedness. Below, "audited" means that the statement is named by a `Print Assumptions` line
of `Extract.v`; nothing was built for this digest.

- [C36] `encode_key`, `decode_key`: no audited statement (no `HptKeyBits` name is listed); the unaudited
  lemmas `encode_key_nonneg`, `decode_encode_key`, `encode_decode_key` (for `0 <= u`) and
  `encode_key_inj` relate them. `hptmap-verified/rocq/HptKeyBits.v:22-79`
  `hptmap-verified/rocq/Extract.v:14-146`
- [C37] `pt_empty`, `pt_singleton`: `wf_pt_empty`, `pt_find_empty`, `wf_pt_singleton` and
  `pt_find_singleton`, exact equations, no premise; `pt_singleton_hc` has no statement.
  `hptmap-verified/rocq/HptTreeOps.v:323-334` `hptmap-verified/rocq/HptTree.v:71-73`
  `hptmap-verified/rocq/Extract.v:38-41`
- [C38] `pt_is_empty`: `pt_is_empty_iff`, a boolean characterisation by lookups, premise `wf_ptree t`.
  `hptmap-verified/rocq/HptTreeOps.v:345-347` `hptmap-verified/rocq/Extract.v:43`
- [C39] `pt_is_singleton`: `pt_is_singleton_iff`, structural equality `pt_is_singleton t = Some (k, v) <-> t = pt_singleton k v`;
  its premise `wf_ptree t` is introduced as `Hwf` and not used by the proof.
  `hptmap-verified/rocq/HptTreeOps.v:360-367` `hptmap-verified/rocq/Extract.v:44`
- [C40] `pt_find`: no statement of its own; it is the concretisation, and the audited
  `wf_ne_canonical` / `wf_ptree_canonical` are stated over it. `pt_mem`: `pt_mem_iff`, exact boolean
  characterisation, no premise. `hptmap-verified/rocq/Extract.v:14-15` `hptmap-verified/rocq/Extract.v:42`
  `hptmap-verified/rocq/HptTreeOps.v:336-337`
- [C41] `pt_add`, `pt_add_hc`, `pt_remove`, `pt_remove_hc`, `pt_replace`, `pt_replace_hc`: `wf_pt_*` and
  `pt_find_*` for each, exact equations `pt_find k' (pt_add k v t) = if k' =? k then Some v else pt_find k' t`,
  `pt_find k' (pt_remove k t) = if k' =? k then None else pt_find k' t` and
  `pt_find k' (pt_replace f k t) = if k' =? k then f (pt_find k t) else pt_find k' t`, premise `wf_ptree t`.
  `hptmap-verified/rocq/HptTree.v:726-753` `hptmap-verified/rocq/HptTree.v:849-876`
  `hptmap-verified/rocq/HptTree.v:1045-1075` `hptmap-verified/rocq/Extract.v:16-27`
- [C42] `pt_min_binding`, `pt_max_binding`: `pt_min_binding_spec` / `pt_max_binding_spec`: under
  `wf_ptree t`, `None` implies `t = Empty`, and `Some (k, v)` implies `pt_find k t = Some v` and
  `encode_key k <= encode_key k'` (resp. `>=`) for every bound `k'`; the order is on `encode_key`, not on `Z`.
  `hptmap-verified/rocq/HptTreeOps.v:480-487` `hptmap-verified/rocq/HptTreeOps.v:515-522`
  `hptmap-verified/rocq/Extract.v:49-50`
- [C43] `pt_filter`, `pt_filter_map`: `wf_pt_filter`, `pt_find_filter`, `wf_pt_filter_map` and
  `pt_find_filter_map`, exact equations, premise `wf_ptree t`; `pt_filter_hc` and `pt_filter_map_hc`
  have no audited statement, only the unaudited lemmas `pt_filter_hc_wf_and_find` and
  `pt_filter_map_hc_wf_and_find`. `hptmap-verified/rocq/HptTreeOps.v:177-189`
  `hptmap-verified/rocq/HptTreeOps.v:113-136` `hptmap-verified/rocq/HptTreeOps.v:59-68`
  `hptmap-verified/rocq/Extract.v:28-31`
- [C44] `pt_mapi`, `pt_mapi_hc`, `pt_map`: `wf_pt_mapi(_hc)`, `pt_find_mapi(_hc)`, `wf_pt_map` and
  `pt_find_map`, exact equations `pt_find k (pt_mapi f t) = option_map (f k) (pt_find k t)` and
  `pt_find k (pt_map f t) = option_map f (pt_find k t)`; the lookup statements have no `wf` premise.
  `pt_map_hc` has no statement naming it and is defined as `pt_mapi_hc intern (fun _ v => f v)`.
  `hptmap-verified/rocq/HptTreeOps.v:217-262` `hptmap-verified/rocq/HptTreeOps.v:52-54`
  `hptmap-verified/rocq/Extract.v:32-37`
- [C45] `pt_fold`: `pt_fold_to_list`, exact equation with `fold_left` over `pt_to_list t`, no premise;
  `pt_fold_rev` has no statement. `hptmap-verified/rocq/HptTreeOps.v:398-400`
  `hptmap-verified/rocq/HptTreeOps.v:273-278` `hptmap-verified/rocq/Extract.v:46`
- [C46] `pt_cardinal`: `pt_cardinal_length`, `pt_cardinal t = length (pt_to_list t)`, no premise; no
  statement equates it directly with the number of bound keys.
  `hptmap-verified/rocq/HptTreeOps.v:389-390` `hptmap-verified/rocq/Extract.v:45`
- [C47] `pt_to_list`: `pt_to_list_In_iff` (membership, premise `wf_ptree t`) and `pt_to_list_sorted`
  (`sorted_encoded`: strictly increasing `encode_key` along the list, premise `wf_ptree t`).
  `hptmap-verified/rocq/HptTreeOps.v:408-410` `hptmap-verified/rocq/HptTreeOps.v:432-438`
  `hptmap-verified/rocq/HptTreeOps.v:460-461` `hptmap-verified/rocq/Extract.v:47-48`
- [C48] `pt_of_list`, `pt_of_list_hc`: `wf_pt_of_list(_hc)` and `pt_find_of_list(_hc)`, exact equation
  `pt_find k (pt_of_list l) = assoc_find k l`, where `assoc_find` returns the first binding of `k` in `l`.
  `hptmap-verified/rocq/HptTreeOps.v:550-583` `hptmap-verified/rocq/Extract.v:51-54`
- [C49] `pt_generic_merge_hc`: `pt_generic_merge_hc_spec`, well-formedness and exact equation
  `pt_find k (pt_generic_merge_hc t1 t2) = merge_spec f_left f_right decide_both k (pt_find k t1) (pt_find k t2)`,
  under premises that `on_left` / `on_right` preserve `wf_ptree` and realise `f_left` / `f_right`
  pointwise on every well-formed tree, and that every result returned by `fast_same` satisfies the same
  equation. `hptmap-verified/rocq/HptCombine.v:299-318` `hptmap-verified/rocq/HptCombine.v:20-30`
  `hptmap-verified/rocq/Extract.v:55`
- [C50] `pt_generic_merge` and `pt_merge` (non-`_hc`): no statement names them; they are defined as the
  `_hc` forms applied to `fun x => x`. `hptmap-verified/rocq/HptCombine.v:650-656`
  `hptmap-verified/rocq/HptCombine.v:711-717`
- [C51] `pt_merge_hc`: `pt_merge_hc_spec`, well-formedness and exact equation with
  `merge_spec (hea_spec ea_left) (hea_spec ea_right) decide_both`, premises `fast_eq` soundness and
  `idempotent = true -> forall k v, decide_both k v v = Some v`.
  `hptmap-verified/rocq/HptCombine.v:719-729` `hptmap-verified/rocq/HptCombine.v:677-682`
  `hptmap-verified/rocq/Extract.v:56`
- [C52] `pt_join`, `pt_join_hc`: `pt_join_hc_spec`, `wf_pt_join`, `pt_find_join`, exact equation (union of
  the bindings, `Some (decide k v1 v2)` on shared keys), premises `fast_eq` and `val_fast_eq` soundness
  and `forall k v, decide k v v = v`. `hptmap-verified/rocq/HptCombine.v:766-781`
  `hptmap-verified/rocq/HptCombine.v:817-843` `hptmap-verified/rocq/Extract.v:57-59`
- [C53] `pt_generic_join_hc`: `pt_generic_join_hc_spec`, well-formedness and exact equation
  `pt_find k (pt_generic_join_hc ... t1 t2) = match pt_find k t1, pt_find k t2 with None, None => None | o1, o2 => decide k o1 o2 end`,
  premises `intern = id`, `fast_eq` soundness and
  `idempotent = true -> forall k v, decide k (Some v) (Some v) = Some v`. `pt_generic_join` (non-`_hc`)
  has no statement naming it and is defined as `pt_generic_join_hc (fun x => x)`.
  `hptmap-verified/rocq/HptCombine.v:849-879` `hptmap-verified/rocq/Extract.v:60`
- [C54] `pt_inter`, `pt_inter_hc`: `pt_inter_hc_spec`, `wf_pt_inter`, `pt_find_inter`, exact equation
  (`decide k v1 v2` when both are bound, `None` otherwise), premises `fast_eq` and `val_fast_eq` soundness
  and `forall k v, decide k v v = Some v`. `hptmap-verified/rocq/HptCombine.v:914-927`
  `hptmap-verified/rocq/HptCombine.v:963-987` `hptmap-verified/rocq/Extract.v:61-63`
- [C55] `pt_diff`, `pt_diff_hc`: `pt_diff_hc_spec`, `wf_pt_diff`, `pt_find_diff`, exact equation
  (`None` where `t2` binds `k`, else `pt_find k t1`), premise `fast_eq` soundness only.
  `hptmap-verified/rocq/HptCombine.v:1010-1020` `hptmap-verified/rocq/HptCombine.v:1049-1063`
  `hptmap-verified/rocq/Extract.v:64-66`
- [C56] `pt_inter_with_shape`, `pt_diff_with_shape`: `pt_inter_with_shape_spec` /
  `pt_diff_with_shape_spec`, well-formedness and exact equation, no premise beyond `wf` of both inputs;
  `pt_inter_with_shape_hc`, `pt_diff_with_shape_hc`, `pt_partition_with_shape` and
  `pt_partition_with_shape_hc` have no statement.
  `hptmap-verified/rocq/HptCombine.v:1103-1107` `hptmap-verified/rocq/HptCombine.v:1126-1130`
  `hptmap-verified/rocq/HptCombine.v:1071-1101` `hptmap-verified/rocq/Extract.v:67-68`
- [C57] `pt_widen_hc`: `pt_widen_hc_spec`, well-formedness and a lookup statement that is exact on keys
  bound on one side only and a disjunction on shared keys (`Some (widen_val k v1 v2)`, or `v1 = v2` and
  `Some v1`), premises `fast_eq` and `val_fast_eq` soundness, no idempotence premise.
  `hptmap-verified/rocq/HptPredicates.v:27-43` `hptmap-verified/rocq/Extract.v:69`
- [C58] `pt_widen`: no lookup statement names it; `pt_widen_upper_l` / `pt_widen_upper_r` state that
  `t1` (resp. `t2`) is included in `pt_widen ... t1 t2`, premises `fast_eq` and `val_fast_eq` soundness,
  `val_le` reflexive and `val_le v1 (widen_val k v1 v2)` (resp. `v2`), and `wf_ptree` of both inputs.
  `hptmap-verified/rocq/HptLattice.v:419-454`
  `hptmap-verified/rocq/Extract.v:94-95`
- [C59] `pt_replace_key`, `pt_replace_key_hc`: `wf_pt_replace_key(_hc)`, well-formedness only; no
  statement gives the lookups of the result, and the statements have no premise on `shape` or `t`.
  `hptmap-verified/rocq/HptPredicates.v:514-534` `hptmap-verified/rocq/Extract.v:70-71`
- [C60] `pt_binary_predicate`: `pt_binary_predicate_spec`, `pt_binary_predicate t1 t2 = true <-> pred_point_spec ...`,
  under premises that `decide_left` / `decide_right` characterise the universal or existential predicate
  on every well-formed tree and that `FD_True` / `FD_False` from `decide_fast` imply / refute it.
  `hptmap-verified/rocq/HptPredicates.v:735-754` `hptmap-verified/rocq/HptPredicates.v:556-579`
  `hptmap-verified/rocq/Extract.v:72`
- [C61] `pt_is_included`: `pt_is_included_iff`, result `true` iff every binding `k |-> v1` of `t1` has a
  binding `k |-> v2` in `t2` with `val_le v1 v2 = true`, premises `fast_eq` / `val_fast_eq` soundness and
  `val_le` reflexive; the order laws `pt_is_included_refl`, `_antisym`, `_trans`, `_empty` are also
  listed; its exported helper `decide_fast_inclusion` has no standalone statement and is unfolded inside
  `pt_is_included_iff`. `hptmap-verified/rocq/HptPredicates.v:1013-1023`
  `hptmap-verified/rocq/HptPredicates.v:993-999` `hptmap-verified/rocq/HptLattice.v:15-90`
  `hptmap-verified/rocq/Extract.v:73` `hptmap-verified/rocq/Extract.v:76-79`
- [C62] `pt_equal`: `pt_equal_iff`, result `true` iff `t1 = t2` (Rocq equality), premises `fast_eq` and
  `val_fast_eq` soundness and `val_eq v1 v2 = true <-> v1 = v2`; `pt_intersects`: `pt_intersects_iff`, result `true` iff some key is
  bound in both trees, premise `fast_eq` soundness (its exported helper `decide_fast_intersection` has no
  standalone statement and is unfolded inside `pt_intersects_iff`). `hptmap-verified/rocq/HptPredicates.v:1065-1073`
  `hptmap-verified/rocq/HptPredicates.v:1105-1127` `hptmap-verified/rocq/Extract.v:74-75`
- [C63] `pt_compare`: `pt_compare_eq_iff`, `pt_compare_antisym`, `pt_compare_trans`, order laws only
  (`Eq` iff equal trees, antisymmetry, transitivity of `Lt`), premises `fast_eq` soundness and
  properties of `val_cmp`; no statement relates
  the order to lookups or to upstream `compare`. `hptmap-verified/rocq/HptLattice.v:556-621`
  `hptmap-verified/rocq/Extract.v:99-101`
- [C64] Lattice laws listed for `pt_join` (`_comm`, `_assoc`, `_idem`, `_empty_l`, `_empty_r`,
  `_upper_l`, `_upper_r`, `_lub`), `pt_inter` (`_comm`, `_assoc`, `_idem`, `_lower_l`, `_lower_r`, `_glb`)
  and `pt_diff` (`_self_empty`, `_disjoint`, `_included`) are Rocq equalities or inclusions derived from
  the lookup equations, each with extra premises on `decide` or `val_le`.
  `hptmap-verified/rocq/HptLattice.v:99-415` `hptmap-verified/rocq/HptLattice.v:471-506`
  `hptmap-verified/rocq/Extract.v:80-93` `hptmap-verified/rocq/Extract.v:96-98`
- [C65] `ps_empty`, `ps_singleton`, `ps_add`, `ps_remove`, `ps_filter`: `wf_ps_*` and `ps_mem_*`, exact
  boolean equations (`ps_mem_add` is `orb (k' =? k) (ps_mem k' s)`, `ps_mem_remove` is
  `andb (negb (k' =? k)) (ps_mem k' s)`); premise `wf_pset s` for add, remove and filter.
  `hptmap-verified/rocq/HptSet.v:127-182` `hptmap-verified/rocq/Extract.v:103-113`
- [C66] `ps_union`, `ps_inter`, `ps_diff`: `wf_ps_*` and `ps_mem_*` (`orb`, `andb`, `andb .. (negb ..)`),
  premise `fast_eq` soundness; `ps_union` and `ps_inter` also have `_comm`, `_assoc`, `_idem`.
  `hptmap-verified/rocq/HptSet.v:184-246` `hptmap-verified/rocq/HptSet.v:304-358`
  `hptmap-verified/rocq/Extract.v:114-119` `hptmap-verified/rocq/Extract.v:124-129`
- [C67] `ps_subset`, `ps_intersects`, `ps_equal`: `ps_subset_iff` (inclusion of members),
  `ps_intersects_iff` (a common member), `ps_equal_iff` (`s1 = s2`), plus `ps_subset_refl`, `_antisym`,
  `_trans`; each has the premises `fast_eq` soundness and `wf_pset` of its inputs.
  `hptmap-verified/rocq/HptSet.v:248-287` `hptmap-verified/rocq/HptSet.v:360-386`
  `hptmap-verified/rocq/Extract.v:120-122` `hptmap-verified/rocq/Extract.v:130-132`
- [C68] `ps_elements`: `ps_elements_In_iff`, membership only, premise `wf_pset s`; no statement gives
  the order of the list. `ps_of_list`: `wf_ps_of_list`, well-formedness only; no statement gives its
  members. `hptmap-verified/rocq/HptSet.v:289-291` `hptmap-verified/rocq/HptSet.v:142`
  `hptmap-verified/rocq/Extract.v:108` `hptmap-verified/rocq/Extract.v:123`
- [C69] `ps_mem`: defined as `pt_mem`; the audited `wf_pset_canonical` states that two well-formed sets
  with the same `ps_mem` are equal. `hptmap-verified/rocq/HptSet.v:26` `hptmap-verified/rocq/HptSet.v:114-117`
  `hptmap-verified/rocq/Extract.v:102`
- [C70] Set operations with no statement: `ps_is_empty`, `ps_is_singleton`, `ps_compare`, `ps_cardinal`,
  `ps_min_elt`, `ps_max_elt`, `ps_fold`, `ps_fold_rev`, and every `ps_*_hc` variant (`ps_singleton_hc`,
  `ps_add_hc`, `ps_remove_hc`, `ps_union_hc`, `ps_inter_hc`, `ps_diff_hc`, `ps_filter_hc`, `ps_of_list_hc`).
  `hptmap-verified/rocq/HptSet.v:16-24` `hptmap-verified/rocq/HptSet.v:62-98`
  `hptmap-verified/rocq/Extract.v:102-132`
- [C71] `pt_comp_prefixes`, `pt_prefix_match`: `pt_comp_prefixes_match_iff` (exact boolean equation
  `pt_prefix_match k (pt_comp_prefixes t1 t2) = (pt_prefix_match k (pt_root_prefix t1) && pt_prefix_match k (pt_root_prefix t2))`
  for any well-formed `t1`, `t2` and key `k`) and `pt_comp_prefixes_self` (`pt_comp_prefixes t t = pt_root_prefix t`
  under `wf_ptree t`), together with `fixed_hptmap_prefix_match_satisfies_spec` (closed computation on two
  singletons with key 1) and `companion_hptmap_pretty_prefix_values` (for two singletons with the same key `k`,
  `pt_prefix_match k` of their prefix is `true`).
  `hptmap-verified/rocq/NegativeWitnesses.v:251-277` `hptmap-verified/rocq/NegativeWitnesses.v:324-326`
  `hptmap-verified/rocq/Extract.v:143-146`
- [C72] `pt_replace_buggy`, `pt_replace_key_buggy`, `pt_initial_values_buggy`,
  `pt_pretty_prefix_match_buggy`: only the `refute_buggy_*` theorems, statements about the stage's own
  models on fixed inputs (computed values, and for HPT-01 also `~ wf_ptree`). `hptmap-verified/rocq/NegativeWitnesses.v:75-85`
  `hptmap-verified/rocq/NegativeWitnesses.v:149-154` `hptmap-verified/rocq/NegativeWitnesses.v:186-190`
  `hptmap-verified/rocq/NegativeWitnesses.v:245-249` `hptmap-verified/rocq/Extract.v:133-142`
- [C73] Every `_hc` statement carries the premise `forall x, intern x = x`, so it says nothing about an
  `intern` that returns a different tree. `hptmap-verified/rocq/HptTree.v:726-727`
  `hptmap-verified/rocq/HptTreeOps.v:217-220` `hptmap-verified/rocq/HptCombine.v:299-301`
  `hptmap-verified/rocq/HptCombine.v:719-722` `hptmap-verified/rocq/HptPredicates.v:27-30`
  `hptmap-verified/rocq/HptPredicates.v:514-516`
- [C74] The soundness premises on the callbacks are `fast_eq a b = true -> forall k, pt_find k a = pt_find k b`
  and `val_fast_eq v1 v2 = true -> v1 = v2`; both hold for the constant function `fun _ _ => false`.
  `hptmap-verified/rocq/HptCombine.v:770-771`
- [C75] Premises that restrict the combining functions: `decide k v v = v` for `pt_join`,
  `decide k v v = Some v` for `pt_inter`, `val_le` reflexive for inclusion, `val_eq` and `val_cmp`
  reflecting Rocq equality for `pt_equal` and `pt_compare`.
  `hptmap-verified/rocq/HptCombine.v:772` `hptmap-verified/rocq/HptCombine.v:920`
  `hptmap-verified/rocq/HptPredicates.v:1019` `hptmap-verified/rocq/HptPredicates.v:1071`
  `hptmap-verified/rocq/HptLattice.v:560`
- [C76] The lattice laws add premises that restrict `decide`: commutativity and associativity for
  `pt_join_comm` / `pt_join_assoc`, upper-bound and least-upper-bound properties of `decide` with respect
  to `val_le` for `pt_join_upper_*` / `pt_join_lub`, and for `pt_inter_glb` that `decide k v1 v2` is
  `Some m` above every common lower bound. `hptmap-verified/rocq/HptLattice.v:106`
  `hptmap-verified/rocq/HptLattice.v:128` `hptmap-verified/rocq/HptLattice.v:203`
  `hptmap-verified/rocq/HptLattice.v:249` `hptmap-verified/rocq/HptLattice.v:395-396`
- [C77] The only section-local declarations are the `Context` / `Variable` lines of sections
  `GenericMerge` (`intern`, `fast_same`, `on_left`, `on_right`, `decide_both`) and `BinaryPredicate`
  (`mode`, `decide_fast`, `decide_both`, `decide_left`, `decide_right`); they are constrained only through
  the premises of `pt_generic_merge_hc_spec` and `pt_binary_predicate_spec`.
  `hptmap-verified/rocq/HptCombine.v:32-38` `hptmap-verified/rocq/HptPredicates.v:581-587`
  `hptmap-verified/rocq/HptCombine.v:301-314` `hptmap-verified/rocq/HptPredicates.v:737-751`

## 5. Fidelity to upstream

- [C78] `pt_find_aux` is a transcription of upstream `find` (dispatch on the bit without prefix check,
  key equality at the leaf), returning `None` where upstream raises `Not_found`.
  `hptmap-verified/rocq/HptTree.v:46-52` `upstream:src/lib/utils/hptmap.ml:226-240`
- [C79] `pt_add_aux` is a transcription of upstream `add` with `intern` in place of `wrap_Leaf` /
  `wrap_Branch`, except that the upstream `Unchanged` shortcut (same key and `d == d0`) is absent.
  `hptmap-verified/rocq/HptTree.v:613-626` `upstream:src/lib/utils/hptmap.ml:789-811`
- [C80] `join_ne_hc` is a transcription of upstream `join` (branch at the highest differing bit, prefix
  masked from the first argument, first tree on the side of its bit).
  `hptmap-verified/rocq/HptTree.v:442-448` `upstream:src/lib/utils/hptmap.ml:773-780`
- [C81] `pt_remove_aux` is a paraphrase of upstream `remove`: it rebuilds each branch with `mk_branch_hc`,
  which drops an `Empty` child, where upstream matches `Empty` explicitly, returns the original node when
  the child is physically unchanged and returns the whole map on `Not_found`.
  `hptmap-verified/rocq/HptTree.v:757-768` `hptmap-verified/rocq/HptTree.v:431-437`
  `upstream:src/lib/utils/hptmap.ml:828-866`
- [C82] `pt_replace_aux` differs from upstream `replace` at branches: it uses `mk_branch_hc`, where
  upstream calls `wrap_Branch p m (add t0) t1`, which keeps an `Empty` child when `f (Some d0) = None`;
  the stage records this with the model `pt_replace_buggy` and the witness `refute_buggy_hptmap_replace`.
  `hptmap-verified/rocq/HptTree.v:904-908` `upstream:src/lib/utils/hptmap.ml:889-892`
  `hptmap-verified/rocq/NegativeWitnesses.v:23-56` `hptmap-verified/rocq/NegativeWitnesses.v:75-85`
- [C83] `pt_filter_hc` follows upstream `filter` except for its argument: the Rocq predicate takes the key
  and the value (`Z -> V -> bool`), upstream `filter` takes the key only.
  `hptmap-verified/rocq/HptTreeOps.v:26-35` `upstream:src/lib/utils/hptmap_sig.ml:248`
  `upstream:src/lib/utils/hptmap.ml:933-943`
- [C84] `pt_filter_map_hc` is a transcription of upstream `filter_map` without the physical-sharing
  checks (`data == data'`, `tree0' == tree0`). `hptmap-verified/rocq/HptTreeOps.v:8-21`
  `upstream:src/lib/utils/hptmap.ml:960-974`
- [C85] `pt_mapi_hc` has the recursion of upstream `from_shape` (new leaf `f key value`, every branch
  rebuilt), and `pt_map` is `pt_mapi` ignoring the key, where upstream `map` keeps the original node when
  `data == data'`. `hptmap-verified/rocq/HptTreeOps.v:40-57` `upstream:src/lib/utils/hptmap.ml:1031-1035`
  `upstream:src/lib/utils/hptmap.ml:945-958`
- [C86] `pt_fold`, `pt_fold_rev`, `pt_cardinal`, `pt_min_binding`, `pt_max_binding`, `pt_is_empty` and
  `pt_is_singleton` are transcriptions of the upstream functions of the same name (left subtree first in
  `fold`, right first in `fold_rev`). `hptmap-verified/rocq/HptTreeOps.v:266-299`
  `hptmap-verified/rocq/HptTree.v:65-82` `upstream:src/lib/utils/hptmap.ml:192-216`
  `upstream:src/lib/utils/hptmap.ml:294-336`
- [C87] `pt_mem` is another algorithm than upstream `mem`: it goes through `pt_find`, which never checks
  the prefix, where upstream `Hptmap.mem` checks `match_prefix id prefix mask` at every branch; upstream
  `Hptset.mem`, like `pt_mem`, goes through `find`.
  `hptmap-verified/rocq/HptTree.v:57-61` `upstream:src/lib/utils/hptmap.ml:279-292`
  `upstream:src/lib/utils/hptset.ml:124`
- [C88] The `Branch`/`Branch` cases of `pt_generic_merge_hc` follow upstream `merge_branches` (equal
  prefix and bit; `b2 < b1` with `p2` under `p1`; `b1 < b2` with `p1` under `p2`; disjoint prefixes),
  with `b2 <? b1` for `Big_Endian.shorter m n`. `hptmap-verified/rocq/HptCombine.v:73-87`
  `upstream:src/lib/utils/hptmap.ml:1143-1171` `upstream:src/lib/utils/hptmap.ml:40`
- [C89] The interface of `pt_generic_merge_hc` paraphrases upstream `generic_merge`: a `fast_same`
  function returning an optional result replaces `idempotent` with `s == t`; `decide_both` has type
  `Z -> A -> B -> option C` where upstream it has type `key -> v -> t -> v -> t -> t` and receives the two
  leaves; there are no `cache`, `symmetric` and `increasing` parameters, and `mk_branch_hc` /
  `join_opt_hc` always test for `Empty`, where upstream skips that test when `increasing` holds.
  `hptmap-verified/rocq/HptCombine.v:34-47` `upstream:src/lib/utils/hptmap.ml:1038-1074`
- [C90] `pt_merge_hc` paraphrases upstream `merge`: its fast path is guarded by `idempotent && fast_eq a b`
  as upstream guards by `idempotent && s == t`, and `HEA_Neutral` / `HEA_Absorbing` / `HEA_Traversing`
  mirror `Neutral` / `Absorbing` / `Traversing` with `filter_map`.
  `hptmap-verified/rocq/HptCombine.v:660-709` `upstream:src/lib/utils/hptmap.ml:1175-1195`
- [C91] Candidate: `pt_join` and `pt_inter` have no `idempotent` parameter; they return the first tree
  whenever `fast_eq a b` holds and the first value whenever `val_fast_eq v1 v2` holds, where upstream
  `join` / `inter` take these shortcuts only under `~idempotent:true` and otherwise call `decide` on every
  shared key; the statements exclude the difference by requiring an idempotent `decide`.
  `hptmap-verified/rocq/HptCombine.v:747-757` `hptmap-verified/rocq/HptCombine.v:895-905`
  `upstream:src/lib/utils/hptmap.ml:1101` `upstream:src/lib/utils/hptmap.ml:1129`
  `upstream:src/lib/utils/hptmap.ml:1208-1228`
- [C92] Candidate: `pt_generic_join` takes `decide : Z -> option V -> option V -> option V` and applies a
  `filter_map` to subtrees present on one side, so a binding can disappear; upstream `generic_join` takes
  `decide : key -> v option -> v option -> v`, uses `endo_map` on such subtrees and `~increasing:true`.
  `hptmap-verified/rocq/HptCombine.v:849-858` `upstream:src/lib/utils/hptmap_sig.ml:305-310`
  `upstream:src/lib/utils/hptmap.ml:1197-1206`
- [C93] `pt_diff` has no counterpart in the `Hptmap` signatures; the set operation it serves,
  `Hptset.diff`, is upstream `merge` with `Neutral` / `Absorbing` and `~idempotent:false`, whereas
  `pt_diff_hc` returns `Empty` whenever `fast_eq a b` holds.
  `hptmap-verified/rocq/HptCombine.v:995-1003` `upstream:src/lib/utils/hptset.ml:188-196`
  `upstream:src/lib/utils/hptmap_sig.ml:210-375`
- [C94] `pt_inter_with_shape`, `pt_diff_with_shape` and `pt_partition_with_shape` are another algorithm
  than upstream: the first two are instances of `pt_generic_merge_hc` and the partition is the pair of two
  separate traversals, whereas upstream `merge_with_shape` uses `find`, `remove` and `mem`, and
  `partition_with_shape` computes both results in one traversal.
  `hptmap-verified/rocq/HptCombine.v:1071-1101` `upstream:src/lib/utils/hptmap.ml:1232-1319`
- [C95] Candidate: `pt_replace_key` is another algorithm with another type: it folds `pt_add_with_hc`
  over `t` and returns a tree, whereas upstream `replace_key` partitions the map, rebuilds the
  intersection with `fold2_join_heterogeneous`, joins it with the rest and returns `bool * t`, the boolean
  telling whether the map changed; no Rocq definition returns that boolean.
  `hptmap-verified/rocq/HptPredicates.v:492-512` `upstream:src/lib/utils/hptmap.ml:1321-1337`
  `upstream:src/lib/utils/hptmap_sig.ml:265-273`
- [C96] `pt_replace_key` calls `decide k' v0 v` with `v0` the value already accumulated for `k'` and `v`
  the value of the binding being folded, in `pt_fold` order; the upstream documentation does not fix the
  argument order. The stage's model of the upstream behaviour (HPT-02) is `pt_replace_key_buggy`, with
  `refute_buggy_hptmap_replace_key` (results 10 and -70) against `fixed_hptmap_replace_key_satisfies_spec`
  (results 20 and 70). `hptmap-verified/rocq/HptPredicates.v:492-508`
  `hptmap-verified/rocq/NegativeWitnesses.v:128-163` `upstream:src/lib/utils/hptmap_sig.ml:265-273`
- [C97] Candidate: the HPT-02 model `pt_join_buggy_sym_idem` swaps its arguments when `pt_compare` of the
  two trees is `Gt`, and the stage's comment attributes the flip to a normalisation by tree comparison;
  upstream `replace_key` uses `NoCache`, for which `make_binary_cache` applies the function directly, and
  joins with `~symmetric:true`, under which `merge_leaf` passes `decide_both` unswapped and calls it as
  `decide_both key data' tree data leaf`, the value of the non-leaf side first, which `join` passes to
  `decide` in that order. The swap rule is not a transcription of those lines. A separating input, read
  by hand and recorded by no theorem: with the values exchanged (`t = {0 -> 30, 2 -> 100}`, shape
  `{0 -> 2}`, `decide k v1 v2 = v1 - v2`), the model computes `-70` (the leaves compare `30 < 100`, so it
  does not swap), while the cited upstream lines join the singleton `2 -> 30` (left, from the shape
  partition) with `2 -> 100` (right) and call `decide 2 100 30 = 70`.
  `hptmap-verified/rocq/NegativeWitnesses.v:120-143` `upstream:src/lib/utils/hptmap.ml:1322`
  `upstream:src/lib/utils/hptmap.ml:1327-1337` `upstream:src/lib/utils/hptmap.ml:383-386`
  `upstream:src/lib/utils/hptmap.ml:1286-1290` `upstream:src/lib/utils/hptmap.ml:1128-1135`
  `upstream:src/lib/utils/hptmap.ml:1083-1104` `upstream:src/lib/utils/hptmap.ml:1208-1212`
- [C98] `pt_binary_predicate` paraphrases upstream `make_binary_predicate` with another interface:
  subtree-level `decide_left` / `decide_right` replace the per-binding `decide_fst` / `decide_snd`, and
  `decide_fast` is consulted at every recursive call as in upstream `aux'`; its helpers
  `decide_fast_inclusion` and `decide_fast_intersection` are transcriptions of the upstream functions
  with `fast_eq` for `==`.
  `hptmap-verified/rocq/HptPredicates.v:583-596` `upstream:src/lib/utils/hptmap.ml:493-561`
  `upstream:src/lib/utils/hptmap_sig.ml:152-159` `hptmap-verified/rocq/HptPredicates.v:993-999`
  `hptmap-verified/rocq/HptPredicates.v:1105-1111` `upstream:src/lib/utils/hptmap.ml:485-491`
- [C99] Candidate: in the leaf-against-branch cases `pt_binary_predicate` tests `match_prefix` and then
  bit `b`, and otherwise combines the two sides as disjoint; upstream tests `i < p+m` with no prefix check
  and descends into one subtree; leaves are compared with `Z.eqb k1 k2` in Rocq and `Key.id k1 = Key.id k2`
  upstream. `hptmap-verified/rocq/HptPredicates.v:598-614` `upstream:src/lib/utils/hptmap.ml:522-537`
- [C100] `pt_equal` is another algorithm than upstream `equal`, which is `( == )`: it traverses both trees
  with `pt_binary_predicate`, and `pt_equal_iff` relates it to Rocq equality, not to physical equality.
  `hptmap-verified/rocq/HptPredicates.v:1053-1063` `upstream:src/lib/utils/hptmap.ml:152`
- [C101] Candidate: `pt_compare` orders two branches by prefix, bit, left subtree and right subtree,
  whereas upstream `compare_v` orders two branches by their tags, which depend on node creation order; the
  two orders can differ on `Branch`/`Branch` pairs and no witness records it.
  `hptmap-verified/rocq/HptPredicates.v:1174-1186` `upstream:src/lib/utils/hptmap.ml:164-167`
- [C102] Candidate: `ps_elements` lists the members in increasing `encode_key` order (`map fst` of
  `pt_to_list`, sorted by `pt_to_list_sorted`), whereas upstream `Hptset.elements` conses each element
  during an increasing `fold` and so returns decreasing order; no Rocq witness records it.
  `hptmap-verified/rocq/HptSet.v:91-92` `hptmap-verified/rocq/HptTreeOps.v:460-461`
  `upstream:src/lib/utils/hptset.ml:111` `upstream:src/lib/utils/hptmap_sig.ml:100-106`
- [C103] `ps_of_list` adds from the end of the list (`k :: rest` adds `k` to `ps_of_list rest`), whereas
  upstream `Hptset.of_list` uses `List.fold_left`; for maps, `pt_of_list` keeps the first binding of a
  repeated key, and the `Hptmap` signatures have no `of_list`.
  `hptmap-verified/rocq/HptSet.v:94-98` `hptmap-verified/rocq/HptTreeOps.v:311-316`
  `upstream:src/lib/utils/hptset.ml:171` `upstream:src/lib/utils/hptmap_sig.ml:210-375`
- [C104] `pt_widen` has no counterpart named `widen` in the `Hptmap` signatures; its definition is the
  same `pt_generic_merge_hc` instance as `pt_join_hc` with `widen_val` in place of `decide`.
  `hptmap-verified/rocq/HptPredicates.v:8-18` `hptmap-verified/rocq/HptCombine.v:747-757`
  `upstream:src/lib/utils/hptmap_sig.ml:38-206` `upstream:src/lib/utils/hptmap_sig.ml:210-375`
- [C105] Candidate: for a key `k >= 0` the Rocq tree branches on the bits of `encode_key k = 2k`, upstream
  on the bits of `Key.id k`, so the prefixes and bit positions stored in Rocq branches are not the upstream
  prefix and mask values for the same key set; upstream functions that take a prefix `(p, m)` from the
  caller (`pretty_prefix`, `find_prefix`) have no counterpart in this encoding.
  `hptmap-verified/rocq/HptKeyBits.v:16-17` `upstream:src/lib/utils/hptmap.ml:226-238`
  `upstream:src/lib/utils/hptmap.ml:1340` `upstream:src/lib/utils/hptmap.ml:1411`
- [C106] Candidate: the Rocq interface accepts negative keys, and `encode_key` places `-1` (encoded 1)
  between `0` (encoded 0) and `1` (encoded 2), so `pt_min_binding`, `pt_fold` and `pt_to_list` follow the
  zig-zag order, not the order of `Z`; the lemma `encode_key_nonneg_mono` states monotonicity for
  non-negative keys only and is not listed in the audit. Upstream excludes negative ids.
  `hptmap-verified/rocq/HptKeyBits.v:16-17` `hptmap-verified/rocq/HptKeyBits.v:91-99`
  `upstream:src/lib/utils/hptmap.ml:742-745`
- [C107] The HPT-03 model `pt_initial_values_buggy` transcribes the three-way match of upstream
  `initial_values` on one inner list (`[]` to `Empty`, one binding to a leaf, longer lists to
  `assert false`, modelled as `None`); it does not model the outer list or the `[]` that upstream adds.
  The witness `refute_buggy_hptmap_initial_values` evaluates it to `None` on `[(0, 10); (1, 20)]`, and
  `fixed_hptmap_of_list_satisfies_spec` shows `pt_of_list` on the same list.
  `hptmap-verified/rocq/NegativeWitnesses.v:177-200` `upstream:src/lib/utils/hptmap.ml:648-666`
- [C108] The HPT-04 model `pt_pretty_prefix_match_buggy` transcribes upstream `match_prefix` with
  `Big_Endian.mask` on a prefix whose mask is `-1`, as built for two equal leaves by `comp_prefixes`;
  `refute_buggy_hptmap_pretty_prefix` evaluates it to `false` for id 1, prefix 1, mask -1. The traversal
  of `pretty_prefix` is not modelled. `hptmap-verified/rocq/NegativeWitnesses.v:214-215`
  `hptmap-verified/rocq/NegativeWitnesses.v:245-249` `upstream:src/lib/utils/hptmap.ml:1340-1361`
  `upstream:src/lib/utils/hptmap.ml:1370-1376`
- [C109] Candidate: `pt_comp_prefixes` is another algorithm than upstream `comp_prefixes`: it inspects only
  the two roots and returns a `pt_prefix` value, whereas upstream recurses into subtrees, requires the
  compositional booleans, asserts `t1 != t2` and raises `Found_prefix`; for a leaf whose encoded key
  matches a branch prefix it returns `Prefix_Leaf k1` where upstream descends into the branch.
  `hptmap-verified/rocq/NegativeWitnesses.v:217-236` `upstream:src/lib/utils/hptmap.ml:1366-1409`

## 6. Limits of what is proved

- [C110] A caller of an `_hc` function must establish that its `intern` returns a tree equal (in Rocq) to
  its argument; no statement covers the weak-table interning that the header comment of `HptTree.v`
  describes for the adapter. `hptmap-verified/rocq/HptTree.v:15-19` `hptmap-verified/rocq/HptTree.v:726-727`
- [C111] A caller must establish the soundness premises of the `fast_eq` and `val_fast_eq` it passes; no
  statement mentions OCaml physical equality, which the header comment of `HptCombine.v` names as the
  intended callback. `hptmap-verified/rocq/HptCombine.v:6-16` `hptmap-verified/rocq/HptCombine.v:770-771`
- [C112] A caller must establish `wf_ptree` of every input to the statements that assume it; `wf_ptree` is
  a `Prop`, no exported function checks it, and a tree built by OCaml code from the extracted constructors
  rather than by the exported operations gets no statement. `hptmap-verified/rocq/HptTree.v:21-24`
  `hptmap-verified/rocq/HptTree.v:102-104`
- [C113] Results of operations without an audited preservation statement (`pt_partition_with_shape(_hc)`,
  `pt_inter_with_shape_hc`, `pt_diff_with_shape_hc`, pure `pt_generic_join` before unfolding to
  `pt_generic_join_hc`, `pt_singleton_hc`, and the `ps_*_hc` variants) cannot be fed to a statement that
  assumes `wf_ptree` without a further argument; `pt_filter_hc` and `pt_filter_map_hc` have unaudited
  lemmas with a `wf_ptree` conjunct. `hptmap-verified/rocq/HptCombine.v:1071-1101`
  `hptmap-verified/rocq/HptCombine.v:860-865` `hptmap-verified/rocq/HptSet.v:17`
  `hptmap-verified/rocq/HptSet.v:27-51` `hptmap-verified/rocq/HptSet.v:79-98`
  `hptmap-verified/rocq/HptTreeOps.v:59-68` `hptmap-verified/rocq/HptTreeOps.v:127-136`
- [C114] `Extract.v` (and `ExtractDiff.v` under the same directives) maps `positive`, `Z` and `N` to
  `Zarith_shim.z` with constructor and case functions of the shim, `nat` to OCaml `int` with
  `Stdlib.succ`, and `comparison` to `int` with `0`, `-1`, `1`.
  `hptmap-verified/rocq/Extract.v:152-172` `hptmap-verified/rocq/ExtractDiff.v:20-40`
- [C115] `Extract.v` (and `ExtractDiff.v`) also imports the standard extraction library `ExtrOcamlBasic`;
  the directives it brings are not written in the stage's `.v` files, and this digest does not list them.
  `hptmap-verified/rocq/Extract.v:2` `hptmap-verified/rocq/ExtractDiff.v:10`
- [C116] `Extract.v` replaces by inlined OCaml the integer operations the key algebra uses, among them
  `Z.log2`, `Z.lxor`, `Z.shiftl`, `Z.shiftr`, `Z.double`, `Z.div2`, `Z.even`, `Z.eqb` and `Z.compare`, and
  `Z.testbit` by an expression that returns `false` for a negative index and otherwise tests the low bit of
  `z_shiftr a k`. No Rocq statement in the stage states that the `Zarith_shim` functions named by
  `Extract.v` compute the Rocq definitions they replace; the `.v` files only name them.
  `hptmap-verified/rocq/Extract.v:183-188` `hptmap-verified/rocq/Extract.v:199-218`
- [C117] `Extract.v` realises `Pos.sub` as `max 1 (a - b)`, `N.sub` as `max 0 (a - b)`, `Z.to_pos` as
  `max 1 x` and `Init.Nat.add` as OCaml `(+)`, so `pt_cardinal` is computed with OCaml `int` addition.
  `hptmap-verified/rocq/Extract.v:220` `hptmap-verified/rocq/Extract.v:228`
  `hptmap-verified/rocq/Extract.v:242` `hptmap-verified/rocq/Extract.v:256`
  `hptmap-verified/rocq/Extract.v:286-287`
- [C118] The `api_*` aliases of `HptmapApi.v` are not the names in either `Extraction` command:
  `Extract.v` lists 32 underlying definitions (`HptKeyBits.encode_key`, `HptTree.pt_is_empty`, ...) for
  `hptmap_core_rocq.ml`, and `ExtractDiff.v` lists 96 underlying definitions (`HptKeyBits.encode_key`,
  `HptTree.pt_empty`, ...) for `hptmap_diff_rocq.ml`.
  `hptmap-verified/rocq/HptmapApi.v:12-113` `hptmap-verified/rocq/Extract.v:293-325`
  `hptmap-verified/rocq/ExtractDiff.v:158-254`
- [C119] Absent from the statements: a lookup equation for `pt_replace_key`, any statement on
  `pt_partition_with_shape`, `pt_fold_rev` and pure `pt_generic_join` (before unfolding to
  `pt_generic_join_hc`), an order for `ps_elements`, a minimum or maximum in the order of `Z`, a direct
  equation between `pt_cardinal` and the number of bound keys, and for widening anything beyond
  `pt_widen_upper_l` / `pt_widen_upper_r` (both arguments included in the result): no statement bounds
  increasing chains of `pt_widen` applications.
  `hptmap-verified/rocq/HptPredicates.v:514-534` `hptmap-verified/rocq/HptTreeOps.v:389-390`
  `hptmap-verified/rocq/HptSet.v:289-291` `hptmap-verified/rocq/HptLattice.v:419-454`
  `hptmap-verified/rocq/Extract.v:14-146`
- [C120] Absent: no statement compares an extracted or Rocq function with upstream OCaml behaviour; the
  upstream behaviours appear only as the stage's own Rocq models (`pt_replace_buggy`,
  `pt_replace_key_buggy`, `pt_initial_values_buggy`, `pt_pretty_prefix_match_buggy`) evaluated on fixed
  inputs. `hptmap-verified/rocq/NegativeWitnesses.v:23-56` `hptmap-verified/rocq/NegativeWitnesses.v:128-143`
  `hptmap-verified/rocq/NegativeWitnesses.v:177-182` `hptmap-verified/rocq/NegativeWitnesses.v:214-215`
