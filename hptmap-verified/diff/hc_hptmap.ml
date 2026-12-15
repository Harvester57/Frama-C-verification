(* Hash-consed OCaml adapter over verified pure Rocq Hptmap_diff_rocq
   (rocq/ExtractDiff.v), which contains the shipped hptmap_core_rocq.ml.
   Uses Weak.Make for canonical node sharing (fully type-safe, GC-safe) and
   Ephemeron.K1.Make for optional O(1) unique node tags. Passes physical
   equality (==) as fast_eq into pure Hptmap_diff_rocq combinators, so
   untouched subtrees short-circuit in O(1) while newly allocated spine
   nodes pass through intern in O(1) per node. *)

module H = Hptmap_diff_rocq

module type VAL = sig
  type t
  val equal : t -> t -> bool
  val hash : t -> int
  val compare : t -> t -> int
end

type hc_stats = {
  intern_calls : int;
  intern_hits : int;
  fast_eq_calls : int;
  fast_eq_hits : int;
  table_count : int;
}

module Make (V : VAL) = struct
  type v = V.t
  type t = v H.ptree

  (* Allocation-free O(1) bounded-depth hash consistent with node_equal
     (which uses == on children and Z.equal/V.equal on leaves/prefixes). *)
  let mix h x = (h * 65599) lxor x

  let root_hash = function
    | H.Empty -> 0x13579bdf
    | H.Leaf (k, v) -> mix (mix 1 (Z.hash k)) (V.hash v)
    | H.Branch (p, b, _, _) -> mix (mix 2 (Z.hash p)) (Z.hash b)

  let node_hash = function
    | H.Empty -> 0x13579bdf
    | H.Leaf (k, v) -> mix (mix 1 (Z.hash k)) (V.hash v)
    | H.Branch (p, b, l, r) ->
        mix (mix (mix (mix 2 (Z.hash p)) (Z.hash b)) (root_hash l)) (root_hash r)

  module Weak_node = Weak.Make (struct
    type t = v H.ptree

    let equal a b =
      if a == b then true
      else
        match (a, b) with
        | H.Empty, H.Empty -> true
        | H.Leaf (k1, v1), H.Leaf (k2, v2) -> Z.equal k1 k2 && V.equal v1 v2
        | H.Branch (p1, b1, l1, r1), H.Branch (p2, b2, l2, r2) ->
            l1 == l2 && r1 == r2 && Z.equal p1 p2 && Z.equal b1 b2
        | _, _ -> false

    let hash = node_hash
  end)

  module Tag_map = Ephemeron.K1.Make (struct
    type t = v H.ptree
    let equal a b = a == b
    let hash = node_hash
  end)

  let table = Weak_node.create 1024
  let tags : int Tag_map.t = Tag_map.create 1024
  let next_tag = ref 1

  let intern_calls = ref 0
  let intern_hits = ref 0
  let fast_eq_calls = ref 0
  let fast_eq_hits = ref 0

  let empty : t = H.pt_empty

  let intern (node : t) : t =
    match node with
    | H.Empty -> empty
    | _ ->
        incr intern_calls;
        let canonical = Weak_node.merge table node in
        if canonical != node then incr intern_hits;
        canonical

  let phys_equal (a : t) (b : t) : bool =
    incr fast_eq_calls;
    if a == b then (
      incr fast_eq_hits;
      true)
    else false

  let tag_of (node : t) : int =
    match node with
    | H.Empty -> 0
    | _ -> (
        let c = intern node in
        match Tag_map.find_opt tags c with
        | Some id -> id
        | None ->
            let id = !next_tag in
            incr next_tag;
            Tag_map.replace tags c id;
            id)

  let tag_equal (a : t) (b : t) : bool =
    incr fast_eq_calls;
    if a == b || tag_of a = tag_of b then (
      incr fast_eq_hits;
      true)
    else false

  let clear_table () =
    Weak_node.clear table;
    Tag_map.clear tags

  let stats () =
    {
      intern_calls = !intern_calls;
      intern_hits = !intern_hits;
      fast_eq_calls = !fast_eq_calls;
      fast_eq_hits = !fast_eq_hits;
      table_count = Weak_node.count table;
    }

  let reset_stats () =
    intern_calls := 0;
    intern_hits := 0;
    fast_eq_calls := 0;
    fast_eq_hits := 0

  let is_empty = H.pt_is_empty
  let singleton k v = H.pt_singleton_hc intern k v
  let is_singleton = H.pt_is_singleton
  let find = H.pt_find
  let mem = H.pt_mem
  let add k v t = H.pt_add_hc intern k v t
  let remove k t = H.pt_remove_hc intern k t
  let replace f k t = H.pt_replace_hc intern f k t
  let min_binding = H.pt_min_binding
  let max_binding = H.pt_max_binding
  let filter p t = H.pt_filter_hc intern p t
  let filter_map f t = H.pt_filter_map_hc intern f t
  let map f t = H.pt_map_hc intern f t
  let mapi f t = H.pt_mapi_hc intern f t
  let fold = H.pt_fold
  let fold_rev = H.pt_fold_rev
  let cardinal = H.pt_cardinal
  let to_list = H.pt_to_list
  let of_list xs = H.pt_of_list_hc intern xs

  let merge ~idempotent ~decide_both ~decide_left ~decide_right t1 t2 =
    H.pt_merge_hc intern phys_equal idempotent decide_both decide_left
      decide_right t1 t2

  let join decide t1 t2 =
    H.pt_join_hc intern phys_equal V.equal decide t1 t2

  let generic_join ~idempotent decide t1 t2 =
    H.pt_generic_join_hc intern phys_equal idempotent decide t1 t2

  let inter decide t1 t2 =
    H.pt_inter_hc intern phys_equal V.equal decide t1 t2

  let diff t1 t2 = H.pt_diff_hc intern phys_equal t1 t2
  let inter_with_shape shape t = H.pt_inter_with_shape_hc intern shape t
  let diff_with_shape shape t = H.pt_diff_with_shape_hc intern shape t
  let partition_with_shape shape t = H.pt_partition_with_shape_hc intern shape t
  let widen widen_v t1 t2 = H.pt_widen_hc intern phys_equal V.equal widen_v t1 t2
  let replace_key decide shape t = H.pt_replace_key_hc intern decide shape t

  let binary_predicate mode decide_fast decide_both decide_left decide_right t1 t2 =
    H.pt_binary_predicate mode decide_fast decide_both decide_left decide_right
      t1 t2

  let is_included val_le t1 t2 = H.pt_is_included phys_equal V.equal val_le t1 t2
  let equal t1 t2 = H.pt_equal phys_equal V.equal V.equal t1 t2
  let compare t1 t2 = H.pt_compare phys_equal V.compare t1 t2
  let intersects t1 t2 = H.pt_intersects phys_equal t1 t2
end

module Unit_val : VAL with type t = unit = struct
  type t = unit
  let equal () () = true
  let hash () = 0
  let compare () () = 0
end

module Set = struct
  module M = Make (Unit_val)

  type t = H.pset

  let intern = M.intern
  let phys_equal = M.phys_equal
  let tag_of = M.tag_of
  let tag_equal = M.tag_equal
  let clear_table = M.clear_table
  let stats = M.stats
  let reset_stats = M.reset_stats

  let empty = H.ps_empty
  let is_empty = H.ps_is_empty
  let singleton k = H.ps_singleton_hc intern k
  let is_singleton = H.ps_is_singleton
  let mem = H.ps_mem
  let add k s = H.ps_add_hc intern k s
  let remove k s = H.ps_remove_hc intern k s
  let union s1 s2 = H.ps_union_hc intern phys_equal s1 s2
  let inter s1 s2 = H.ps_inter_hc intern phys_equal s1 s2
  let diff s1 s2 = H.ps_diff_hc intern phys_equal s1 s2
  let subset s1 s2 = H.ps_subset phys_equal s1 s2
  let intersects s1 s2 = H.ps_intersects phys_equal s1 s2
  let equal s1 s2 = H.ps_equal phys_equal s1 s2
  let compare s1 s2 = H.ps_compare phys_equal s1 s2
  let cardinal = H.ps_cardinal
  let min_elt = H.ps_min_elt
  let max_elt = H.ps_max_elt
  let filter p s = H.ps_filter_hc intern p s
  let fold = H.ps_fold
  let fold_rev = H.ps_fold_rev
  let elements = H.ps_elements
  let of_list xs = H.ps_of_list_hc intern xs
end
