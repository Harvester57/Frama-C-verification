(* Hash-consed OCaml adapter over verified pure Rocq Hptmap_core_rocq.
   Maintains weak-table canonical node sharing and passes physical equality
   (==) (or unique-tag equality) as fast_eq into pure Hptmap_core_rocq
   combinators. Fully type-safe and GC-safe (Weak.Make + Ephemeron). *)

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

module Make (V : VAL) : sig
  type v = V.t
  type t = v Hptmap_core_rocq.ptree

  val intern : t -> t
  val phys_equal : t -> t -> bool
  val tag_of : t -> int
  val tag_equal : t -> t -> bool
  val clear_table : unit -> unit
  val stats : unit -> hc_stats
  val reset_stats : unit -> unit

  val empty : t
  val is_empty : t -> bool
  val singleton : Z.t -> v -> t
  val is_singleton : t -> (Z.t * v) option
  val find : Z.t -> t -> v option
  val mem : Z.t -> t -> bool
  val add : Z.t -> v -> t -> t
  val remove : Z.t -> t -> t
  val replace : (v option -> v option) -> Z.t -> t -> t
  val min_binding : t -> (Z.t * v) option
  val max_binding : t -> (Z.t * v) option
  val filter : (Z.t -> v -> bool) -> t -> t
  val filter_map : (Z.t -> v -> v option) -> t -> t
  val map : (v -> v) -> t -> t
  val mapi : (Z.t -> v -> v) -> t -> t
  val fold : (Z.t -> v -> 'a -> 'a) -> t -> 'a -> 'a
  val fold_rev : (Z.t -> v -> 'a -> 'a) -> t -> 'a -> 'a
  val cardinal : t -> int
  val to_list : t -> (Z.t * v) list
  val of_list : (Z.t * v) list -> t

  val merge :
    idempotent:bool ->
    decide_both:(Z.t -> v -> v -> v option) ->
    decide_left:v Hptmap_core_rocq.homo_empty_action ->
    decide_right:v Hptmap_core_rocq.homo_empty_action ->
    t -> t -> t

  val join : (Z.t -> v -> v -> v) -> t -> t -> t
  val generic_join :
    idempotent:bool ->
    (Z.t -> v option -> v option -> v option) ->
    t -> t -> t
  val inter : (Z.t -> v -> v -> v option) -> t -> t -> t
  val diff : t -> t -> t
  val inter_with_shape : 'a Hptmap_core_rocq.ptree -> t -> t
  val diff_with_shape : 'a Hptmap_core_rocq.ptree -> t -> t
  val partition_with_shape : 'a Hptmap_core_rocq.ptree -> t -> t * t
  val widen : (Z.t -> v -> v -> v) -> t -> t -> t
  val replace_key :
    (Z.t -> v -> v -> v) -> Z.t Hptmap_core_rocq.ptree -> t -> t

  val binary_predicate :
    Hptmap_core_rocq.pred_mode ->
    (t -> t -> Hptmap_core_rocq.fast_decision) ->
    (Z.t -> v -> v -> bool) ->
    (t -> bool) ->
    (t -> bool) ->
    t -> t -> bool

  val is_included : (v -> v -> bool) -> t -> t -> bool
  val equal : t -> t -> bool
  val compare : t -> t -> int
  val intersects : t -> t -> bool
end

module Set : sig
  type t = Hptmap_core_rocq.pset

  val intern : t -> t
  val phys_equal : t -> t -> bool
  val tag_of : t -> int
  val tag_equal : t -> t -> bool
  val clear_table : unit -> unit
  val stats : unit -> hc_stats
  val reset_stats : unit -> unit

  val empty : t
  val is_empty : t -> bool
  val singleton : Z.t -> t
  val is_singleton : t -> Z.t option
  val mem : Z.t -> t -> bool
  val add : Z.t -> t -> t
  val remove : Z.t -> t -> t
  val union : t -> t -> t
  val inter : t -> t -> t
  val diff : t -> t -> t
  val subset : t -> t -> bool
  val intersects : t -> t -> bool
  val equal : t -> t -> bool
  val compare : t -> t -> int
  val cardinal : t -> int
  val min_elt : t -> Z.t option
  val max_elt : t -> Z.t option
  val filter : (Z.t -> bool) -> t -> t
  val fold : (Z.t -> 'a -> 'a) -> t -> 'a -> 'a
  val fold_rev : (Z.t -> 'a -> 'a) -> t -> 'a -> 'a
  val elements : t -> Z.t list
  val of_list : Z.t list -> t
end
