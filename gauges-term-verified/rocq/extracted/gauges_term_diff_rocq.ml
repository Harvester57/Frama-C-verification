
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> int **)

let rec length = function
| [] -> 0
| _ :: l' -> Stdlib.succ (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)



module Pos =
 struct
  (** val compare_cont : int -> Zarith_shim.z -> Zarith_shim.z -> int **)

  let rec compare_cont r x y =
    Zarith_shim.z_pos_case
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> compare_cont r p q)
        (fun q -> compare_cont 1 p q)
        (fun _ -> 1)
        y)
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> compare_cont (-1) p q)
        (fun q -> compare_cont r p q)
        (fun _ -> 1)
        y)
      (fun _ ->
      Zarith_shim.z_pos_case
        (fun _ -> (-1))
        (fun _ -> (-1))
        (fun _ -> r)
        y)
      x
 end

module Z =
 struct
  (** val pos_div_eucl :
      Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z * Zarith_shim.z **)

  let rec pos_div_eucl a b =
    Zarith_shim.z_pos_case
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' =
        Zarith_shim.z_add
          (Zarith_shim.z_mul (Zarith_shim.z_2p Zarith_shim.z_one) r)
          Zarith_shim.z_one
      in
      if Zarith_shim.z_ltb r' b
      then ((Zarith_shim.z_mul (Zarith_shim.z_2p Zarith_shim.z_one) q), r')
      else ((Zarith_shim.z_add
              (Zarith_shim.z_mul (Zarith_shim.z_2p Zarith_shim.z_one) q)
              Zarith_shim.z_one),
             (Zarith_shim.z_sub r' b)))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = Zarith_shim.z_mul (Zarith_shim.z_2p Zarith_shim.z_one) r in
      if Zarith_shim.z_ltb r' b
      then ((Zarith_shim.z_mul (Zarith_shim.z_2p Zarith_shim.z_one) q), r')
      else ((Zarith_shim.z_add
              (Zarith_shim.z_mul (Zarith_shim.z_2p Zarith_shim.z_one) q)
              Zarith_shim.z_one),
             (Zarith_shim.z_sub r' b)))
      (fun _ ->
      if Zarith_shim.z_leb (Zarith_shim.z_2p Zarith_shim.z_one) b
      then (Zarith_shim.z_zero, Zarith_shim.z_one)
      else (Zarith_shim.z_one, Zarith_shim.z_zero))
      a
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| [] -> []
| x :: l0 -> app (f x) (flat_map f l0)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

type itv = { min : Zarith_shim.z option; max : Zarith_shim.z option;
             rem : Zarith_shim.z; modu : Zarith_shim.z }

type 'v ptree =
| Empty
| Leaf of Zarith_shim.z * 'v
| Branch of Zarith_shim.z * Zarith_shim.z * 'v ptree * 'v ptree

type base_id = Zarith_shim.z

type loop_id = Zarith_shim.z

type base_id0 = base_id

type 'a amap = 'a ptree

type gbounds = { gb_lo : Zarith_shim.z option; gb_hi : Zarith_shim.z option }

type gval = { gv_base : base_id0; gv_itv : itv }

type iter_info =
| PreciseIteration of Zarith_shim.z
| MultipleIterations of gbounds * gbounds amap

type gstate = { gs_mv : gval amap; gs_loops : (loop_id * iter_info) list }

type gstate_ext =
| GSTop
| GSVal of gstate

(** val mem_Z : Zarith_shim.z -> Zarith_shim.z list -> bool **)

let rec mem_Z x = function
| [] -> false
| y :: rest -> if Zarith_shim.z_eqb x y then true else mem_Z x rest

(** val no_dup_Z : Zarith_shim.z list -> bool **)

let rec no_dup_Z = function
| [] -> true
| x :: xs -> (&&) (negb (mem_Z x xs)) (no_dup_Z xs)

(** val dedup_Z : Zarith_shim.z list -> Zarith_shim.z list **)

let rec dedup_Z = function
| [] -> []
| x :: xs -> let r = dedup_Z xs in if mem_Z x r then r else x :: r

type unknown_reason =
| UR_NonAffine
| UR_PointerSentinel
| UR_DataDependent
| UR_UnreducedGuard
| UR_Recursive
| UR_OverflowTainted
| UR_PartialAnalysis

type term_verdict =
| TV_Terminates of Zarith_shim.z
| TV_Unknown of unknown_reason
| TV_NonTerm

(** val unknown_reason_eqb : unknown_reason -> unknown_reason -> bool **)

let unknown_reason_eqb r1 r2 =
  match r1 with
  | UR_NonAffine -> (match r2 with
                     | UR_NonAffine -> true
                     | _ -> false)
  | UR_PointerSentinel ->
    (match r2 with
     | UR_PointerSentinel -> true
     | _ -> false)
  | UR_DataDependent -> (match r2 with
                         | UR_DataDependent -> true
                         | _ -> false)
  | UR_UnreducedGuard ->
    (match r2 with
     | UR_UnreducedGuard -> true
     | _ -> false)
  | UR_Recursive -> (match r2 with
                     | UR_Recursive -> true
                     | _ -> false)
  | UR_OverflowTainted ->
    (match r2 with
     | UR_OverflowTainted -> true
     | _ -> false)
  | UR_PartialAnalysis ->
    (match r2 with
     | UR_PartialAnalysis -> true
     | _ -> false)

(** val term_verdict_eqb : term_verdict -> term_verdict -> bool **)

let term_verdict_eqb v1 v2 =
  match v1 with
  | TV_Terminates b1 ->
    (match v2 with
     | TV_Terminates b2 -> Zarith_shim.z_eqb b1 b2
     | _ -> false)
  | TV_Unknown r1 ->
    (match v2 with
     | TV_Unknown r2 -> unknown_reason_eqb r1 r2
     | _ -> false)
  | TV_NonTerm -> (match v2 with
                   | TV_NonTerm -> true
                   | _ -> false)

(** val tv_is_terminates : term_verdict -> bool **)

let tv_is_terminates = function
| TV_Terminates _ -> true
| _ -> false

(** val tv_bound_opt : term_verdict -> Zarith_shim.z option **)

let tv_bound_opt = function
| TV_Terminates m -> Some m
| _ -> None

(** val tv_leb : term_verdict -> term_verdict -> bool **)

let tv_leb v1 v2 =
  match v1 with
  | TV_Terminates m1 ->
    (match v2 with
     | TV_Terminates m2 -> Zarith_shim.z_leb m1 m2
     | TV_Unknown _ -> true
     | TV_NonTerm -> false)
  | TV_Unknown _ -> (match v2 with
                     | TV_Unknown _ -> true
                     | _ -> false)
  | TV_NonTerm -> (match v2 with
                   | TV_Terminates _ -> false
                   | _ -> true)

(** val tv_join : term_verdict -> term_verdict -> term_verdict **)

let tv_join v1 v2 =
  match v1 with
  | TV_Terminates m1 ->
    (match v2 with
     | TV_Terminates m2 -> TV_Terminates (Zarith_shim.z_max m1 m2)
     | TV_Unknown r -> TV_Unknown r
     | TV_NonTerm -> TV_Unknown UR_UnreducedGuard)
  | TV_Unknown r -> TV_Unknown r
  | TV_NonTerm ->
    (match v2 with
     | TV_Terminates _ -> TV_Unknown UR_UnreducedGuard
     | x -> x)

type wto_elem =
| WtoNode of Zarith_shim.z
| WtoComp of loop_id * wto_elem list

type wto_partition = wto_elem list

(** val wto_elem_heads : wto_elem -> loop_id list **)

let rec wto_elem_heads = function
| WtoNode _ -> []
| WtoComp (h, body) -> h :: (flat_map wto_elem_heads body)

(** val wto_heads : wto_partition -> loop_id list **)

let wto_heads p =
  flat_map wto_elem_heads p

(** val wto_elem_sids : wto_elem -> Zarith_shim.z list **)

let rec wto_elem_sids = function
| WtoNode s -> s :: []
| WtoComp (h, body) -> h :: (flat_map wto_elem_sids body)

(** val wto_all_sids : wto_partition -> Zarith_shim.z list **)

let wto_all_sids p =
  flat_map wto_elem_sids p

(** val extract_iter_upper_bound : iter_info -> Zarith_shim.z option **)

let extract_iter_upper_bound = function
| PreciseIteration n ->
  if Zarith_shim.z_leb Zarith_shim.z_zero n then Some n else None
| MultipleIterations (nb, _) ->
  (match nb.gb_lo with
   | Some lo ->
     (match nb.gb_hi with
      | Some hi ->
        if (&&) (Zarith_shim.z_leb Zarith_shim.z_zero lo)
             (Zarith_shim.z_leb lo hi)
        then Some hi
        else None
      | None -> None)
   | None -> None)

(** val find_loop_iter :
    loop_id -> (loop_id * iter_info) list -> iter_info option **)

let rec find_loop_iter l = function
| [] -> None
| p :: rest ->
  let (lid, ii) = p in
  if Zarith_shim.z_eqb lid l then Some ii else find_loop_iter l rest

(** val extract_loop_bound : loop_id -> gstate_ext -> Zarith_shim.z option **)

let extract_loop_bound l = function
| GSTop -> None
| GSVal s ->
  (match find_loop_iter l s.gs_loops with
   | Some ii -> extract_iter_upper_bound ii
   | None -> None)

(** val merge_observed_bound :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option **)

let merge_observed_bound b1 b2 =
  match b1 with
  | Some m1 ->
    (match b2 with
     | Some m2 ->
       if (&&) (Zarith_shim.z_leb Zarith_shim.z_zero m1)
            (Zarith_shim.z_leb Zarith_shim.z_zero m2)
       then Some (Zarith_shim.z_max m1 m2)
       else None
     | None -> None)
  | None -> None

(** val classify_loop_verdict :
    bool -> bool -> bool -> bool -> Zarith_shim.z option -> unknown_reason ->
    term_verdict **)

let classify_loop_verdict is_rec_or_partial head_reachable all_exits_unreachable overflow_tainted bound fallback =
  if is_rec_or_partial
  then TV_Unknown UR_Recursive
  else if (&&) head_reachable all_exits_unreachable
       then TV_NonTerm
       else if overflow_tainted
            then TV_Unknown UR_OverflowTainted
            else (match bound with
                  | Some m ->
                    if Zarith_shim.z_leb Zarith_shim.z_zero m
                    then TV_Terminates m
                    else TV_Unknown fallback
                  | None -> TV_Unknown fallback)

type fn_id = Zarith_shim.z

type cg_graph = (fn_id * fn_id list) list

(** val cg_succs : cg_graph -> fn_id -> fn_id list **)

let rec cg_succs g u =
  match g with
  | [] -> []
  | p :: rest ->
    let (k, vs) = p in
    if Zarith_shim.z_eqb k u
    then app vs (cg_succs rest u)
    else cg_succs rest u

(** val cg_raw_nodes : cg_graph -> fn_id list **)

let rec cg_raw_nodes = function
| [] -> []
| p :: rest -> let (u, vs) = p in u :: (app vs (cg_raw_nodes rest))

(** val cg_nodes : cg_graph -> fn_id list **)

let cg_nodes g =
  dedup_Z (cg_raw_nodes g)

(** val rank_lookup :
    (fn_id * Zarith_shim.z) list -> fn_id -> Zarith_shim.z option **)

let rec rank_lookup ranks u =
  match ranks with
  | [] -> None
  | p :: rest ->
    let (k, r) = p in
    if Zarith_shim.z_eqb k u then Some r else rank_lookup rest u

(** val cg_check_edge_rank :
    (fn_id * Zarith_shim.z) list -> fn_id -> fn_id -> bool **)

let cg_check_edge_rank ranks u v =
  match rank_lookup ranks u with
  | Some ru ->
    (match rank_lookup ranks v with
     | Some rv ->
       (&&) (Zarith_shim.z_leb Zarith_shim.z_zero rv)
         (Zarith_shim.z_ltb rv ru)
     | None -> false)
  | None -> false

(** val cg_verify_ranks : cg_graph -> (fn_id * Zarith_shim.z) list -> bool **)

let cg_verify_ranks g ranks =
  forallb (fun entry ->
    forallb (fun v -> cg_check_edge_rank ranks (fst entry) v) (snd entry)) g

(** val cg_all_succs_ranked :
    cg_graph -> (fn_id * Zarith_shim.z) list -> fn_id -> bool **)

let cg_all_succs_ranked g acc u =
  forallb (fun v ->
    match rank_lookup acc v with
    | Some _ -> true
    | None -> false) (cg_succs g u)

(** val cg_peel_step :
    cg_graph -> fn_id list -> Zarith_shim.z -> (fn_id * Zarith_shim.z) list ->
    (fn_id * Zarith_shim.z) list **)

let cg_peel_step g nodes round acc =
  let newly =
    filter (fun u ->
      match rank_lookup acc u with
      | Some _ -> false
      | None -> cg_all_succs_ranked g acc u) nodes
  in
  app (map (fun u -> (u, round)) newly) acc

(** val cg_peel_loop :
    cg_graph -> fn_id list -> int -> Zarith_shim.z -> (fn_id * Zarith_shim.z)
    list -> (fn_id * Zarith_shim.z) list **)

let rec cg_peel_loop g nodes fuel round acc =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> acc)
    (fun fuel' ->
    cg_peel_loop g nodes fuel' (Zarith_shim.z_add round Zarith_shim.z_one)
      (cg_peel_step g nodes round acc))
    fuel

(** val cg_leaf_peel : cg_graph -> (fn_id * Zarith_shim.z) list **)

let cg_leaf_peel g =
  let nodes = cg_nodes g in
  cg_peel_loop g nodes (length nodes) Zarith_shim.z_zero []

(** val cg_compute_ranks : cg_graph -> (fn_id * Zarith_shim.z) list option **)

let cg_compute_ranks g =
  let nodes = cg_nodes g in
  let ranks = cg_leaf_peel g in
  if forallb (fun u ->
       match rank_lookup ranks u with
       | Some _ -> true
       | None -> false) nodes
  then Some ranks
  else None

(** val cg_is_acyclic : cg_graph -> bool **)

let cg_is_acyclic g =
  match cg_compute_ranks g with
  | Some r -> cg_verify_ranks g r
  | None -> false

(** val cg_recursive_nodes : cg_graph -> fn_id list **)

let cg_recursive_nodes g =
  let nodes = cg_nodes g in
  let ranks = cg_leaf_peel g in
  filter (fun u ->
    match rank_lookup ranks u with
    | Some _ -> false
    | None -> true) nodes

(** val cg_is_recursive_node : cg_graph -> fn_id -> bool **)

let cg_is_recursive_node g u =
  mem_Z u (cg_recursive_nodes g)

(** val wto_max_steps_Z : Zarith_shim.z list -> Zarith_shim.z **)

let rec wto_max_steps_Z = function
| [] -> Zarith_shim.z_one
| m :: bs ->
  Zarith_shim.z_mul
    (Zarith_shim.z_add (Zarith_shim.z_max Zarith_shim.z_zero m)
      Zarith_shim.z_one)
    (wto_max_steps_Z bs)

(** val wto_step_rank_Z :
    Zarith_shim.z list -> Zarith_shim.z list -> Zarith_shim.z **)

let rec wto_step_rank_Z bounds c =
  match bounds with
  | [] -> Zarith_shim.z_zero
  | m :: bs ->
    (match c with
     | [] -> Zarith_shim.z_zero
     | k :: cs ->
       Zarith_shim.z_add
         (Zarith_shim.z_mul
           (Zarith_shim.z_max Zarith_shim.z_zero (Zarith_shim.z_sub m k))
           (wto_max_steps_Z bs))
         (wto_step_rank_Z bs cs))

(** val wto_is_well_formed : wto_partition -> bool **)

let wto_is_well_formed p =
  no_dup_Z (wto_all_sids p)

(** val sum_terminates_opt : term_verdict list -> Zarith_shim.z option **)

let rec sum_terminates_opt = function
| [] -> Some Zarith_shim.z_zero
| t :: rest ->
  (match t with
   | TV_Terminates m ->
     if Zarith_shim.z_leb Zarith_shim.z_zero m
     then (match sum_terminates_opt rest with
           | Some s -> Some (Zarith_shim.z_add m s)
           | None -> None)
     else None
   | _ -> None)

(** val has_unknown_recursive : term_verdict list -> bool **)

let rec has_unknown_recursive = function
| [] -> false
| t :: rest ->
  (match t with
   | TV_Unknown reason ->
     (match reason with
      | UR_Recursive -> true
      | _ -> has_unknown_recursive rest)
   | _ -> has_unknown_recursive rest)

(** val has_nonterm : term_verdict list -> bool **)

let rec has_nonterm = function
| [] -> false
| t :: rest -> (match t with
                | TV_NonTerm -> true
                | _ -> has_nonterm rest)

(** val first_unknown_reason : term_verdict list -> unknown_reason **)

let rec first_unknown_reason = function
| [] -> UR_UnreducedGuard
| t :: rest ->
  (match t with
   | TV_Unknown r -> r
   | _ -> first_unknown_reason rest)

(** val combine_verdicts_all : term_verdict list -> term_verdict **)

let combine_verdicts_all vs =
  match sum_terminates_opt vs with
  | Some total -> TV_Terminates total
  | None ->
    if has_unknown_recursive vs
    then TV_Unknown UR_Recursive
    else if has_nonterm vs
         then TV_NonTerm
         else TV_Unknown (first_unknown_reason vs)

(** val eval_function_verdict :
    bool -> term_verdict list -> term_verdict list -> term_verdict **)

let eval_function_verdict is_rec_or_partial loop_vs callee_vs =
  if is_rec_or_partial
  then TV_Unknown UR_Recursive
  else combine_verdicts_all (app loop_vs callee_vs)

type variant_expr =
| VE_SubBoundCounter of Zarith_shim.z * loop_id

(** val emit_loop_variant : loop_id -> term_verdict -> variant_expr option **)

let emit_loop_variant l = function
| TV_Terminates m ->
  if Zarith_shim.z_leb Zarith_shim.z_zero m
  then Some (VE_SubBoundCounter (m, l))
  else None
| _ -> None

(** val eval_variant : variant_expr -> Zarith_shim.z -> Zarith_shim.z **)

let eval_variant ve k =
  let VE_SubBoundCounter (m, _) = ve in Zarith_shim.z_sub m k

(** val api_term_extract_iter_bound : iter_info -> Zarith_shim.z option **)

let api_term_extract_iter_bound =
  extract_iter_upper_bound

(** val api_term_extract_loop_bound :
    loop_id -> gstate_ext -> Zarith_shim.z option **)

let api_term_extract_loop_bound =
  extract_loop_bound

(** val api_term_merge_bound :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option **)

let api_term_merge_bound =
  merge_observed_bound

(** val api_term_classify_loop :
    bool -> bool -> bool -> bool -> Zarith_shim.z option -> unknown_reason ->
    term_verdict **)

let api_term_classify_loop =
  classify_loop_verdict

(** val api_term_join_verdict :
    term_verdict -> term_verdict -> term_verdict **)

let api_term_join_verdict =
  tv_join

(** val api_term_verdict_is_terminates : term_verdict -> bool **)

let api_term_verdict_is_terminates =
  tv_is_terminates

(** val api_term_verdict_bound : term_verdict -> Zarith_shim.z option **)

let api_term_verdict_bound =
  tv_bound_opt

(** val api_term_wto_heads : wto_partition -> loop_id list **)

let api_term_wto_heads =
  wto_heads

(** val api_term_wto_is_well_formed : wto_partition -> bool **)

let api_term_wto_is_well_formed =
  wto_is_well_formed

(** val api_term_cg_is_acyclic : cg_graph -> bool **)

let api_term_cg_is_acyclic =
  cg_is_acyclic

(** val api_term_cg_recursive_nodes : cg_graph -> fn_id list **)

let api_term_cg_recursive_nodes =
  cg_recursive_nodes

(** val api_term_eval_function :
    bool -> term_verdict list -> term_verdict list -> term_verdict **)

let api_term_eval_function =
  eval_function_verdict

(** val api_term_emit_loop_variant :
    loop_id -> term_verdict -> variant_expr option **)

let api_term_emit_loop_variant =
  emit_loop_variant

(** val api_term_wto_step_rank :
    Zarith_shim.z list -> Zarith_shim.z list -> Zarith_shim.z **)

let api_term_wto_step_rank =
  wto_step_rank_Z

(** val api_term_wto_max_steps : Zarith_shim.z list -> Zarith_shim.z **)

let api_term_wto_max_steps =
  wto_max_steps_Z

(** val u32_mod : Zarith_shim.z **)

let u32_mod =
  (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one))))))))))))))))))))))))))))))))

(** val u32_max : Zarith_shim.z **)

let u32_max =
  (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    Zarith_shim.z_one)))))))))))))))))))))))))))))))

(** val buggy_extract_iter_bound_u32 : iter_info -> Zarith_shim.z option **)

let buggy_extract_iter_bound_u32 ii =
  match extract_iter_upper_bound ii with
  | Some m -> Some (Zarith_shim.z_fmod m u32_mod)
  | None -> Some u32_max

(** val buggy_eval_fn_cil_only :
    wto_partition -> loop_id list -> (loop_id -> term_verdict) -> term_verdict **)

let buggy_eval_fn_cil_only _ cil_loops verdict_of =
  eval_function_verdict false (map verdict_of cil_loops) []

(** val fixed_eval_fn_wto :
    wto_partition -> loop_id list -> (loop_id -> term_verdict) -> term_verdict **)

let fixed_eval_fn_wto p _ verdict_of =
  api_term_eval_function false (map verdict_of (api_term_wto_heads p)) []

(** val buggy_cg_no_self_loops : cg_graph -> bool **)

let buggy_cg_no_self_loops g =
  forallb (fun entry -> negb (mem_Z (fst entry) (snd entry))) g

(** val buggy_classify_bound_first :
    bool -> bool -> bool -> bool -> Zarith_shim.z option -> unknown_reason ->
    term_verdict **)

let buggy_classify_bound_first is_rec head_r exits_unr ovf bound fb =
  match bound with
  | Some m ->
    if Zarith_shim.z_leb Zarith_shim.z_zero m
    then TV_Terminates m
    else classify_loop_verdict is_rec head_r exits_unr ovf bound fb
  | None -> classify_loop_verdict is_rec head_r exits_unr ovf bound fb

(** val buggy_neq_bound_floor :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z option **)

let buggy_neq_bound_floor i0 step n =
  if (&&) (Zarith_shim.z_ltb Zarith_shim.z_zero step) (Zarith_shim.z_leb i0 n)
  then Some (Zarith_shim.z_fdiv (Zarith_shim.z_sub n i0) step)
  else None

(** val fixed_neq_bound_divisible :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z option **)

let fixed_neq_bound_divisible i0 step n =
  if (&&)
       ((&&) (Zarith_shim.z_ltb Zarith_shim.z_zero step)
         (Zarith_shim.z_leb i0 n))
       (Zarith_shim.z_eqb (Zarith_shim.z_fmod (Zarith_shim.z_sub n i0) step)
         Zarith_shim.z_zero)
  then Some (Zarith_shim.z_fdiv (Zarith_shim.z_sub n i0) step)
  else None
