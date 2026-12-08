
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



(** val mul : int -> int -> int **)

let rec mul n0 m =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> 0)
    (fun p -> (+) m (mul p m))
    n0

module Nat =
 struct
  (** val eqb : int -> int -> bool **)

  let rec eqb n0 m =
    (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
      (fun _ ->
      (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
        (fun _ -> true)
        (fun _ -> false)
        m)
      (fun n' ->
      (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
        (fun _ -> false)
        (fun m' -> eqb n' m')
        m)
      n0

  (** val leb : int -> int -> bool **)

  let rec leb n0 m =
    (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
      (fun _ -> true)
      (fun n' ->
      (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
        (fun _ -> false)
        (fun m' -> leb n' m')
        m)
      n0
 end

module Pos =
 struct
  type mask =
  | IsNul
  | IsPos of Zarith_shim.z
  | IsNeg

  (** val succ_double_mask : mask -> mask **)

  let succ_double_mask = function
  | IsNul -> IsPos Zarith_shim.z_one
  | IsPos p -> IsPos (Zarith_shim.z_2p1 p)
  | IsNeg -> IsNeg

  (** val double_mask : mask -> mask **)

  let double_mask = function
  | IsPos p -> IsPos (Zarith_shim.z_2p p)
  | x0 -> x0

  (** val double_pred_mask : Zarith_shim.z -> mask **)

  let double_pred_mask x =
    Zarith_shim.z_pos_case
      (fun p -> IsPos (Zarith_shim.z_2p (Zarith_shim.z_2p p)))
      (fun p -> IsPos (Zarith_shim.z_2p
      (Zarith_shim.z_pred_double p)))
      (fun _ -> IsNul)
      x

  (** val sub_mask : Zarith_shim.z -> Zarith_shim.z -> mask **)

  let rec sub_mask x y =
    Zarith_shim.z_pos_case
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> double_mask (sub_mask p q))
        (fun q -> succ_double_mask (sub_mask p q))
        (fun _ -> IsPos (Zarith_shim.z_2p p))
        y)
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> succ_double_mask (sub_mask_carry p q))
        (fun q -> double_mask (sub_mask p q))
        (fun _ -> IsPos (Zarith_shim.z_pred_double p))
        y)
      (fun _ ->
      Zarith_shim.z_pos_case
        (fun _ -> IsNeg)
        (fun _ -> IsNeg)
        (fun _ -> IsNul)
        y)
      x

  (** val sub_mask_carry : Zarith_shim.z -> Zarith_shim.z -> mask **)

  and sub_mask_carry x y =
    Zarith_shim.z_pos_case
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> succ_double_mask (sub_mask_carry p q))
        (fun q -> double_mask (sub_mask p q))
        (fun _ -> IsPos (Zarith_shim.z_pred_double p))
        y)
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> double_mask (sub_mask_carry p q))
        (fun q -> succ_double_mask (sub_mask_carry p q))
        (fun _ -> double_pred_mask p)
        y)
      (fun _ -> IsNeg)
      x

  (** val iter : ('a1 -> 'a1) -> 'a1 -> Zarith_shim.z -> 'a1 **)

  let rec iter f x n0 =
    Zarith_shim.z_pos_case
      (fun n' -> f (iter f (iter f x n') n'))
      (fun n' -> iter f (iter f x n') n')
      (fun _ -> f x)
      n0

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

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> Zarith_shim.z -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    Zarith_shim.z_pos_case
      (fun p0 -> op a (iter_op op p0 (op a a)))
      (fun p0 -> iter_op op p0 (op a a))
      (fun _ -> a)
      p

  (** val to_nat : Zarith_shim.z -> int **)

  let to_nat x =
    iter_op (+) x (Stdlib.succ 0)
 end

module Coq_Pos =
 struct
  (** val pred_N : Zarith_shim.z -> Zarith_shim.z **)

  let pred_N x =
    Zarith_shim.z_pos_case
      (fun p -> (Zarith_shim.z_2p p))
      (fun p -> (Zarith_shim.z_pred_double p))
      (fun _ -> Zarith_shim.z_zero)
      x

  (** val testbit : Zarith_shim.z -> Zarith_shim.z -> bool **)

  let rec testbit p n0 =
    Zarith_shim.z_pos_case
      (fun p0 ->
      Zarith_shim.z_n_case
        (fun _ -> true)
        (fun n1 -> testbit p0 (pred_N n1))
        n0)
      (fun p0 ->
      Zarith_shim.z_n_case
        (fun _ -> false)
        (fun n1 -> testbit p0 (pred_N n1))
        n0)
      (fun _ -> Zarith_shim.z_n_case
                  (fun _ -> true)
                  (fun _ -> false)
                  n0)
      p
 end

module N =
 struct
 end

module Coq_N =
 struct
  (** val testbit : Zarith_shim.z -> Zarith_shim.z -> bool **)

  let testbit a n0 =
    Zarith_shim.z_n_case
      (fun _ -> false)
      (fun p -> Coq_Pos.testbit p n0)
      a
 end

module Z =
 struct
  (** val to_nat : Zarith_shim.z -> int **)

  let to_nat z0 =
    Zarith_shim.z_case
      (fun _ -> 0)
      (fun p -> Pos.to_nat p)
      (fun _ -> 0)
      z0
 end

(** val nth : int -> 'a1 list -> 'a1 -> 'a1 **)

let rec nth n0 l default =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> match l with
              | [] -> default
              | x :: _ -> x)
    (fun m -> match l with
              | [] -> default
              | _ :: l' -> nth m l' default)
    n0

(** val rev : 'a1 list -> 'a1 list **)

let rec rev = function
| [] -> []
| x :: l' -> app (rev l') (x :: [])

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l a0 =
  match l with
  | [] -> a0
  | b :: l0 -> fold_left f l0 (f a0 b)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l0 -> (||) (f a) (existsb f l0)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

(** val find : ('a1 -> bool) -> 'a1 list -> 'a1 option **)

let rec find f = function
| [] -> None
| x :: tl -> if f x then Some x else find f tl

(** val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list **)

let rec combine l l' =
  match l with
  | [] -> []
  | x :: tl ->
    (match l' with
     | [] -> []
     | y :: tl' -> (x, y) :: (combine tl tl'))

(** val max_uint : Zarith_shim.z -> Zarith_shim.z **)

let max_uint w =
  Zarith_shim.z_pow (Zarith_shim.z_2p Zarith_shim.z_one) w

(** val max_sint : Zarith_shim.z -> Zarith_shim.z **)

let max_sint w =
  Zarith_shim.z_pow (Zarith_shim.z_2p Zarith_shim.z_one)
    (Zarith_shim.z_sub w Zarith_shim.z_one)

(** val to_uintw : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let to_uintw w x =
  Zarith_shim.z_fmod x (max_uint w)

(** val to_sintw : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let to_sintw w x =
  Zarith_shim.z_sub
    (Zarith_shim.z_fmod (Zarith_shim.z_add x (max_sint w)) (max_uint w))
    (max_sint w)

(** val cdiv : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let cdiv =
  Zarith_shim.z_quot

(** val cmod : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let cmod =
  Zarith_shim.z_rem

(** val land0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let land0 =
  Zarith_shim.z_land

(** val lor0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let lor0 =
  Zarith_shim.z_lor

(** val lxor0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let lxor0 =
  Zarith_shim.z_lxor

(** val lnot : Zarith_shim.z -> Zarith_shim.z **)

let lnot x =
  Zarith_shim.z_sub (Zarith_shim.z_opp x) Zarith_shim.z_one

(** val lsl0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let lsl0 =
  Zarith_shim.z_shiftl

(** val lsr0 : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let lsr0 =
  Zarith_shim.z_shiftr

type addr = { base : Zarith_shim.z; offset : Zarith_shim.z }

type malloc = Zarith_shim.z -> Zarith_shim.z

(** val separatedb :
    addr -> Zarith_shim.z -> addr -> Zarith_shim.z -> bool **)

let separatedb p lp q lq =
  (||)
    ((||)
      ((||)
        ((||) (Zarith_shim.z_leb lp Zarith_shim.z_zero)
          (Zarith_shim.z_leb lq Zarith_shim.z_zero))
        (negb (Zarith_shim.z_eqb p.base q.base)))
      (Zarith_shim.z_leb (Zarith_shim.z_add q.offset lq) p.offset))
    (Zarith_shim.z_leb (Zarith_shim.z_add p.offset lp) q.offset)

(** val includedb : addr -> Zarith_shim.z -> addr -> Zarith_shim.z -> bool **)

let includedb p lp q lq =
  (||) (negb (Zarith_shim.z_gtb lp Zarith_shim.z_zero))
    ((&&)
      ((&&)
        ((&&) (Zarith_shim.z_geb lq Zarith_shim.z_zero)
          (Zarith_shim.z_eqb p.base q.base))
        (Zarith_shim.z_leb q.offset p.offset))
      (Zarith_shim.z_leb (Zarith_shim.z_add p.offset lp)
        (Zarith_shim.z_add q.offset lq)))

(** val valid_rwb : malloc -> addr -> Zarith_shim.z -> bool **)

let valid_rwb m p n0 =
  (||) (negb (Zarith_shim.z_gtb n0 Zarith_shim.z_zero))
    ((&&)
      ((&&) (Zarith_shim.z_ltb Zarith_shim.z_zero p.base)
        (Zarith_shim.z_leb Zarith_shim.z_zero p.offset))
      (Zarith_shim.z_leb (Zarith_shim.z_add p.offset n0) (m p.base)))

(** val decode_le : Zarith_shim.z list -> Zarith_shim.z **)

let rec decode_le = function
| [] -> Zarith_shim.z_zero
| b :: tl ->
  Zarith_shim.z_add b
    (Zarith_shim.z_mul (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
      (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
      (Zarith_shim.z_2p Zarith_shim.z_one)))))))) (decode_le tl))

(** val encode_le : int -> Zarith_shim.z -> Zarith_shim.z list **)

let rec encode_le n0 v =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> [])
    (fun k ->
    (Zarith_shim.z_rem v (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
      (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
      (Zarith_shim.z_2p Zarith_shim.z_one))))))))) :: (encode_le k
                                                        (Zarith_shim.z_quot v
                                                          (Zarith_shim.z_2p
                                                          (Zarith_shim.z_2p
                                                          (Zarith_shim.z_2p
                                                          (Zarith_shim.z_2p
                                                          (Zarith_shim.z_2p
                                                          (Zarith_shim.z_2p
                                                          (Zarith_shim.z_2p
                                                          (Zarith_shim.z_2p
                                                          Zarith_shim.z_one)))))))))))
    n0

type block = Zarith_shim.z -> Zarith_shim.z

(** val bset : block -> Zarith_shim.z -> Zarith_shim.z -> block **)

let bset b o v i =
  if Zarith_shim.z_eqb i o then v else b i

(** val to_seq_n : block -> Zarith_shim.z -> int -> Zarith_shim.z list **)

let rec to_seq_n a b n0 =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> [])
    (fun k ->
    (a b) :: (to_seq_n a (Zarith_shim.z_add b Zarith_shim.z_one) k))
    n0

(** val to_seq :
    block -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z list **)

let to_seq a b e =
  to_seq_n a b (Z.to_nat (Zarith_shim.z_sub e b))

(** val bwrite_seq : block -> Zarith_shim.z -> Zarith_shim.z list -> block **)

let rec bwrite_seq b o = function
| [] -> b
| h :: tl ->
  bset (bwrite_seq b (Zarith_shim.z_add o Zarith_shim.z_one) tl) o h

type memory = Zarith_shim.z -> block

(** val mset : memory -> Zarith_shim.z -> block -> memory **)

let mset m k b i =
  if Zarith_shim.z_eqb i k then b else m i

(** val memcpy_upstream :
    memory -> addr -> memory -> addr -> Zarith_shim.z -> memory **)

let memcpy_upstream mt pt0 ms ps size =
  mset mt pt0.base
    (bwrite_seq (mt pt0.base) pt0.offset (to_seq (ms ps.base) ps.offset size))

(** val memcpy_fixed :
    memory -> addr -> memory -> addr -> Zarith_shim.z -> memory **)

let memcpy_fixed mt pt0 ms ps size =
  mset mt pt0.base
    (bwrite_seq (mt pt0.base) pt0.offset
      (to_seq (ms ps.base) ps.offset (Zarith_shim.z_add ps.offset size)))

(** val repeat_n : 'a1 list -> int -> 'a1 list **)

let rec repeat_n xs n0 =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> [])
    (fun k -> app xs (repeat_n xs k))
    n0

(** val vrepeat : 'a1 list -> Zarith_shim.z -> 'a1 list **)

let vrepeat xs n0 =
  repeat_n xs (Z.to_nat n0)

(** val vnth : 'a1 -> 'a1 list -> Zarith_shim.z -> 'a1 **)

let vnth dflt l n0 =
  nth (Z.to_nat n0) l dflt

type cell = int

type value =
| VPtr of cell
| VInt of Zarith_shim.z

type pexp =
| EAddr of cell
| ERead of cell
| EDeref of cell
| ERoundTrip of pexp
| EInt of Zarith_shim.z

type stmt =
| SAssign of cell * pexp
| SStore of cell * pexp
| SCopy of cell list * cell list

type state = cell -> value

(** val upd : state -> cell -> value -> state **)

let upd st c v d =
  if Nat.eqb d c then v else st d

(** val eval : state -> pexp -> value **)

let rec eval st = function
| EAddr c -> VPtr c
| ERead c -> st c
| EDeref c ->
  (match st c with
   | VPtr d -> st d
   | VInt _ -> VInt Zarith_shim.z_zero)
| ERoundTrip e' -> eval st e'
| EInt z0 -> VInt z0

(** val copy : state -> state -> cell list -> cell list -> state **)

let rec copy st0 st dst src =
  match dst with
  | [] -> st
  | d :: dl ->
    (match src with
     | [] -> st
     | s :: sl -> copy st0 (upd st d (st0 s)) dl sl)

(** val exec_stmt : state -> stmt -> state **)

let exec_stmt st = function
| SAssign (c, e) -> upd st c (eval st e)
| SStore (c, e) ->
  (match st c with
   | VPtr d -> upd st d (eval st e)
   | VInt _ -> st)
| SCopy (dst, src) -> copy st st dst src

(** val exec : state -> stmt list -> state **)

let exec st p =
  fold_left exec_stmt p st

type node = int

type sol = { rg : (cell -> node); pt : (node -> node) }

(** val enode : sol -> pexp -> node option **)

let rec enode s = function
| EAddr c -> Some (s.rg c)
| ERead c -> Some (s.pt (s.rg c))
| EDeref c -> Some (s.pt (s.pt (s.rg c)))
| ERoundTrip e' -> enode s e'
| EInt _ -> None

(** val oeqb : node -> node option -> bool **)

let oeqb a = function
| Some n0 -> Nat.eqb a n0
| None -> true

(** val sat_copyb : sol -> cell list -> cell list -> bool **)

let rec sat_copyb s dst src =
  match dst with
  | [] -> true
  | d :: dl ->
    (match src with
     | [] -> true
     | c :: cl ->
       (&&) (Nat.eqb (s.pt (s.rg d)) (s.pt (s.rg c))) (sat_copyb s dl cl))

(** val sat_stmtb : sol -> stmt -> bool **)

let sat_stmtb s = function
| SAssign (c, e) -> oeqb (s.pt (s.rg c)) (enode s e)
| SStore (c, e) -> oeqb (s.pt (s.pt (s.rg c))) (enode s e)
| SCopy (dst, src) -> sat_copyb s dst src

(** val checkb : sol -> stmt list -> bool **)

let checkb s p =
  forallb (sat_stmtb s) p

type ufs = { uf_rep : (node -> node); uf_pt : (node -> node option);
             uf_next : node }

(** val uf_merge : ufs -> node -> node -> ufs **)

let uf_merge u a b =
  let ra = u.uf_rep a in
  let rb = u.uf_rep b in
  { uf_rep = (fun x -> let r = u.uf_rep x in if Nat.eqb r ra then rb else r);
  uf_pt = (fun x ->
  if Nat.eqb x rb
  then (match u.uf_pt rb with
        | Some p -> Some p
        | None -> u.uf_pt ra)
  else u.uf_pt x); uf_next = u.uf_next }

(** val uf_union : int -> ufs -> node -> node -> ufs **)

let rec uf_union fuel u a b =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> u)
    (fun f ->
    let ra = u.uf_rep a in
    let rb = u.uf_rep b in
    if Nat.eqb ra rb
    then u
    else let pa = u.uf_pt ra in
         let pb = u.uf_pt rb in
         let u1 = uf_merge u ra rb in
         (match pa with
          | Some x -> (match pb with
                       | Some y -> uf_union f u1 x y
                       | None -> u1)
          | None -> u1))
    fuel

(** val uf_pointee : ufs -> node -> ufs * node **)

let uf_pointee u a =
  let ra = u.uf_rep a in
  (match u.uf_pt ra with
   | Some p -> (u, (u.uf_rep p))
   | None ->
     let n0 = u.uf_next in
     ({ uf_rep = u.uf_rep; uf_pt = (fun x ->
     if Nat.eqb x ra then Some n0 else u.uf_pt x); uf_next = (Stdlib.succ
     n0) }, n0))

(** val uf_enode : int -> ufs -> pexp -> ufs * node option **)

let rec uf_enode fuel u = function
| EAddr c -> (u, (Some c))
| ERead c -> let (u1, n0) = uf_pointee u c in (u1, (Some n0))
| EDeref c ->
  let (u1, n0) = uf_pointee u c in
  let (u2, m) = uf_pointee u1 n0 in (u2, (Some m))
| ERoundTrip e' -> uf_enode fuel u e'
| EInt _ -> (u, None)

(** val uf_stmt : int -> ufs -> stmt -> ufs **)

let uf_stmt fuel u = function
| SAssign (c, e) ->
  let (u1, n0) = uf_pointee u c in
  let (u2, m) = uf_enode fuel u1 e in
  (match m with
   | Some k -> uf_union fuel u2 n0 k
   | None -> u2)
| SStore (c, e) ->
  let (u1, n0) = uf_pointee u c in
  let (u2, n2) = uf_pointee u1 n0 in
  let (u3, m) = uf_enode fuel u2 e in
  (match m with
   | Some k -> uf_union fuel u3 n2 k
   | None -> u3)
| SCopy (dst, src) ->
  fold_left (fun u0 dc ->
    let (u1, n0) = uf_pointee u0 (fst dc) in
    let (u2, m) = uf_pointee u1 (snd dc) in uf_union fuel u2 n0 m)
    (combine dst src) u

(** val uf_sol : ufs -> sol **)

let uf_sol u =
  { rg = (fun c -> u.uf_rep c); pt = (fun n0 ->
    match u.uf_pt (u.uf_rep n0) with
    | Some p -> u.uf_rep p
    | None -> u.uf_next) }

(** val solve_raw : int -> int -> int -> stmt list -> ufs **)

let solve_raw ncells fuel rounds p =
  let u0 = { uf_rep = (fun x -> x); uf_pt = (fun _ -> None); uf_next =
    ncells }
  in
  let rec iter0 r u =
    (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
      (fun _ -> u)
      (fun r' -> iter0 r' (fold_left (uf_stmt fuel) p u))
      r
  in iter0 rounds u0

(** val solve : int -> stmt list -> sol option **)

let solve ncells p =
  let fuel = Stdlib.succ
    ((+) ncells
      (mul (Stdlib.succ (Stdlib.succ (Stdlib.succ (Stdlib.succ 0))))
        (length p)))
  in
  let s =
    uf_sol
      (solve_raw ncells
        (mul (Stdlib.succ (Stdlib.succ (Stdlib.succ (Stdlib.succ 0)))) fuel)
        (Stdlib.succ (length p)) p)
  in
  if checkb s p then Some s else None

type rgraph = { parents : (int -> int list); depth : (int -> int) }

(** val incl_search :
    (int -> int -> bool) -> rgraph -> int -> int -> int -> bool **)

let rec incl_search prune g fuel t n0 =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> false)
    (fun f ->
    if Nat.eqb n0 t
    then true
    else if prune (g.depth n0) (g.depth t)
         then existsb (incl_search prune g f t) (g.parents n0)
         else false)
    fuel

(** val prune_upstream : int -> int -> bool **)

let prune_upstream =
  Nat.leb

(** val prune_fixed : int -> int -> bool **)

let prune_fixed d dt =
  Nat.leb dt d

(** val included_upstream : rgraph -> int -> int -> bool **)

let included_upstream g s t =
  incl_search prune_upstream g (Stdlib.succ (g.depth s)) t s

(** val included_fixed : rgraph -> int -> int -> bool **)

let included_fixed g s t =
  incl_search prune_fixed g (Stdlib.succ (g.depth s)) t s

(** val separated_r :
    (rgraph -> int -> int -> bool) -> rgraph -> int -> int -> bool **)

let separated_r incl g r1 r2 =
  (&&) (negb (incl g r1 r2)) (negb (incl g r2 r1))

(** val may_alias : sol -> cell -> cell -> bool **)

let may_alias s p q =
  Nat.eqb (s.pt (s.rg p)) (s.pt (s.rg q))

(** val st_zero : state **)

let st_zero _ =
  VInt Zarith_shim.z_zero

(** val sep_memval_upstream :
    addr -> Zarith_shim.z -> addr -> Zarith_shim.z -> bool **)

let sep_memval_upstream p lp q lq =
  (&&) (Zarith_shim.z_eqb p.base q.base)
    ((||) (Zarith_shim.z_leb (Zarith_shim.z_add q.offset lq) p.offset)
      (Zarith_shim.z_leb (Zarith_shim.z_add p.offset lp) q.offset))

type rinput =
| RIntToPtr
| RField of Zarith_shim.z * Zarith_shim.z
| RIncompleteArray
| RPlain

(** val region_node_upstream : rinput -> int option **)

let region_node_upstream = function
| RField (_, len) ->
  if Zarith_shim.z_leb len Zarith_shim.z_zero
  then None
  else Some (Stdlib.succ 0)
| RPlain -> Some 0
| _ -> None

(** val region_node_fixed : rinput -> int option **)

let region_node_fixed = function
| RIntToPtr -> Some (Stdlib.succ (Stdlib.succ 0))
| RField (_, len) ->
  if Zarith_shim.z_leb len Zarith_shim.z_zero
  then Some (Stdlib.succ (Stdlib.succ (Stdlib.succ 0)))
  else Some (Stdlib.succ 0)
| RIncompleteArray -> Some (Stdlib.succ (Stdlib.succ (Stdlib.succ 0)))
| RPlain -> Some 0

type rstep =
| RS
| RI

type robj =
| OInt
| OArray of robj
| OPtr of robj

(** val obj_of_path_upstream : robj -> rstep list -> robj option **)

let rec obj_of_path_upstream o = function
| [] -> Some o
| r :: tl ->
  (match r with
   | RS -> (match o with
            | OPtr t -> obj_of_path_upstream t tl
            | _ -> None)
   | RI -> (match o with
            | OArray t -> obj_of_path_upstream t tl
            | _ -> None))

(** val obj_of_path_fixed : robj -> rstep list -> robj option **)

let rec obj_of_path_fixed o = function
| [] -> Some o
| r :: tl ->
  (match r with
   | RS -> (match o with
            | OPtr t -> obj_of_path_fixed t tl
            | _ -> None)
   | RI ->
     (match o with
      | OArray t -> obj_of_path_fixed t tl
      | _ -> obj_of_path_fixed o tl))

(** val bind_targets_upstream : int -> int list -> int list option **)

let bind_targets_upstream nargs arities =
  if forallb (Nat.eqb nargs) arities then Some arities else None

(** val bind_targets_fixed : int -> int list -> int list option **)

let bind_targets_fixed nargs arities =
  Some (filter (Nat.eqb nargs) arities)

(** val api_to_uint : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_to_uint =
  to_uintw

(** val api_to_sint : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_to_sint =
  to_sintw

(** val api_cdiv : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_cdiv =
  cdiv

(** val api_cmod : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_cmod =
  cmod

(** val api_land : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_land =
  land0

(** val api_lor : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_lor =
  lor0

(** val api_lxor : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_lxor =
  lxor0

(** val api_lnot : Zarith_shim.z -> Zarith_shim.z **)

let api_lnot =
  lnot

(** val api_lsl : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_lsl =
  lsl0

(** val api_lsr : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_lsr =
  lsr0

(** val api_bit_test : Zarith_shim.z -> Zarith_shim.z -> bool **)

let api_bit_test =
  (fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)

(** val api_separated :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> bool **)

let api_separated b1 o1 l1 b2 o2 l2 =
  separatedb { base = b1; offset = o1 } l1 { base = b2; offset = o2 } l2

(** val api_included :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> bool **)

let api_included b1 o1 l1 b2 o2 l2 =
  includedb { base = b1; offset = o1 } l1 { base = b2; offset = o2 } l2

(** val api_sep_memval_upstream :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> bool **)

let api_sep_memval_upstream b1 o1 l1 b2 o2 l2 =
  sep_memval_upstream { base = b1; offset = o1 } l1 { base = b2; offset = o2 }
    l2

(** val api_valid_rw :
    (Zarith_shim.z * Zarith_shim.z) list -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> bool **)

let api_valid_rw sizes b o n0 =
  valid_rwb (fun k ->
    match find (fun e -> Zarith_shim.z_eqb (fst e) k) sizes with
    | Some e -> snd e
    | None -> Zarith_shim.z_zero) { base = b; offset = o } n0

(** val api_decode : Zarith_shim.z list -> Zarith_shim.z **)

let api_decode =
  decode_le

(** val api_encode : int -> Zarith_shim.z -> Zarith_shim.z list **)

let api_encode =
  encode_le

(** val api_decode_be : Zarith_shim.z list -> Zarith_shim.z **)

let api_decode_be l =
  decode_le (rev l)

(** val mem_of_list :
    ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list -> memory **)

let mem_of_list l b o =
  match find (fun e ->
          (&&) (Zarith_shim.z_eqb (fst (fst e)) b)
            (Zarith_shim.z_eqb (snd (fst e)) o))
          l with
  | Some e -> snd e
  | None -> Zarith_shim.z_zero

(** val api_memcpy_read :
    ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list ->
    ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_memcpy_read mt ms tb to0 sb so size b o =
  memcpy_fixed (mem_of_list mt) { base = tb; offset = to0 } (mem_of_list ms)
    { base = sb; offset = so } size b o

(** val api_memcpy_read_upstream :
    ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list ->
    ((Zarith_shim.z * Zarith_shim.z) * Zarith_shim.z) list -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let api_memcpy_read_upstream mt ms tb to0 sb so size b o =
  memcpy_upstream (mem_of_list mt) { base = tb; offset = to0 }
    (mem_of_list ms) { base = sb; offset = so } size b o

(** val api_vrepeat :
    Zarith_shim.z list -> Zarith_shim.z -> Zarith_shim.z list **)

let api_vrepeat =
  vrepeat

(** val api_vnth : Zarith_shim.z list -> Zarith_shim.z -> Zarith_shim.z **)

let api_vnth l n0 =
  vnth Zarith_shim.z_zero l n0

(** val graph_of_list : (int * (int list * int)) list -> rgraph **)

let graph_of_list l =
  { parents = (fun n0 ->
    match find (fun e -> Nat.eqb (fst e) n0) l with
    | Some e -> fst (snd e)
    | None -> []); depth = (fun n0 ->
    match find (fun e -> Nat.eqb (fst e) n0) l with
    | Some e -> snd (snd e)
    | None -> 0) }

(** val api_region_included :
    (int * (int list * int)) list -> int -> int -> bool **)

let api_region_included g s t =
  included_fixed (graph_of_list g) s t

(** val api_region_included_upstream :
    (int * (int list * int)) list -> int -> int -> bool **)

let api_region_included_upstream g s t =
  included_upstream (graph_of_list g) s t

(** val api_region_separated :
    (int * (int list * int)) list -> int -> int -> bool **)

let api_region_separated g s t =
  separated_r included_fixed (graph_of_list g) s t

(** val api_region_separated_upstream :
    (int * (int list * int)) list -> int -> int -> bool **)

let api_region_separated_upstream g s t =
  separated_r included_upstream (graph_of_list g) s t

(** val api_exec_target : stmt list -> cell -> cell option **)

let api_exec_target p c =
  match exec st_zero p c with
  | VPtr d -> Some d
  | VInt _ -> None

(** val api_may_alias : int -> stmt list -> cell -> cell -> bool option **)

let api_may_alias ncells p a b =
  match solve ncells p with
  | Some s -> Some (may_alias s a b)
  | None -> None

(** val drop_upstream : stmt list -> stmt list **)

let rec drop_upstream = function
| [] -> []
| t :: tl ->
  (match t with
   | SAssign (_, e) ->
     (match e with
      | ERoundTrip _ -> drop_upstream tl
      | _ -> t :: (drop_upstream tl))
   | SStore (_, e) ->
     (match e with
      | ERoundTrip _ -> drop_upstream tl
      | _ -> t :: (drop_upstream tl))
   | SCopy (_, _) -> drop_upstream tl)

(** val api_may_alias_upstream :
    int -> stmt list -> cell -> cell -> bool option **)

let api_may_alias_upstream ncells p a b =
  match solve ncells (drop_upstream p) with
  | Some s -> Some (may_alias s a b)
  | None -> None

(** val api_check : int -> stmt list -> bool **)

let api_check ncells p =
  match solve ncells p with
  | Some _ -> true
  | None -> false

(** val api_region_node : rinput -> int option **)

let api_region_node =
  region_node_fixed

(** val api_region_node_upstream : rinput -> int option **)

let api_region_node_upstream =
  region_node_upstream

(** val api_obj_path : robj -> rstep list -> robj option **)

let api_obj_path =
  obj_of_path_fixed

(** val api_obj_path_upstream : robj -> rstep list -> robj option **)

let api_obj_path_upstream =
  obj_of_path_upstream

(** val api_bind_targets : int -> int list -> int list option **)

let api_bind_targets =
  bind_targets_fixed

(** val api_bind_targets_upstream : int -> int list -> int list option **)

let api_bind_targets_upstream =
  bind_targets_upstream
