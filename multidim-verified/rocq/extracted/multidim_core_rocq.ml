
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option **)

let option_map f = function
| Some a -> Some (f a)
| None -> None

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



(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

module Nat =
 struct
  (** val leb : int -> int -> bool **)

  let rec leb n m =
    (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
      (fun _ -> true)
      (fun n' ->
      (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
        (fun _ -> false)
        (fun m' -> leb n' m')
        m)
      n

  (** val max : int -> int -> int **)

  let rec max n m =
    (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
      (fun _ -> m)
      (fun n' ->
      (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
        (fun _ -> n)
        (fun m' -> Stdlib.succ (max n' m'))
        m)
      n
 end

module Pos =
 struct
  type mask =
  | IsNul
  | IsPos of Zarith_shim.z
  | IsNeg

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

module Coq_Pos =
 struct
  type mask = Pos.mask =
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

  (** val size_nat : Zarith_shim.z -> int **)

  let rec size_nat p =
    Zarith_shim.z_pos_case
      (fun p0 -> Stdlib.succ (size_nat p0))
      (fun p0 -> Stdlib.succ (size_nat p0))
      (fun _ -> Stdlib.succ 0)
      p

  (** val gcdn : int -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

  let rec gcdn n a b =
    (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
      (fun _ -> Zarith_shim.z_one)
      (fun n0 ->
      Zarith_shim.z_pos_case
        (fun a' ->
        Zarith_shim.z_pos_case
          (fun b' ->
          (fun fEq fLt fGt c -> if c = 0 then fEq () else if c < 0 then fLt () else fGt ())
            (fun _ -> a)
            (fun _ ->
            gcdn n0
              ((fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))
                b' a')
              a)
            (fun _ ->
            gcdn n0
              ((fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))
                a' b')
              b)
            (Zarith_shim.z_compare a' b'))
          (fun b0 -> gcdn n0 a b0)
          (fun _ -> Zarith_shim.z_one)
          b)
        (fun a0 ->
        Zarith_shim.z_pos_case
          (fun _ -> gcdn n0 a0 b)
          (fun b0 -> Zarith_shim.z_2p (gcdn n0 a0 b0))
          (fun _ -> Zarith_shim.z_one)
          b)
        (fun _ -> Zarith_shim.z_one)
        a)
      n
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

(** val rev : 'a1 list -> 'a1 list **)

let rec rev = function
| [] -> []
| x :: l' -> app (rev l') (x :: [])

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| [] -> []
| x :: l0 -> app (f x) (flat_map f l0)

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l a0 =
  match l with
  | [] -> a0
  | b :: l0 -> fold_left f l0 (f a0 b)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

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

type itv = { min : Zarith_shim.z option; max0 : Zarith_shim.z option;
             rem : Zarith_shim.z; modu : Zarith_shim.z }

type 'a or_bottom =
| Bottom
| Value of 'a

(** val min_is_lower :
    Zarith_shim.z option -> Zarith_shim.z option -> bool **)

let min_is_lower mn1 mn2 =
  match mn1 with
  | Some m1 ->
    (match mn2 with
     | Some m2 -> Zarith_shim.z_leb m1 m2
     | None -> false)
  | None -> true

(** val max_is_greater :
    Zarith_shim.z option -> Zarith_shim.z option -> bool **)

let max_is_greater mx1 mx2 =
  match mx1 with
  | Some m1 ->
    (match mx2 with
     | Some m2 -> Zarith_shim.z_geb m1 m2
     | None -> false)
  | None -> true

(** val min_min :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option **)

let min_min x y =
  match x with
  | Some a ->
    (match y with
     | Some b -> Some (Zarith_shim.z_min a b)
     | None -> None)
  | None -> None

(** val max_max :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option **)

let max_max x y =
  match x with
  | Some a ->
    (match y with
     | Some b -> Some (Zarith_shim.z_max a b)
     | None -> None)
  | None -> None

(** val bound_eqb : Zarith_shim.z option -> Zarith_shim.z option -> bool **)

let bound_eqb x y =
  match x with
  | Some a -> (match y with
               | Some b -> Zarith_shim.z_eqb a b
               | None -> false)
  | None -> (match y with
             | Some _ -> false
             | None -> true)

(** val itv_eqb : itv -> itv -> bool **)

let itv_eqb t1 t2 =
  (&&)
    ((&&) ((&&) (bound_eqb t1.min t2.min) (bound_eqb t1.max0 t2.max0))
      (Zarith_shim.z_eqb t1.rem t2.rem))
    (Zarith_shim.z_eqb t1.modu t2.modu)

(** val round_up_to_r :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let round_up_to_r z0 r m =
  Zarith_shim.z_add
    (Zarith_shim.z_add
      (Zarith_shim.z_mul
        (Zarith_shim.z_fdiv
          (Zarith_shim.z_sub (Zarith_shim.z_sub z0 r) Zarith_shim.z_one) m)
        m)
      r)
    m

(** val round_down_to_r :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

let round_down_to_r z0 r m =
  Zarith_shim.z_add
    (Zarith_shim.z_mul (Zarith_shim.z_fdiv (Zarith_shim.z_sub z0 r) m) m) r

(** val top : itv **)

let top =
  { min = None; max0 = None; rem = Zarith_shim.z_zero; modu =
    Zarith_shim.z_one }

(** val inject_singleton : Zarith_shim.z -> itv **)

let inject_singleton e =
  { min = (Some e); max0 = (Some e); rem = Zarith_shim.z_zero; modu =
    Zarith_shim.z_one }

(** val make_or_bottom :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
    Zarith_shim.z -> itv or_bottom **)

let make_or_bottom mn mx r m =
  match mn with
  | Some a ->
    (match mx with
     | Some b ->
       if Zarith_shim.z_gtb a b
       then Bottom
       else Value { min = mn; max0 = mx; rem = r; modu = m }
     | None -> Value { min = mn; max0 = mx; rem = r; modu = m })
  | None -> Value { min = mn; max0 = mx; rem = r; modu = m }

(** val rem_is_included :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> bool **)

let rem_is_included r1 m1 r2 m2 =
  (&&) (Zarith_shim.z_eqb (Zarith_shim.z_fmod m1 m2) Zarith_shim.z_zero)
    (Zarith_shim.z_eqb (Zarith_shim.z_fmod r1 m2) r2)

(** val is_included : itv -> itv -> bool **)

let is_included t1 t2 =
  (&&) ((&&) (min_is_lower t2.min t1.min) (max_is_greater t2.max0 t1.max0))
    (rem_is_included t1.rem t1.modu t2.rem t2.modu)

(** val euclid_ext_aux :
    Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z * (Zarith_shim.z * Zarith_shim.z) **)

let rec euclid_ext_aux b a =
  if Zarith_shim.z_leb b Zarith_shim.z_zero
  then (a, (Zarith_shim.z_one, Zarith_shim.z_zero))
  else let q = Zarith_shim.z_fdiv a b in
       let r = Zarith_shim.z_fmod a b in
       let (g, p) = euclid_ext_aux r b in
       let (u, v) = p in
       (g, (v, (Zarith_shim.z_sub u (Zarith_shim.z_mul q v))))

(** val euclid_ext :
    Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z * (Zarith_shim.z * Zarith_shim.z) **)

let euclid_ext a b =
  euclid_ext_aux b a

(** val join : itv -> itv -> itv **)

let join t1 t2 =
  let m =
    Zarith_shim.z_gcd (Zarith_shim.z_gcd t1.modu t2.modu)
      (Zarith_shim.z_abs (Zarith_shim.z_sub t1.rem t2.rem))
  in
  let r = Zarith_shim.z_fmod t1.rem m in
  let mn = min_min t1.min t2.min in
  let mx = max_max t1.max0 t2.max0 in
  { min = mn; max0 = mx; rem = r; modu = m }

(** val compute_first_common :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z option **)

let compute_first_common mn1 mn2 r m =
  match mn1 with
  | Some a1 ->
    (match mn2 with
     | Some a2 -> Some (round_up_to_r (Zarith_shim.z_max a1 a2) r m)
     | None -> Some (round_up_to_r a1 r m))
  | None ->
    (match mn2 with
     | Some a -> Some (round_up_to_r a r m)
     | None -> None)

(** val compute_last_common :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z option **)

let compute_last_common mx1 mx2 r m =
  match mx1 with
  | Some b1 ->
    (match mx2 with
     | Some b2 -> Some (round_down_to_r (Zarith_shim.z_min b1 b2) r m)
     | None -> Some (round_down_to_r b1 r m))
  | None ->
    (match mx2 with
     | Some b -> Some (round_down_to_r b r m)
     | None -> None)

(** val narrow : itv -> itv -> itv or_bottom **)

let narrow t1 t2 =
  let (g, p) = euclid_ext t1.modu t2.modu in
  let (u, _) = p in
  let diff = Zarith_shim.z_sub t2.rem t1.rem in
  if Zarith_shim.z_eqb (Zarith_shim.z_fmod diff g) Zarith_shim.z_zero
  then let k1 = Zarith_shim.z_mul u (Zarith_shim.z_fdiv diff g) in
       let x0 = Zarith_shim.z_add t1.rem (Zarith_shim.z_mul k1 t1.modu) in
       let m = Zarith_shim.z_lcm t1.modu t2.modu in
       let r = Zarith_shim.z_fmod x0 m in
       let mn = compute_first_common t1.min t2.min r m in
       let mx = compute_last_common t1.max0 t2.max0 r m in
       make_or_bottom mn mx r m
  else Bottom

(** val nearest_le_acc :
    Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z list ->
    Zarith_shim.z option **)

let rec nearest_le_acc target best = function
| [] -> best
| h :: tl ->
  if Zarith_shim.z_leb h target
  then let best' =
         match best with
         | Some b -> Some (Zarith_shim.z_max b h)
         | None -> Some h
       in
       nearest_le_acc target best' tl
  else nearest_le_acc target best tl

(** val nearest_le :
    Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z option **)

let nearest_le target hs =
  nearest_le_acc target None hs

(** val nearest_ge_acc :
    Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z list ->
    Zarith_shim.z option **)

let rec nearest_ge_acc target best = function
| [] -> best
| h :: tl ->
  if Zarith_shim.z_leb target h
  then let best' =
         match best with
         | Some b -> Some (Zarith_shim.z_min b h)
         | None -> Some h
       in
       nearest_ge_acc target best' tl
  else nearest_ge_acc target best tl

(** val nearest_ge :
    Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z option **)

let nearest_ge target hs =
  nearest_ge_acc target None hs

(** val widen : Zarith_shim.z list -> itv -> itv -> itv **)

let widen hints t1 t2 =
  if itv_eqb t1 t2
  then t2
  else let m =
         Zarith_shim.z_gcd (Zarith_shim.z_gcd t1.modu t2.modu)
           (Zarith_shim.z_abs (Zarith_shim.z_sub t1.rem t2.rem))
       in
       let r = Zarith_shim.z_fmod t1.rem m in
       let mn_base = min_min t1.min t2.min in
       let mx_base = max_max t1.max0 t2.max0 in
       let mn =
         if bound_eqb t1.min mn_base
         then mn_base
         else (match mn_base with
               | Some b ->
                 (match nearest_le b hints with
                  | Some v -> Some (round_up_to_r v r m)
                  | None -> None)
               | None -> None)
       in
       let mx =
         if bound_eqb t1.max0 mx_base
         then mx_base
         else (match mx_base with
               | Some b ->
                 (match nearest_ge b hints with
                  | Some v -> Some (round_down_to_r v r m)
                  | None -> None)
               | None -> None)
       in
       { min = mn; max0 = mx; rem = r; modu = m }

type base_id = Zarith_shim.z

type var_id = Zarith_shim.z

type field_id = Zarith_shim.z

type comp_id = Zarith_shim.z

type base_id0 = base_id

type init =
| SurelyInit
| MaybeUninit

(** val init_eqb : init -> init -> bool **)

let init_eqb i1 i2 =
  match i1 with
  | SurelyInit -> (match i2 with
                   | SurelyInit -> true
                   | MaybeUninit -> false)
  | MaybeUninit -> (match i2 with
                    | SurelyInit -> false
                    | MaybeUninit -> true)

(** val init_is_included : init -> init -> bool **)

let init_is_included i1 i2 =
  match i1 with
  | SurelyInit -> true
  | MaybeUninit -> (match i2 with
                    | SurelyInit -> false
                    | MaybeUninit -> true)

(** val init_join : init -> init -> init **)

let init_join i1 i2 =
  match i1 with
  | SurelyInit -> i2
  | MaybeUninit -> MaybeUninit

(** val init_meet : init -> init -> init **)

let init_meet i1 i2 =
  match i1 with
  | SurelyInit -> SurelyInit
  | MaybeUninit -> i2

type bases =
| BasesTop
| BasesSet of base_id0 list

(** val zmem : Zarith_shim.z -> Zarith_shim.z list -> bool **)

let rec zmem b = function
| [] -> false
| x :: q -> (||) (Zarith_shim.z_eqb x b) (zmem b q)

(** val bases_empty : bases **)

let bases_empty =
  BasesSet []

(** val bases_is_empty : bases -> bool **)

let bases_is_empty = function
| BasesTop -> false
| BasesSet l -> (match l with
                 | [] -> true
                 | _ :: _ -> false)

(** val bases_is_included : bases -> bases -> bool **)

let bases_is_included bs1 bs2 =
  match bs1 with
  | BasesTop -> (match bs2 with
                 | BasesTop -> true
                 | BasesSet _ -> false)
  | BasesSet l1 ->
    (match bs2 with
     | BasesTop -> true
     | BasesSet l2 -> forallb (fun b -> zmem b l2) l1)

(** val bases_join : bases -> bases -> bases **)

let bases_join bs1 bs2 =
  match bs1 with
  | BasesTop -> BasesTop
  | BasesSet l1 ->
    (match bs2 with
     | BasesTop -> BasesTop
     | BasesSet l2 ->
       BasesSet (app l1 (filter (fun b -> negb (zmem b l1)) l2)))

(** val bases_eqb : bases -> bases -> bool **)

let bases_eqb bs1 bs2 =
  (&&) (bases_is_included bs1 bs2) (bases_is_included bs2 bs1)

type bit =
| BUninit
| BZero of init
| BAny of bases * init

(** val bit_zero : bit **)

let bit_zero =
  BZero SurelyInit

(** val bit_top : bit **)

let bit_top =
  BAny (BasesTop, MaybeUninit)

(** val bit_is_any : bit -> bool **)

let bit_is_any = function
| BAny (_, _) -> true
| _ -> false

(** val bit_init : bit -> init **)

let bit_init = function
| BUninit -> MaybeUninit
| BZero i -> i
| BAny (_, i) -> i

(** val bit_is_included : bit -> bit -> bool **)

let bit_is_included d1 d2 =
  (&&) (init_is_included (bit_init d1) (bit_init d2))
    (match d1 with
     | BUninit -> true
     | BZero _ -> (match d2 with
                   | BUninit -> false
                   | _ -> true)
     | BAny (s1, _) ->
       (match d2 with
        | BAny (s2, _) -> bases_is_included s1 s2
        | _ -> false))

(** val bit_join : bit -> bit -> bit **)

let bit_join d1 d2 =
  match d1 with
  | BUninit ->
    (match d2 with
     | BUninit -> BUninit
     | BZero _ -> BZero MaybeUninit
     | BAny (s, i) -> BAny (s, (init_join i (bit_init d1))))
  | BZero i1 ->
    (match d2 with
     | BUninit -> BZero MaybeUninit
     | BZero i2 -> BZero (init_join i1 i2)
     | BAny (s, i) -> BAny (s, (init_join i (bit_init d1))))
  | BAny (s, i) ->
    (match d2 with
     | BAny (s2, i2) -> BAny ((bases_join s s2), (init_join i i2))
     | _ -> BAny (s, (init_join i (bit_init d2))))

(** val bit_eqb : bit -> bit -> bool **)

let bit_eqb d1 d2 =
  match d1 with
  | BUninit -> (match d2 with
                | BUninit -> true
                | _ -> false)
  | BZero i1 -> (match d2 with
                 | BZero i2 -> init_eqb i1 i2
                 | _ -> false)
  | BAny (s1, i1) ->
    (match d2 with
     | BAny (s2, i2) -> (&&) (bases_eqb s1 s2) (init_eqb i1 i2)
     | _ -> false)

type sval =
| SBot
| SInt of itv
| SAny of bases

type mval = { mv_v : sval; mv_init : init }

(** val opt_mod_ok :
    Zarith_shim.z option -> Zarith_shim.z -> Zarith_shim.z -> bool **)

let opt_mod_ok o r m =
  match o with
  | Some a -> Zarith_shim.z_eqb (Zarith_shim.z_fmod a m) r
  | None -> true

(** val itv_wfb : itv -> bool **)

let itv_wfb t =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) (Zarith_shim.z_ltb Zarith_shim.z_zero t.modu)
            (Zarith_shim.z_leb Zarith_shim.z_zero t.rem))
          (Zarith_shim.z_ltb t.rem t.modu))
        (opt_mod_ok t.min t.rem t.modu))
      (opt_mod_ok t.max0 t.rem t.modu))
    (match t.min with
     | Some a ->
       (match t.max0 with
        | Some b -> Zarith_shim.z_leb a b
        | None -> true)
     | None -> true)

(** val itv_is_zero : itv -> bool **)

let itv_is_zero t =
  match t.min with
  | Some a ->
    (match t.max0 with
     | Some b ->
       (&&) (Zarith_shim.z_eqb a Zarith_shim.z_zero)
         (Zarith_shim.z_eqb b Zarith_shim.z_zero)
     | None -> false)
  | None -> false

(** val itv_singleton : itv -> Zarith_shim.z option **)

let itv_singleton t =
  match t.min with
  | Some a ->
    (match t.max0 with
     | Some b -> if Zarith_shim.z_eqb a b then Some a else None
     | None -> None)
  | None -> None

(** val sv_join : sval -> sval -> sval **)

let sv_join s1 s2 =
  match s1 with
  | SBot -> s2
  | SInt a ->
    (match s2 with
     | SBot -> s1
     | SInt b ->
       if (&&) (itv_wfb a) (itv_wfb b) then SInt (join a b) else SInt top
     | SAny bs -> SAny bs)
  | SAny a ->
    (match s2 with
     | SBot -> s1
     | SInt _ -> SAny a
     | SAny b -> SAny (bases_join a b))

(** val sv_widen : Zarith_shim.z list -> sval -> sval -> sval **)

let sv_widen hints s1 s2 =
  match s1 with
  | SBot -> s2
  | SInt a ->
    (match s2 with
     | SBot -> s1
     | SInt b ->
       if (&&) (itv_wfb a) (itv_wfb b)
       then SInt (widen hints a b)
       else SInt top
     | SAny bs -> SAny bs)
  | SAny a ->
    (match s2 with
     | SBot -> s1
     | SInt _ -> SAny a
     | SAny b -> SAny (bases_join a b))

(** val sv_is_included : sval -> sval -> bool **)

let sv_is_included s1 s2 =
  match s1 with
  | SBot -> true
  | SInt a ->
    (match s2 with
     | SBot -> false
     | SInt b -> (&&) ((&&) (itv_wfb a) (itv_wfb b)) (is_included a b)
     | SAny _ -> true)
  | SAny a -> (match s2 with
               | SAny b -> bases_is_included a b
               | _ -> false)

(** val sv_narrow : sval -> sval -> sval option **)

let sv_narrow s1 s2 =
  match s1 with
  | SBot -> None
  | SInt a ->
    (match s2 with
     | SBot -> None
     | SInt b ->
       if (&&) (itv_wfb a) (itv_wfb b)
       then (match narrow a b with
             | Bottom -> None
             | Value t -> Some (SInt t))
       else Some (SInt a)
     | SAny _ -> Some (SInt a))
  | SAny a ->
    (match s2 with
     | SBot -> None
     | SInt b -> Some (SInt b)
     | SAny _ -> Some (SAny a))

(** val mv_join : mval -> mval -> mval **)

let mv_join v1 v2 =
  { mv_v = (sv_join v1.mv_v v2.mv_v); mv_init =
    (init_join v1.mv_init v2.mv_init) }

(** val mv_widen : Zarith_shim.z list -> mval -> mval -> mval **)

let mv_widen hints v1 v2 =
  { mv_v = (sv_widen hints v1.mv_v v2.mv_v); mv_init =
    (init_join v1.mv_init v2.mv_init) }

(** val mv_is_included : mval -> mval -> bool **)

let mv_is_included v1 v2 =
  (&&) (init_is_included v1.mv_init v2.mv_init)
    (sv_is_included v1.mv_v v2.mv_v)

(** val mv_narrow : mval -> mval -> mval option **)

let mv_narrow v1 v2 =
  let i = init_meet v1.mv_init v2.mv_init in
  (match sv_narrow v1.mv_v v2.mv_v with
   | Some s -> Some { mv_v = s; mv_init = i }
   | None ->
     (match i with
      | SurelyInit -> None
      | MaybeUninit -> Some { mv_v = SBot; mv_init = MaybeUninit }))

(** val mv_top : mval **)

let mv_top =
  { mv_v = (SAny BasesTop); mv_init = MaybeUninit }

(** val mv_uninit : mval **)

let mv_uninit =
  { mv_v = SBot; mv_init = MaybeUninit }

(** val mv_of_itv : itv -> mval **)

let mv_of_itv i =
  { mv_v = (SInt i); mv_init = SurelyInit }

(** val mv_of_int : Zarith_shim.z -> mval **)

let mv_of_int z0 =
  mv_of_itv (inject_singleton z0)

(** val mv_of_bit : bit -> mval **)

let mv_of_bit = function
| BUninit -> mv_uninit
| BZero i ->
  { mv_v = (SInt (inject_singleton Zarith_shim.z_zero)); mv_init = i }
| BAny (bs, i) ->
  if bases_is_empty bs
  then { mv_v = (SInt top); mv_init = i }
  else { mv_v = (SAny bs); mv_init = i }

(** val mv_to_bit : mval -> bit **)

let mv_to_bit v =
  match v.mv_v with
  | SBot -> BUninit
  | SInt i ->
    if itv_is_zero i then BZero v.mv_init else BAny (bases_empty, v.mv_init)
  | SAny bs -> BAny (bs, v.mv_init)

(** val mv_to_integer : mval -> Zarith_shim.z option **)

let mv_to_integer v =
  match v.mv_v with
  | SInt i -> itv_singleton i
  | _ -> None

(** val mv_is_initialized : mval -> bool **)

let mv_is_initialized v =
  match v.mv_init with
  | SurelyInit -> true
  | MaybeUninit -> false

type mbound =
| BConst of Zarith_shim.z
| BVar of var_id * Zarith_shim.z

type abound = mbound * Zarith_shim.z

type oracle = var_id -> itv

type side =
| SLeft
| SRight

type bioracle = side -> oracle

type mtyp =
| TVoid
| TInt of Zarith_shim.z * bool
| TFloat of Zarith_shim.z
| TPtr
| TArr of mtyp * Zarith_shim.z option
| TComp of comp_id * bool * Zarith_shim.z option

(** val opt_z_eqb : Zarith_shim.z option -> Zarith_shim.z option -> bool **)

let opt_z_eqb o1 o2 =
  match o1 with
  | Some a -> (match o2 with
               | Some b -> Zarith_shim.z_eqb a b
               | None -> false)
  | None -> (match o2 with
             | Some _ -> false
             | None -> true)

(** val typ_eqb : mtyp -> mtyp -> bool **)

let rec typ_eqb t1 t2 =
  match t1 with
  | TVoid -> (match t2 with
              | TVoid -> true
              | _ -> false)
  | TInt (b1, s1) ->
    (match t2 with
     | TInt (b2, s2) -> (&&) (Zarith_shim.z_eqb b1 b2) (eqb s1 s2)
     | _ -> false)
  | TFloat b1 ->
    (match t2 with
     | TFloat b2 -> Zarith_shim.z_eqb b1 b2
     | _ -> false)
  | TPtr -> (match t2 with
             | TPtr -> true
             | _ -> false)
  | TArr (e1, l1) ->
    (match t2 with
     | TArr (e2, l2) -> (&&) (typ_eqb e1 e2) (opt_z_eqb l1 l2)
     | _ -> false)
  | TComp (c1, s1, b1) ->
    (match t2 with
     | TComp (c2, s2, b2) ->
       (&&) ((&&) (Zarith_shim.z_eqb c1 c2) (eqb s1 s2)) (opt_z_eqb b1 b2)
     | _ -> false)

(** val typ_size : mtyp -> Zarith_shim.z option **)

let rec typ_size = function
| TVoid ->
  Some (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one)))
| TInt (bits, _) -> Some bits
| TFloat bits -> Some bits
| TPtr ->
  Some (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one))))))
| TArr (elem, len) ->
  (match typ_size elem with
   | Some s ->
     (match len with
      | Some n -> Some (Zarith_shim.z_mul s n)
      | None -> None)
   | None -> None)
| TComp (_, _, bits) -> bits

(** val are_typ_compatible : mtyp -> mtyp -> bool **)

let are_typ_compatible t1 t2 =
  (||) (typ_eqb t1 t2)
    (match typ_size t1 with
     | Some a ->
       (match typ_size t2 with
        | Some b -> Zarith_shim.z_eqb a b
        | None -> false)
     | None -> false)

type pstep =
| PIdx of Zarith_shim.z
| PFld of field_id
| PUFld of field_id

type valuation = (field_id * Zarith_shim.z) list

type mem =
| MRaw of bit
| MScalar of mval * mtyp
| MStruct of comp_id * bit * (field_id * mem) list
| MDisj of comp_id * (valuation * mem) list
| MUnion of field_id * bit * mem
| MArray of mtyp * abound * (mem * abound) list * bit

(** val fld_find : field_id -> (field_id * 'a1) list -> 'a1 option **)

let rec fld_find fi = function
| [] -> None
| p :: q ->
  let (k, v) = p in if Zarith_shim.z_eqb k fi then Some v else fld_find fi q

(** val fld_remove :
    field_id -> (field_id * 'a1) list -> (field_id * 'a1) list **)

let fld_remove fi l =
  filter (fun kv -> negb (Zarith_shim.z_eqb (fst kv) fi)) l

(** val fld_add :
    field_id -> 'a1 -> (field_id * 'a1) list -> (field_id * 'a1) list **)

let fld_add fi v l =
  (fi, v) :: (fld_remove fi l)

(** val raw_cases_step : bit -> bit option -> bit option **)

let raw_cases_step r = function
| Some b -> Some (bit_join r b)
| None -> Some r

(** val raw_gen : bool -> mem -> bit **)

let rec raw_gen union_pad = function
| MRaw b -> b
| MScalar (v, _) -> mv_to_bit v
| MStruct (_, pad, flds) ->
  fold_right (fun fm acc -> bit_join acc (raw_gen union_pad (snd fm))) pad
    flds
| MDisj (_, cases) ->
  (match fold_right (fun c acc ->
           raw_cases_step (raw_gen union_pad (snd c)) acc) None cases with
   | Some b -> b
   | None -> BUninit)
| MUnion (_, pad, m') ->
  if union_pad
  then bit_join (raw_gen union_pad m') pad
  else raw_gen union_pad m'
| MArray (_, _, segs, pad) ->
  fold_right (fun s acc -> bit_join acc (raw_gen union_pad (fst s))) pad segs

(** val raw : mem -> bit **)

let raw =
  raw_gen true

(** val of_raw : bit -> mem **)

let of_raw b =
  MRaw b

type aoffset =
| ANoOffset of mtyp
| AIndex of mbound * mbound * mtyp * aoffset
| AField of comp_id * bool * field_id * aoffset

(** val mb_eqb : mbound -> mbound -> bool **)

let mb_eqb a b =
  match a with
  | BConst x ->
    (match b with
     | BConst y -> Zarith_shim.z_eqb x y
     | BVar (_, _) -> false)
  | BVar (x, c) ->
    (match b with
     | BConst _ -> false
     | BVar (y, d) -> (&&) (Zarith_shim.z_eqb x y) (Zarith_shim.z_eqb c d))

(** val ao_eqb : aoffset -> aoffset -> bool **)

let rec ao_eqb a b =
  match a with
  | ANoOffset t1 -> (match b with
                     | ANoOffset t2 -> typ_eqb t1 t2
                     | _ -> false)
  | AIndex (l1, u1, t1, s1) ->
    (match b with
     | AIndex (l2, u2, t2, s2) ->
       (&&) ((&&) ((&&) (mb_eqb l1 l2) (mb_eqb u1 u2)) (typ_eqb t1 t2))
         (ao_eqb s1 s2)
     | _ -> false)
  | AField (c1, b1, f1, s1) ->
    (match b with
     | AField (c2, b2, f2, s2) ->
       (&&)
         ((&&) ((&&) (Zarith_shim.z_eqb c1 c2) (eqb b1 b2))
           (Zarith_shim.z_eqb f1 f2))
         (ao_eqb s1 s2)
     | _ -> false)

(** val ao_append : aoffset -> aoffset -> aoffset **)

let rec ao_append o1 o2 =
  match o1 with
  | ANoOffset _ -> o2
  | AIndex (l, u, t, sub) -> AIndex (l, u, t, (ao_append sub o2))
  | AField (ci, s, fi, sub) -> AField (ci, s, fi, (ao_append sub o2))

(** val mb_add : mbound -> mbound -> mbound option **)

let mb_add a b =
  match a with
  | BConst x ->
    (match b with
     | BConst y -> Some (BConst (Zarith_shim.z_add x y))
     | BVar (v, y) -> Some (BVar (v, (Zarith_shim.z_add x y))))
  | BVar (v, x) ->
    (match b with
     | BConst y -> Some (BVar (v, (Zarith_shim.z_add x y)))
     | BVar (_, _) -> None)

(** val mb_value : oracle -> mbound -> Zarith_shim.z option **)

let mb_value o = function
| BConst c -> Some c
| BVar (x, c) ->
  (match itv_singleton (o x) with
   | Some v -> Some (Zarith_shim.z_add v c)
   | None -> None)

(** val mb_is_zero : oracle -> mbound -> bool **)

let mb_is_zero o b =
  match mb_value o b with
  | Some v -> Zarith_shim.z_eqb v Zarith_shim.z_zero
  | None -> false

(** val mb_same_value : oracle -> mbound -> mbound -> bool **)

let mb_same_value o l u =
  match mb_value o l with
  | Some a ->
    (match mb_value o u with
     | Some b -> Zarith_shim.z_eqb a b
     | None -> false)
  | None -> false

(** val ao_add_index : oracle -> aoffset -> mbound -> aoffset option **)

let rec ao_add_index o base d =
  match base with
  | ANoOffset _ -> if mb_is_zero o d then Some base else None
  | AIndex (l, u, t, sub) ->
    (match sub with
     | ANoOffset _ ->
       (match mb_add l d with
        | Some l' ->
          (match mb_add u d with
           | Some u' -> Some (AIndex (l', u', t, sub))
           | None -> None)
        | None -> None)
     | _ ->
       (match ao_add_index o sub d with
        | Some sub' -> Some (AIndex (l, u, t, sub'))
        | None -> None))
  | AField (ci, s, fi, sub) ->
    (match ao_add_index o sub d with
     | Some sub' -> Some (AField (ci, s, fi, sub'))
     | None -> None)

(** val ao_is_singleton : oracle -> aoffset -> bool **)

let rec ao_is_singleton o = function
| ANoOffset _ -> true
| AIndex (l, u, _, sub) ->
  (&&) ((||) (mb_eqb l u) (mb_same_value o l u)) (ao_is_singleton o sub)
| AField (_, _, _, sub) -> ao_is_singleton o sub

(** val mb_vars : mbound -> var_id list **)

let mb_vars = function
| BConst _ -> []
| BVar (x, _) -> x :: []

(** val ao_references : aoffset -> var_id list **)

let rec ao_references = function
| ANoOffset _ -> []
| AIndex (l, u, _, sub) ->
  app (mb_vars l) (app (mb_vars u) (ao_references sub))
| AField (_, _, _, sub) -> ao_references sub

(** val ao_of_var_address : mtyp -> aoffset **)

let ao_of_var_address x =
  ANoOffset x

type field_info = { fd_id : field_id; fd_typ : mtyp; fd_off : Zarith_shim.z;
                    fd_width : Zarith_shim.z; fd_volatile : bool }

type comp_info = { cmp_id : comp_id; cmp_struct : bool;
                   cmp_fields : field_info list }

type comp_env = comp_info list

(** val comp_find : comp_env -> comp_id -> comp_info option **)

let rec comp_find ce ci =
  match ce with
  | [] -> None
  | c :: q -> if Zarith_shim.z_eqb c.cmp_id ci then Some c else comp_find q ci

(** val field_find : field_info list -> field_id -> field_info option **)

let rec field_find l fi =
  match l with
  | [] -> None
  | fd :: q ->
    if Zarith_shim.z_eqb fd.fd_id fi then Some fd else field_find q fi

(** val comp_fields :
    comp_env -> comp_id -> bool -> field_info list option **)

let comp_fields ce ci is_struct =
  match comp_find ce ci with
  | Some c -> if eqb c.cmp_struct is_struct then Some c.cmp_fields else None
  | None -> None

(** val comp_field :
    comp_env -> comp_id -> bool -> field_id -> field_info option **)

let comp_field ce ci is_struct fi =
  match comp_fields ce ci is_struct with
  | Some fl -> field_find fl fi
  | None -> None

(** val path_bit_offset :
    comp_env -> mtyp -> pstep list -> Zarith_shim.z option **)

let rec path_bit_offset ce t = function
| [] -> Some Zarith_shim.z_zero
| p0 :: q ->
  (match p0 with
   | PIdx i ->
     (match t with
      | TArr (elem, _) ->
        (match typ_size elem with
         | Some s ->
           (match path_bit_offset ce elem q with
            | Some o -> Some (Zarith_shim.z_add (Zarith_shim.z_mul i s) o)
            | None -> None)
         | None -> None)
      | _ -> None)
   | PFld fi ->
     (match t with
      | TComp (ci, _, _) ->
        (match comp_field ce ci true fi with
         | Some fd ->
           (match path_bit_offset ce fd.fd_typ q with
            | Some o -> Some (Zarith_shim.z_add fd.fd_off o)
            | None -> None)
         | None -> None)
      | _ -> None)
   | PUFld fi ->
     (match t with
      | TComp (ci, _, _) ->
        (match comp_field ce ci false fi with
         | Some fd ->
           (match path_bit_offset ce fd.fd_typ q with
            | Some o -> Some (Zarith_shim.z_add fd.fd_off o)
            | None -> None)
         | None -> None)
      | _ -> None))

type rsplit = { rs_qlo : Zarith_shim.z; rs_qhi : Zarith_shim.z;
                rs_lo : Zarith_shim.z; rs_hi : Zarith_shim.z;
                rs_rem : Zarith_shim.z; rs_mod : Zarith_shim.z }

(** val rng_split :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> rsplit **)

let rng_split s lo hi r m =
  let g = Zarith_shim.z_gcd m s in
  let r' = Zarith_shim.z_fmod r g in
  let qlo = Zarith_shim.z_fdiv lo s in
  let qhi = Zarith_shim.z_fdiv hi s in
  if Zarith_shim.z_eqb qlo qhi
  then { rs_qlo = qlo; rs_qhi = qhi; rs_lo = (Zarith_shim.z_fmod lo s);
         rs_hi = (Zarith_shim.z_fmod hi s); rs_rem = r'; rs_mod = g }
  else { rs_qlo = qlo; rs_qhi = qhi; rs_lo = r'; rs_hi =
         (Zarith_shim.z_add (Zarith_shim.z_sub s g) r'); rs_rem = r'; rs_mod =
         g }

(** val array_index_valid :
    Zarith_shim.z option -> Zarith_shim.z -> Zarith_shim.z -> bool **)

let array_index_valid len qlo qhi =
  match len with
  | Some n ->
    (&&)
      ((&&) (Zarith_shim.z_ltb Zarith_shim.z_zero n)
        (Zarith_shim.z_leb Zarith_shim.z_zero qlo))
      (Zarith_shim.z_leb qhi (Zarith_shim.z_sub n Zarith_shim.z_one))
  | None -> false

(** val field_matches :
    Zarith_shim.z -> Zarith_shim.z -> field_info -> bool **)

let field_matches lo hi fd =
  if Zarith_shim.z_eqb fd.fd_width Zarith_shim.z_zero
  then (&&) (Zarith_shim.z_eqb lo fd.fd_off) (Zarith_shim.z_eqb hi fd.fd_off)
  else (&&) (Zarith_shim.z_leb fd.fd_off lo)
         (Zarith_shim.z_leb hi
           (Zarith_shim.z_sub (Zarith_shim.z_add fd.fd_off fd.fd_width)
             Zarith_shim.z_one))

(** val field_search :
    Zarith_shim.z -> Zarith_shim.z -> field_info list -> field_info option **)

let rec field_search lo hi = function
| [] -> None
| fd :: q -> if field_matches lo hi fd then Some fd else field_search lo hi q

(** val ao_of_rng :
    int -> comp_env -> mtyp -> mtyp -> Zarith_shim.z -> Zarith_shim.z ->
    Zarith_shim.z -> Zarith_shim.z -> aoffset option **)

let rec ao_of_rng fuel ce base_typ typ lo hi r m =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> None)
    (fun fuel' ->
    if (&&)
         ((&&) (Zarith_shim.z_eqb lo Zarith_shim.z_zero)
           (Zarith_shim.z_eqb hi Zarith_shim.z_zero))
         (typ_eqb base_typ typ)
    then Some (ANoOffset typ)
    else (match base_typ with
          | TArr (elem, len) ->
            (match typ_size elem with
             | Some s ->
               if Zarith_shim.z_eqb s Zarith_shim.z_zero
               then if (&&) (Zarith_shim.z_eqb lo Zarith_shim.z_zero)
                         (Zarith_shim.z_eqb hi Zarith_shim.z_zero)
                    then (match len with
                          | Some n ->
                            if Zarith_shim.z_ltb Zarith_shim.z_zero n
                            then (match ao_of_rng fuel' ce elem typ lo hi r m with
                                  | Some sub ->
                                    Some (AIndex ((BConst Zarith_shim.z_zero),
                                      (BConst
                                      (Zarith_shim.z_sub n Zarith_shim.z_one)),
                                      elem, sub))
                                  | None -> None)
                            else None
                          | None -> None)
                    else None
               else if Zarith_shim.z_ltb Zarith_shim.z_zero s
                    then if array_index_valid len
                              (rng_split s lo hi r m).rs_qlo
                              (rng_split s lo hi r m).rs_qhi
                         then (match ao_of_rng fuel' ce elem typ
                                       (rng_split s lo hi r m).rs_lo
                                       (rng_split s lo hi r m).rs_hi
                                       (rng_split s lo hi r m).rs_rem
                                       (rng_split s lo hi r m).rs_mod with
                               | Some sub ->
                                 Some (AIndex ((BConst
                                   (rng_split s lo hi r m).rs_qlo), (BConst
                                   (rng_split s lo hi r m).rs_qhi), elem,
                                   sub))
                               | None -> None)
                         else None
                    else None
             | None -> None)
          | TComp (ci, is_struct, _) ->
            if is_struct
            then (match comp_fields ce ci true with
                  | Some fl ->
                    (match field_search lo hi fl with
                     | Some fd0 ->
                       if fd0.fd_volatile
                       then None
                       else (match field_find fl fd0.fd_id with
                             | Some fd ->
                               if fd.fd_volatile
                               then None
                               else (match ao_of_rng fuel' ce fd.fd_typ typ
                                             (Zarith_shim.z_sub lo fd.fd_off)
                                             (Zarith_shim.z_sub hi fd.fd_off)
                                             (Zarith_shim.z_fmod
                                               (Zarith_shim.z_sub r fd.fd_off)
                                               m)
                                             m with
                                     | Some sub ->
                                       Some (AField (ci, true, fd0.fd_id,
                                         sub))
                                     | None -> None)
                             | None -> None)
                     | None -> None)
                  | None -> None)
            else None
          | _ -> None))
    fuel

(** val typ_depth : mtyp -> int **)

let rec typ_depth = function
| TArr (elem, _) -> Stdlib.succ (typ_depth elem)
| _ -> Stdlib.succ 0

(** val fields_depth : field_info list -> int **)

let fields_depth l =
  fold_right (fun fd acc -> Nat.max (typ_depth fd.fd_typ) acc) 0 l

(** val ce_fuel : comp_env -> int **)

let ce_fuel ce =
  fold_right (fun c acc -> Stdlib.succ ((+) (fields_depth c.cmp_fields) acc))
    0 ce

(** val ao_of_ival_fuel : comp_env -> mtyp -> int **)

let ao_of_ival_fuel ce base_typ =
  Stdlib.succ ((+) (typ_depth base_typ) (ce_fuel ce))

(** val ao_of_ival : comp_env -> mtyp -> mtyp -> itv -> aoffset option **)

let ao_of_ival ce base_typ typ iv =
  match iv.min with
  | Some lo ->
    (match iv.max0 with
     | Some hi ->
       if Zarith_shim.z_ltb Zarith_shim.z_zero iv.modu
       then ao_of_rng (ao_of_ival_fuel ce base_typ) ce base_typ typ lo hi
              iv.rem iv.modu
       else None
     | None -> None)
  | None -> None

type bcmp =
| CEqual
| CLower
| CGreater
| CLowerOrEqual
| CGreaterOrEqual
| CUncomparable

(** val cmp_int : Zarith_shim.z -> Zarith_shim.z -> bcmp **)

let cmp_int i1 i2 =
  if Zarith_shim.z_eqb i1 i2
  then CEqual
  else if Zarith_shim.z_ltb i1 i2 then CLower else CGreater

(** val opt_add :
    Zarith_shim.z option -> Zarith_shim.z -> Zarith_shim.z option **)

let opt_add o c =
  match o with
  | Some a -> Some (Zarith_shim.z_add a c)
  | None -> None

(** val b_lo : oracle -> mbound -> Zarith_shim.z option **)

let b_lo o = function
| BConst c -> Some c
| BVar (x, c) -> opt_add (o x).min c

(** val b_hi : oracle -> mbound -> Zarith_shim.z option **)

let b_hi o = function
| BConst c -> Some c
| BVar (x, c) -> opt_add (o x).max0 c

(** val opt_sub :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option **)

let opt_sub o1 o2 =
  match o1 with
  | Some a ->
    (match o2 with
     | Some b -> Some (Zarith_shim.z_sub a b)
     | None -> None)
  | None -> None

(** val cmp_sign_lo : Zarith_shim.z -> bcmp **)

let cmp_sign_lo mn =
  if Zarith_shim.z_leb Zarith_shim.z_zero mn
  then if Zarith_shim.z_ltb Zarith_shim.z_zero mn
       then CGreater
       else CGreaterOrEqual
  else CUncomparable

(** val cmp_sign_hi : Zarith_shim.z -> bcmp **)

let cmp_sign_hi mx =
  if Zarith_shim.z_leb mx Zarith_shim.z_zero
  then if Zarith_shim.z_ltb mx Zarith_shim.z_zero
       then CLower
       else CLowerOrEqual
  else CUncomparable

(** val cmp_itv :
    Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option ->
    Zarith_shim.z option -> bcmp **)

let cmp_itv lo1 hi1 lo2 hi2 =
  match opt_sub lo1 hi2 with
  | Some mn ->
    (match opt_sub hi1 lo2 with
     | Some mx ->
       if (&&) (Zarith_shim.z_eqb mn Zarith_shim.z_zero)
            (Zarith_shim.z_eqb mx Zarith_shim.z_zero)
       then CEqual
       else if Zarith_shim.z_leb Zarith_shim.z_zero mn
            then cmp_sign_lo mn
            else cmp_sign_hi mx
     | None -> cmp_sign_lo mn)
  | None ->
    (match opt_sub hi1 lo2 with
     | Some mx -> cmp_sign_hi mx
     | None -> CUncomparable)

(** val b_cmp : oracle -> mbound -> mbound -> bcmp **)

let b_cmp o b1 b2 =
  match b1 with
  | BConst i1 ->
    (match b2 with
     | BConst i2 -> cmp_int i1 i2
     | BVar (_, _) -> cmp_itv (b_lo o b1) (b_hi o b1) (b_lo o b2) (b_hi o b2))
  | BVar (x1, i1) ->
    (match b2 with
     | BConst _ -> cmp_itv (b_lo o b1) (b_hi o b1) (b_lo o b2) (b_hi o b2)
     | BVar (x2, i2) ->
       if Zarith_shim.z_eqb x1 x2
       then cmp_int i1 i2
       else cmp_itv (b_lo o b1) (b_hi o b1) (b_lo o b2) (b_hi o b2))

(** val b_lt : oracle -> mbound -> mbound -> bool **)

let b_lt o b1 b2 =
  match b_cmp o b1 b2 with
  | CLower -> true
  | _ -> false

(** val b_le : oracle -> mbound -> mbound -> bool **)

let b_le o b1 b2 =
  match b_cmp o b1 b2 with
  | CEqual -> true
  | CLower -> true
  | CLowerOrEqual -> true
  | _ -> false

(** val b_gt : oracle -> mbound -> mbound -> bool **)

let b_gt o b1 b2 =
  match b_cmp o b1 b2 with
  | CGreater -> true
  | _ -> false

(** val b_ge : oracle -> mbound -> mbound -> bool **)

let b_ge o b1 b2 =
  match b_cmp o b1 b2 with
  | CEqual -> true
  | CGreater -> true
  | CGreaterOrEqual -> true
  | _ -> false

(** val b_eq : oracle -> mbound -> mbound -> bool **)

let b_eq o b1 b2 =
  match b_cmp o b1 b2 with
  | CEqual -> true
  | _ -> false

(** val o_top : oracle **)

let o_top _ =
  top

(** val mb_succ : mbound -> mbound **)

let mb_succ = function
| BConst i -> BConst (Zarith_shim.z_add i Zarith_shim.z_one)
| BVar (x, i) -> BVar (x, (Zarith_shim.z_add i Zarith_shim.z_one))

(** val mb_pred : mbound -> mbound **)

let mb_pred = function
| BConst i -> BConst (Zarith_shim.z_sub i Zarith_shim.z_one)
| BVar (x, i) -> BVar (x, (Zarith_shim.z_sub i Zarith_shim.z_one))

(** val b_to_integer : oracle -> mbound -> Zarith_shim.z option **)

let b_to_integer o = function
| BConst c -> Some c
| BVar (x, c) -> opt_add (itv_singleton (o x)) c

(** val b_lower_bound : bioracle -> mbound -> mbound -> mbound option **)

let b_lower_bound bo b1 b2 =
  if b_eq o_top b1 b2
  then Some b1
  else (match b_lo (bo SLeft) b1 with
        | Some i1 ->
          (match b_lo (bo SRight) b2 with
           | Some i2 -> Some (BConst (Zarith_shim.z_min i1 i2))
           | None -> None)
        | None -> None)

(** val b_upper_bound : bioracle -> mbound -> mbound -> mbound option **)

let b_upper_bound bo b1 b2 =
  if b_eq o_top b1 b2
  then Some b1
  else (match b_hi (bo SLeft) b1 with
        | Some i1 ->
          (match b_hi (bo SRight) b2 with
           | Some i2 -> Some (BConst (Zarith_shim.z_max i1 i2))
           | None -> None)
        | None -> None)

(** val b_equivalent_bounds : oracle -> mbound -> mbound list **)

let b_equivalent_bounds o b = match b with
| BConst _ -> b :: []
| BVar (_, _) ->
  b :: (match b_to_integer o b with
        | Some i -> (BConst i) :: []
        | None -> [])

(** val mb_incr :
    var_id -> Zarith_shim.z option -> mbound -> mbound option **)

let mb_incr x i b = match b with
| BConst _ -> Some b
| BVar (y, j) ->
  if Zarith_shim.z_eqb y x
  then (match i with
        | Some d -> Some (BVar (y, (Zarith_shim.z_sub j d)))
        | None -> None)
  else Some b

(** val mb_incr_or_const :
    oracle -> var_id -> Zarith_shim.z option -> mbound -> mbound option **)

let mb_incr_or_const o x i b =
  match mb_incr x i b with
  | Some v -> Some v
  | None ->
    (match b_to_integer o b with
     | Some c -> Some (BConst c)
     | None -> None)

(** val ab_birth : mbound -> abound **)

let ab_birth b =
  (b, Zarith_shim.z_zero)

(** val ab_everlasting : mbound -> abound **)

let ab_everlasting b =
  (b, (Zarith_shim.z_opp Zarith_shim.z_one))

(** val ab_is_everlasting : abound -> bool **)

let ab_is_everlasting b =
  Zarith_shim.z_ltb (snd b) Zarith_shim.z_zero

(** val ab_aging : abound -> abound **)

let ab_aging b =
  ((fst b),
    (if Zarith_shim.z_leb Zarith_shim.z_zero (snd b)
     then Zarith_shim.z_add (snd b) Zarith_shim.z_one
     else snd b))

(** val ab_age : abound -> Zarith_shim.z **)

let ab_age =
  snd

(** val ab_unify_age : abound -> abound -> abound **)

let ab_unify_age other b =
  ((fst b), (Zarith_shim.z_min (snd other) (snd b)))

(** val ab_lower_bound : bioracle -> abound -> abound -> abound option **)

let ab_lower_bound bo b1 b2 =
  match b_lower_bound bo (fst b1) (fst b2) with
  | Some b -> Some (b, (Zarith_shim.z_min (snd b1) (snd b2)))
  | None -> None

(** val ab_upper_bound : bioracle -> abound -> abound -> abound option **)

let ab_upper_bound bo b1 b2 =
  match b_upper_bound bo (fst b1) (fst b2) with
  | Some b -> Some (b, (Zarith_shim.z_min (snd b1) (snd b2)))
  | None -> None

(** val ab_incr_or_const :
    oracle -> var_id -> Zarith_shim.z option -> abound -> abound option **)

let ab_incr_or_const o x i b =
  match mb_incr_or_const o x i (fst b) with
  | Some b' -> Some (b', (snd b))
  | None -> None

type 'm sgm = { sg_start : abound; sg_segs : ('m * abound) list; sg_pad : bit }

type 'a tb =
| TBTop
| TBBot
| TBVal of 'a

(** val ocons : 'a1 option -> 'a1 list -> 'a1 list **)

let ocons x l =
  match x with
  | Some a -> a :: l
  | None -> l

(** val seg_single : bit -> mbound -> mbound -> 'a1 -> 'a1 sgm **)

let seg_single pad l u v =
  { sg_start = (ab_birth l); sg_segs = ((v, (ab_birth u)) :: []); sg_pad =
    pad }

(** val seg_raw : ('a1 -> bit) -> 'a1 sgm -> bit **)

let seg_raw rw s =
  fold_right (fun x acc -> bit_join acc (rw (fst x))) s.sg_pad s.sg_segs

(** val seg_map : ('a1 -> 'a2) -> 'a1 sgm -> 'a2 sgm **)

let seg_map h s =
  { sg_start = s.sg_start; sg_segs =
    (map (fun x -> ((h (fst x)), (snd x))) s.sg_segs); sg_pad = s.sg_pad }

(** val segs_included :
    ('a1 -> 'a1 -> bool) -> ('a1 * abound) list -> ('a1 * abound) list -> bool **)

let rec segs_included inc s1 s2 =
  match s1 with
  | [] -> (match s2 with
           | [] -> true
           | _ :: _ -> false)
  | x1 :: q1 ->
    (match s2 with
     | [] -> false
     | x2 :: q2 ->
       (&&)
         ((&&) (inc (fst x1) (fst x2))
           (b_eq o_top (fst (snd x1)) (fst (snd x2))))
         (segs_included inc q1 q2))

(** val seg_is_included :
    ('a1 -> 'a1 -> bool) -> 'a1 sgm -> 'a1 sgm -> bool **)

let seg_is_included inc s1 s2 =
  (&&)
    ((&&) (b_eq o_top (fst s1.sg_start) (fst s2.sg_start))
      (bit_is_included s1.sg_pad s2.sg_pad))
    (segs_included inc s1.sg_segs s2.sg_segs)

(** val opt_red : ('a1 -> 'a1 -> 'a1) -> 'a1 option -> 'a1 -> 'a1 option **)

let opt_red red acc x =
  match acc with
  | Some a -> Some (red a x)
  | None -> Some x

(** val seg_read_segs :
    oracle -> ('a1 -> 'a2) -> ('a2 -> 'a2 -> 'a2) -> mbound -> mbound ->
    mbound -> 'a2 option -> ('a1 * abound) list -> mbound * 'a2 option **)

let rec seg_read_segs o mp red lindex uindex l acc = function
| [] -> (l, acc)
| x :: t ->
  seg_read_segs o mp red lindex uindex (fst (snd x))
    (if (||) (b_gt o l uindex) (b_le o (fst (snd x)) lindex)
     then acc
     else opt_red red acc (mp (fst x)))
    t

(** val seg_read :
    oracle -> (bit -> 'a1) -> ('a1 -> 'a2) -> ('a2 -> 'a2 -> 'a2) -> 'a1 sgm
    -> mbound -> mbound -> 'a2 option **)

let seg_read o ofr mp red s lindex uindex =
  let acc0 =
    if b_le o (fst s.sg_start) lindex then None else Some (mp (ofr s.sg_pad))
  in
  let r = seg_read_segs o mp red lindex uindex (fst s.sg_start) acc0 s.sg_segs
  in
  if b_gt o (fst r) uindex
  then snd r
  else opt_red red (snd r) (mp (ofr s.sg_pad))

(** val seg_read_any :
    (bit -> 'a1) -> ('a1 -> 'a2) -> ('a2 -> 'a2 -> 'a2) -> 'a1 sgm -> 'a2 **)

let seg_read_any ofr mp red s =
  fold_left (fun acc x -> red acc (mp (fst x))) s.sg_segs (mp (ofr s.sg_pad))

(** val absorb_age : oracle -> abound -> ('a1 * abound) list -> abound **)

let rec absorb_age o u = function
| [] -> u
| x :: t' ->
  if b_eq o (fst u) (fst (snd x))
  then absorb_age o (ab_unify_age (snd x) u) t'
  else u

(** val res_aux :
    oracle -> abound -> ('a1 * abound) list -> ('a1 * abound) list **)

let rec res_aux o l = function
| [] -> []
| x :: t ->
  if b_eq o (fst l) (fst (snd x))
  then res_aux o l t
  else ((fst x), (absorb_age o (snd x) t)) :: (res_aux o (snd x) t)

(** val seg_remove_empty : oracle -> 'a1 sgm -> 'a1 sgm **)

let seg_remove_empty o s =
  { sg_start = s.sg_start; sg_segs = (res_aux o s.sg_start s.sg_segs);
    sg_pad = s.sg_pad }

(** val smash2 :
    oracle -> ('a1 -> 'a1 -> 'a1) -> abound -> ('a1 * abound) ->
    ('a1 * abound) -> ('a1 * abound) option **)

let smash2 o sm l s1 s2 =
  if b_ge o (fst l) (fst (snd s1))
  then if b_ge o (fst (snd s1)) (fst (snd s2)) then None else Some s2
  else if b_ge o (fst (snd s1)) (fst (snd s2))
       then Some ((fst s1), (snd s2))
       else Some ((sm (fst s1) (fst s2)), (snd s2))

(** val smash_head :
    oracle -> ('a1 -> 'a1 -> 'a1) -> abound -> ('a1 * abound) list ->
    ('a1 * abound) list option **)

let smash_head o sm l = function
| [] -> None
| s1 :: l0 ->
  (match l0 with
   | [] -> None
   | s2 :: tail -> Some (ocons (smash2 o sm l s1 s2) tail))

(** val smash_all_aux :
    oracle -> ('a1 -> 'a1 -> 'a1) -> abound -> ('a1 * abound) option ->
    ('a1 * abound) list -> 'a1 option * abound **)

let rec smash_all_aux o sm l cur = function
| [] ->
  (match cur with
   | Some c -> ((Some (fst c)), (snd c))
   | None -> (None, l))
| s :: q ->
  (match cur with
   | Some c -> smash_all_aux o sm l (smash2 o sm l c s) q
   | None -> smash_all_aux o sm l (Some s) q)

(** val smash_all :
    oracle -> ('a1 -> 'a1 -> 'a1) -> abound -> ('a1 * abound) list -> 'a1
    option * abound **)

let smash_all o sm l segs =
  smash_all_aux o sm l None segs

(** val bjoin :
    ('a1 -> 'a1 -> 'a1) -> 'a1 option -> 'a1 option -> 'a1 option **)

let bjoin f a b =
  match a with
  | Some x -> (match b with
               | Some y -> Some (f x y)
               | None -> Some x)
  | None -> b

(** val find_emerge :
    oracle -> oracle -> abound -> abound -> abound option **)

let find_emerge o_self o_other l u =
  match find (fun b -> b_eq o_other (fst l) b)
          (b_equivalent_bounds o_self (fst u)) with
  | Some b -> Some (b, (snd u))
  | None -> None

(** val emerge_one :
    oracle -> oracle -> abound -> ('a1 * abound) list ->
    (('a1 * abound) * ('a1 * abound) list) option **)

let emerge_one o_self o_other l = function
| [] -> None
| x :: t ->
  (match find_emerge o_self o_other l (snd x) with
   | Some u -> Some (((fst x), u), t)
   | None -> None)

type 'm emerge =
| ELeft of 'm * abound * ('m * abound) list
| ERight of 'm * abound * ('m * abound) list
| ENone

(** val emerging :
    bioracle -> abound -> ('a1 * abound) list -> ('a1 * abound) list -> 'a1
    emerge **)

let emerging bo l s1 s2 =
  match emerge_one (bo SLeft) (bo SRight) l s1 with
  | Some x ->
    (match emerge_one (bo SRight) (bo SLeft) l s2 with
     | Some _ -> ENone
     | None -> ELeft ((fst (fst x)), (snd (fst x)), (snd x)))
  | None ->
    (match emerge_one (bo SRight) (bo SLeft) l s2 with
     | Some y -> ERight ((fst (fst y)), (snd (fst y)), (snd y))
     | None -> ENone)

type uchoice =
| UUse1
| UUse2
| UMergeR
| UMergeL
| UMergeLR

(** val unify_choice : bcmp -> bcmp -> bool -> bool -> uchoice **)

let unify_choice cl cr ev1 ev2 =
  match cr with
  | CEqual -> UUse1
  | _ ->
    (match cl with
     | CEqual -> UUse2
     | _ ->
       if (&&) ev1 (negb ev2)
       then UMergeR
       else if (&&) ev2 (negb ev1)
            then UMergeL
            else (match cl with
                  | CEqual -> UMergeLR
                  | CGreater ->
                    (match cr with
                     | CEqual -> UMergeLR
                     | CLower -> UMergeLR
                     | CLowerOrEqual -> UMergeLR
                     | _ -> UMergeR)
                  | CGreaterOrEqual ->
                    (match cr with
                     | CEqual -> UMergeLR
                     | CLower -> UMergeLR
                     | CLowerOrEqual -> UMergeLR
                     | _ -> UMergeR)
                  | _ ->
                    (match cr with
                     | CLower -> UMergeL
                     | CLowerOrEqual -> UMergeL
                     | _ -> UMergeLR)))

(** val uend_w :
    oracle -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> bit -> abound -> ('a1
    option * abound) -> 'a1 option **)

let uend_w o sm ofr p u r =
  if b_eq o (fst u) (fst (snd r))
  then fst r
  else bjoin sm (Some (ofr p)) (fst r)

(** val unify_end :
    bioracle -> (side -> 'a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> ('a1 -> 'a1 ->
    'a1) -> bit -> bit -> abound -> ('a1 * abound) list -> ('a1 * abound) list
    -> ('a1 * abound) list -> ('a1 * abound) list option **)

let unify_end bo sm ofr f p1 p2 l s1 s2 acc =
  let r1 = smash_all (bo SLeft) (sm SLeft) l s1 in
  let r2 = smash_all (bo SRight) (sm SRight) l s2 in
  (match ab_upper_bound bo (snd r1) (snd r2) with
   | Some u ->
     Some
       (ocons
         (option_map (fun w -> (w, u))
           (bjoin f (uend_w (bo SLeft) (sm SLeft) ofr p1 u r1)
             (uend_w (bo SRight) (sm SRight) ofr p2 u r2)))
         acc)
   | None -> None)

(** val unify_aux :
    int -> bioracle -> (side -> 'a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> ('a1 ->
    'a1 -> 'a1) -> bit -> bit -> abound -> ('a1 * abound) list ->
    ('a1 * abound) list -> ('a1 * abound) list -> ('a1 * abound) list option **)

let rec unify_aux fuel bo sm ofr f p1 p2 l s1 s2 acc =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> None)
    (fun n ->
    match emerging bo l s1 s2 with
    | ELeft (v, u, t) ->
      if b_eq (bo SLeft) (fst l) (fst u)
      then unify_aux n bo sm ofr f p1 p2 l t s2 acc
      else unify_aux n bo sm ofr f p1 p2 u t s2 ((v, u) :: acc)
    | ERight (v, u, t) ->
      if b_eq (bo SRight) (fst l) (fst u)
      then unify_aux n bo sm ofr f p1 p2 l s1 t acc
      else unify_aux n bo sm ofr f p1 p2 u s1 t ((v, u) :: acc)
    | ENone ->
      (match s1 with
       | [] ->
         (match s2 with
          | [] -> Some acc
          | _ :: _ -> unify_end bo sm ofr f p1 p2 l s1 s2 acc)
       | x1 :: t1 ->
         (match s2 with
          | [] -> unify_end bo sm ofr f p1 p2 l s1 s2 acc
          | x2 :: t2 ->
            (match unify_choice
                     (b_cmp (bo SLeft) (fst (snd x1)) (fst (snd x2)))
                     (b_cmp (bo SRight) (fst (snd x1)) (fst (snd x2)))
                     (ab_is_everlasting (snd x1)) (ab_is_everlasting (snd x2)) with
             | UUse1 ->
               unify_aux n bo sm ofr f p1 p2 (snd x1) t1 t2
                 (((f (fst x1) (fst x2)), (snd x1)) :: acc)
             | UUse2 ->
               unify_aux n bo sm ofr f p1 p2 (snd x2) t1 t2
                 (((f (fst x1) (fst x2)), (snd x2)) :: acc)
             | UMergeR ->
               (match smash_head (bo SRight) (sm SRight) l s2 with
                | Some s2' -> unify_aux n bo sm ofr f p1 p2 l s1 s2' acc
                | None -> unify_end bo sm ofr f p1 p2 l s1 s2 acc)
             | UMergeL ->
               (match smash_head (bo SLeft) (sm SLeft) l s1 with
                | Some s1' -> unify_aux n bo sm ofr f p1 p2 l s1' s2 acc
                | None -> unify_end bo sm ofr f p1 p2 l s1 s2 acc)
             | UMergeLR ->
               (match smash_head (bo SLeft) (sm SLeft) l s1 with
                | Some s1' ->
                  (match smash_head (bo SRight) (sm SRight) l s2 with
                   | Some s2' -> unify_aux n bo sm ofr f p1 p2 l s1' s2' acc
                   | None -> unify_end bo sm ofr f p1 p2 l s1 s2 acc)
                | None -> unify_end bo sm ofr f p1 p2 l s1 s2 acc)))))
    fuel

(** val seg_unify :
    bioracle -> (side -> 'a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> ('a1 -> 'a1 ->
    'a1) -> 'a1 sgm -> 'a1 sgm -> 'a1 sgm option **)

let seg_unify bo sm ofr f m1 m2 =
  let n1 = seg_remove_empty (bo SLeft) m1 in
  let n2 = seg_remove_empty (bo SRight) m2 in
  (match ab_lower_bound bo n1.sg_start n2.sg_start with
   | Some start ->
     let s1 =
       if b_eq (bo SLeft) (fst start) (fst n1.sg_start)
       then n1.sg_segs
       else ((ofr n1.sg_pad), n1.sg_start) :: n1.sg_segs
     in
     let s2 =
       if b_eq (bo SRight) (fst start) (fst n2.sg_start)
       then n2.sg_segs
       else ((ofr n2.sg_pad), n2.sg_start) :: n2.sg_segs
     in
     (match unify_aux (Stdlib.succ ((+) (length s1) (length s2))) bo sm ofr f
              n1.sg_pad n2.sg_pad start s1 s2 [] with
      | Some racc ->
        Some { sg_start = start; sg_segs = (rev racc); sg_pad =
          (bit_join n1.sg_pad n2.sg_pad) }
      | None -> None)
   | None -> None)

(** val upd_end :
    oracle -> ('a1 -> 'a1 option) -> bool -> abound -> abound -> abound -> 'a1
    -> abound -> ('a1 * abound) list -> (abound * ('a1 * abound) list) tb **)

let upd_end o f same lindex uindex l v u tail =
  match f v with
  | Some nv ->
    TBVal ((if b_ge o (fst l) (fst lindex) then lindex else l),
      (app (if b_ge o (fst l) (fst lindex) then [] else (v, lindex) :: [])
        (app (if same then [] else (nv, uindex) :: [])
          (app (if b_ge o (fst uindex) (fst u) then [] else (v, u) :: [])
            tail))))
  | None -> TBBot

(** val upd_over :
    oracle -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> ('a1 -> 'a1 option) ->
    bool -> bit -> abound -> abound -> abound -> 'a1 -> abound ->
    ('a1 * abound) list -> (abound * ('a1 * abound) list) tb **)

let rec upd_over o sm ofr f same pad lindex uindex l v u s =
  if b_le o (fst uindex) (fst u)
  then upd_end o f same lindex uindex l v u s
  else (match s with
        | [] ->
          (match ab_upper_bound (fun _ -> o) u uindex with
           | Some u' ->
             upd_end o f same lindex uindex l (sm v (ofr pad)) u' []
           | None -> TBTop)
        | x :: t ->
          upd_over o sm ofr f same pad lindex uindex l (sm v (fst x)) 
            (snd x) t)

(** val upd_below :
    oracle -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> ('a1 -> 'a1 option) ->
    bool -> bit -> abound -> abound -> abound -> ('a1 * abound) list ->
    (abound * ('a1 * abound) list) tb **)

let rec upd_below o sm ofr f same pad lindex uindex l = function
| [] -> upd_end o f same lindex uindex l (ofr pad) uindex []
| x :: t' ->
  if b_ge o (fst lindex) (fst (snd x))
  then (match upd_below o sm ofr f same pad lindex uindex (snd x) t' with
        | TBVal p -> TBVal (l, (((fst x), (fst p)) :: (snd p)))
        | x0 -> x0)
  else upd_over o sm ofr f same pad lindex uindex l (fst x) (snd x) t'

(** val seg_update_core :
    oracle -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> ('a1 -> 'a1 option) ->
    bool -> abound -> abound -> 'a1 sgm -> 'a1 sgm tb **)

let seg_update_core o sm ofr f same lindex uindex m =
  match if b_ge o (fst lindex) (fst m.sg_start)
        then upd_below o sm ofr f same m.sg_pad lindex uindex m.sg_start
               m.sg_segs
        else (match ab_lower_bound (fun _ -> o) lindex m.sg_start with
              | Some l' ->
                upd_over o sm ofr f same m.sg_pad lindex uindex l'
                  (ofr m.sg_pad) m.sg_start m.sg_segs
              | None -> TBTop) with
  | TBTop -> TBTop
  | TBBot -> TBBot
  | TBVal p ->
    TBVal { sg_start = (fst p); sg_segs = (snd p); sg_pad = m.sg_pad }

(** val segs_aging : ('a1 * abound) list -> ('a1 * abound) list **)

let rec segs_aging = function
| [] -> []
| x :: t ->
  (match t with
   | [] -> x :: []
   | _ :: _ -> ((fst x), (ab_aging (snd x))) :: (segs_aging t))

(** val seg_aging : 'a1 sgm -> 'a1 sgm **)

let seg_aging m =
  { sg_start = m.sg_start; sg_segs = (segs_aging m.sg_segs); sg_pad =
    m.sg_pad }

(** val seg_age_aux :
    Zarith_shim.z -> ('a1 * abound) list -> Zarith_shim.z option **)

let rec seg_age_aux acc = function
| [] -> None
| x :: t' ->
  (match t' with
   | [] -> Some acc
   | _ :: _ -> seg_age_aux (Zarith_shim.z_max acc (ab_age (snd x))) t')

(** val seg_age : ('a1 * abound) list -> Zarith_shim.z option **)

let seg_age = function
| [] -> None
| x :: t -> seg_age_aux (ab_age (snd x)) t

(** val rem_eld :
    int -> oracle -> ('a1 -> 'a1 -> 'a1) -> Zarith_shim.z -> abound ->
    ('a1 * abound) list -> ('a1 * abound) list **)

let rec rem_eld n o sm limit l segs =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> segs)
    (fun n' ->
    match segs with
    | [] -> segs
    | x :: t ->
      (match t with
       | [] -> segs
       | _ :: _ ->
         if Zarith_shim.z_leb limit (ab_age (snd x))
         then (match smash_head o sm l segs with
               | Some s' -> rem_eld n' o sm limit l s'
               | None -> segs)
         else x :: (rem_eld n' o sm limit (snd x) t)))
    n

(** val limit_aux :
    int -> oracle -> ('a1 -> 'a1 -> 'a1) -> int -> abound -> ('a1 * abound)
    list -> ('a1 * abound) list **)

let rec limit_aux n o sm limit start segs =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> segs)
    (fun n' ->
    if Nat.leb (length segs) limit
    then segs
    else (match seg_age segs with
          | Some oldest ->
            if Zarith_shim.z_ltb Zarith_shim.z_zero oldest
            then limit_aux n' o sm limit start
                   (rem_eld (length segs) o sm oldest start segs)
            else segs
          | None -> segs))
    n

(** val seg_limit_size :
    oracle -> ('a1 -> 'a1 -> 'a1) -> int -> 'a1 sgm -> 'a1 sgm **)

let seg_limit_size o sm limit m =
  { sg_start = m.sg_start; sg_segs =
    (limit_aux (length m.sg_segs) o sm (Nat.max (Stdlib.succ 0) limit)
      m.sg_start m.sg_segs);
    sg_pad = m.sg_pad }

(** val seg_update :
    oracle -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> int -> ('a1 -> 'a1
    option) -> bool -> 'a1 sgm -> mbound -> mbound -> 'a1 sgm tb **)

let seg_update o sm ofr limit f same m lidx uidx =
  match seg_update_core o sm ofr f same
          (if same then ab_everlasting lidx else ab_birth lidx)
          (if same then ab_everlasting uidx else ab_birth uidx)
          (if same then m else seg_remove_empty o m) with
  | TBVal r -> TBVal (seg_limit_size o sm limit (seg_aging r))
  | x -> x

(** val seg_add_bounds :
    oracle -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> int -> mbound list -> 'a1
    sgm -> 'a1 sgm **)

let seg_add_bounds o sm ofr limit bounds m =
  fold_left (fun acc b ->
    match seg_update o sm ofr limit (fun x -> Some x) true acc b b with
    | TBVal m' -> m'
    | _ -> acc) bounds m

(** val segs_last_bound : abound -> ('a1 * abound) list -> abound **)

let rec segs_last_bound l = function
| [] -> l
| x :: q -> segs_last_bound (snd x) q

(** val seg_hull :
    oracle -> 'a1 sgm -> (Zarith_shim.z * Zarith_shim.z) option **)

let seg_hull o m =
  match m.sg_segs with
  | [] -> None
  | _ :: _ ->
    (match b_lo o (fst m.sg_start) with
     | Some a ->
       (match b_hi o (fst (segs_last_bound m.sg_start m.sg_segs)) with
        | Some b -> Some (a, b)
        | None -> None)
     | None -> None)

(** val ib_inner :
    (abound -> abound option) -> ('a1 -> 'a1 -> 'a1) -> bit -> abound ->
    ('a1 * abound) list -> ('a1 * abound) -> ('a1 * abound) list -> 'a1 sgm **)

let rec ib_inner inc sm p l acc cur = function
| [] -> { sg_start = l; sg_segs = (cur :: acc); sg_pad = p }
| x :: t ->
  (match inc (snd x) with
   | Some m' -> ib_inner inc sm p l (cur :: acc) ((fst x), m') t
   | None -> ib_inner inc sm p l acc ((sm (fst cur) (fst x)), (snd cur)) t)

(** val ib_end :
    oracle -> (abound -> abound option) -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1)
    -> ('a1 -> bit) -> bit -> abound -> ('a1 * abound) list -> 'a1 sgm option **)

let rec ib_end o inc sm ofr rw p l = function
| [] -> None
| x :: t ->
  (match inc (snd x) with
   | Some u' -> Some (ib_inner inc sm p l [] ((fst x), u') t)
   | None ->
     (match b_hi o (fst (snd x)) with
      | Some c ->
        Some
          (ib_inner inc sm p l [] ((sm (ofr p) (fst x)),
            (ab_birth (BConst c))) t)
      | None -> ib_end o inc sm ofr rw (bit_join p (rw (fst x))) l t))

(** val ib_start :
    oracle -> (abound -> abound option) -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1)
    -> ('a1 -> bit) -> bit -> abound -> ('a1 * abound) list -> 'a1 sgm option **)

let rec ib_start o inc sm ofr rw p l = function
| [] -> None
| x :: t ->
  (match inc l with
   | Some l' -> ib_end o inc sm ofr rw p l' (rev (x :: t))
   | None ->
     (match b_lo o (fst l) with
      | Some c ->
        ib_end o inc sm ofr rw p (ab_birth (BConst c))
          (rev (((sm (ofr p) (fst x)), (snd x)) :: t))
      | None -> ib_start o inc sm ofr rw (bit_join p (rw (fst x))) (snd x) t))

(** val seg_incr_bound :
    oracle -> ('a1 -> 'a1 -> 'a1) -> (bit -> 'a1) -> ('a1 -> bit) -> var_id ->
    Zarith_shim.z option -> 'a1 sgm -> 'a1 sgm option **)

let seg_incr_bound o sm ofr rw x i m =
  ib_start o (ab_incr_or_const o x i) sm ofr rw m.sg_pad m.sg_start
    (seg_remove_empty o m).sg_segs

type 'm strc = { st_pad : bit; st_flds : (field_id * 'm) list }

(** val st_raw : ('a1 -> bit) -> 'a1 strc -> bit **)

let st_raw rw s =
  fold_right (fun fm acc -> bit_join acc (rw (snd fm))) s.st_pad s.st_flds

(** val st_of_raw : bit -> 'a1 strc **)

let st_of_raw b =
  { st_pad = b; st_flds = [] }

(** val st_read : (bit -> 'a1) -> 'a1 strc -> field_id -> 'a1 **)

let st_read ofr s fi =
  match fld_find fi s.st_flds with
  | Some v -> v
  | None -> ofr s.st_pad

(** val st_update :
    (bit -> 'a1) -> ('a1 -> 'a1 option) -> 'a1 strc -> field_id -> 'a1 strc
    option **)

let st_update ofr fu s fi =
  match fu (st_read ofr s fi) with
  | Some v -> Some { st_pad = s.st_pad; st_flds = (fld_add fi v s.st_flds) }
  | None -> None

(** val st_is_included :
    ('a1 -> 'a1 -> bool) -> (bit -> 'a1) -> 'a1 strc -> 'a1 strc -> bool **)

let st_is_included inc ofr s1 s2 =
  (&&) (bit_is_included s1.st_pad s2.st_pad)
    (forallb (fun k -> inc (st_read ofr s1 k) (st_read ofr s2 k))
      (app (map fst s1.st_flds) (map fst s2.st_flds)))

(** val st_unify :
    (bit -> 'a1) -> ('a1 -> 'a1 -> 'a1) -> 'a1 strc -> 'a1 strc -> 'a1 strc **)

let st_unify ofr fu s1 s2 =
  { st_pad = (bit_join s1.st_pad s2.st_pad); st_flds =
    (app
      (map (fun kv -> ((fst kv), (fu (snd kv) (st_read ofr s2 (fst kv)))))
        s1.st_flds)
      (map (fun kv -> ((fst kv), (fu (ofr s1.st_pad) (snd kv))))
        (filter (fun kv ->
          match fld_find (fst kv) s1.st_flds with
          | Some _ -> false
          | None -> true) s2.st_flds))) }

type 'm disj = (valuation * 'm strc) list

(** val val_eqb : valuation -> valuation -> bool **)

let rec val_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | x :: q1 ->
    (match b with
     | [] -> false
     | y :: q2 ->
       (&&)
         ((&&) (Zarith_shim.z_eqb (fst x) (fst y))
           (Zarith_shim.z_eqb (snd x) (snd y)))
         (val_eqb q1 q2))

(** val dj_find : valuation -> 'a1 disj -> 'a1 strc option **)

let rec dj_find k = function
| [] -> None
| c :: q -> if val_eqb (fst c) k then Some (snd c) else dj_find k q

(** val eval_key :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> field_id -> 'a1 strc ->
    Zarith_shim.z option **)

let eval_key toint ofr key s =
  toint (st_read ofr s key)

(** val is_some : 'a1 option -> bool **)

let is_some = function
| Some _ -> true
| None -> false

(** val keys_candidates :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> field_id list -> 'a1 strc
    -> field_id list **)

let keys_candidates toint ofr fields s =
  filter (fun fi -> is_some (eval_key toint ofr fi s)) fields

(** val evaluate :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> field_id list -> 'a1 strc
    -> valuation **)

let rec evaluate toint ofr keys s =
  match keys with
  | [] -> []
  | fi :: q ->
    (match eval_key toint ofr fi s with
     | Some v -> (fi, v) :: (evaluate toint ofr q s)
     | None -> evaluate toint ofr q s)

(** val dj_keys : 'a1 disj -> field_id list **)

let dj_keys = function
| [] -> []
| c :: _ -> map fst (fst c)

(** val key_add : field_id -> field_id list -> field_id list **)

let rec key_add fi keys = match keys with
| [] -> fi :: []
| k :: q ->
  if Zarith_shim.z_eqb fi k
  then keys
  else if Zarith_shim.z_ltb fi k then fi :: keys else k :: (key_add fi q)

(** val key_remove : field_id -> field_id list -> field_id list **)

let key_remove fi keys =
  filter (fun k -> negb (Zarith_shim.z_eqb k fi)) keys

(** val key_inter : field_id list -> field_id list -> field_id list **)

let key_inter k1 k2 =
  filter (fun x -> zmem x k2) k1

(** val dj_insert :
    ('a1 strc -> 'a1 strc -> 'a1 strc) -> valuation -> 'a1 strc -> 'a1 disj ->
    'a1 disj **)

let rec dj_insert mg k s = function
| [] -> (k, s) :: []
| c :: q ->
  if val_eqb (fst c) k
  then ((fst c), (mg s (snd c))) :: q
  else c :: (dj_insert mg k s q)

(** val dj_reevaluate :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> ('a1 strc -> 'a1 strc ->
    'a1 strc) -> field_id list -> 'a1 disj -> 'a1 disj **)

let dj_reevaluate toint ofr mg keys d =
  fold_right (fun c acc ->
    dj_insert mg (evaluate toint ofr keys (snd c)) (snd c) acc) [] d

(** val dj_smash :
    ('a1 strc -> 'a1 strc -> 'a1 strc) -> 'a1 disj -> 'a1 strc **)

let dj_smash mg = function
| [] -> st_of_raw bit_top
| c :: q -> fold_left (fun acc x -> mg (snd x) acc) q (snd c)

(** val dj_of_struct :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> field_id list -> 'a1 strc
    -> 'a1 disj **)

let dj_of_struct toint ofr fields s =
  ((evaluate toint ofr (keys_candidates toint ofr fields s) s), s) :: []

(** val dj_of_raw :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> field_id list -> bit ->
    'a1 disj **)

let dj_of_raw toint ofr fields b =
  dj_of_struct toint ofr fields (st_of_raw b)

(** val dj_is_included :
    ('a1 -> 'a1 -> bool) -> (bit -> 'a1) -> 'a1 disj -> 'a1 disj -> bool **)

let dj_is_included inc ofr d1 d2 =
  forallb (fun c ->
    match dj_find (fst c) d2 with
    | Some s2 -> st_is_included inc ofr (snd c) s2
    | None -> false) d1

(** val dj_unify :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> ('a1 strc -> 'a1 strc ->
    'a1 strc) -> ('a1 strc -> 'a1 strc -> 'a1 strc) -> ('a1 -> 'a1 -> 'a1) ->
    'a1 disj -> 'a1 disj -> 'a1 disj **)

let dj_unify toint ofr mgl mgr fu d1 d2 =
  let keys = key_inter (dj_keys d1) (dj_keys d2) in
  let m1 = dj_reevaluate toint ofr mgl keys d1 in
  let m2 = dj_reevaluate toint ofr mgr keys d2 in
  app
    (map (fun c ->
      match dj_find (fst c) m2 with
      | Some s2 -> ((fst c), (st_unify ofr fu (snd c) s2))
      | None -> c) m1)
    (filter (fun c -> negb (is_some (dj_find (fst c) m1))) m2)

(** val dj_read :
    (bit -> 'a1) -> ('a1 -> 'a2) -> ('a2 -> 'a2 -> 'a2) -> 'a1 disj ->
    field_id -> 'a2 option **)

let dj_read ofr mp red d fi =
  fold_left (fun acc c -> opt_red red acc (mp (st_read ofr (snd c) fi))) d
    None

(** val dj_update :
    ('a1 -> Zarith_shim.z option) -> (bit -> 'a1) -> ('a1 strc -> 'a1 strc ->
    'a1 strc) -> ('a1 -> 'a1 option) -> 'a1 disj -> field_id -> 'a1 disj
    option **)

let dj_update toint ofr mg fu d fi =
  let d' =
    flat_map (fun c ->
      match st_update ofr fu (snd c) fi with
      | Some s -> ((fst c), s) :: []
      | None -> []) d
  in
  (match d' with
   | [] -> None
   | _ :: _ ->
     let is_key =
       forallb (fun c -> is_some (eval_key toint ofr fi (snd c))) d'
     in
     let old = dj_keys d' in
     if (||) is_key (zmem fi old)
     then Some
            (dj_reevaluate toint ofr mg
              (if is_key then key_add fi old else key_remove fi old) d')
     else Some d')

type cfg = { cfg_disj : bool; cfg_limit : int;
             cfg_keys : (comp_id -> field_id list) }

(** val of_strc : comp_id -> mem strc -> mem **)

let of_strc ci s =
  MStruct (ci, s.st_pad, s.st_flds)

(** val of_sgm : mtyp -> mem sgm -> mem **)

let of_sgm cell s =
  MArray (cell, s.sg_start, s.sg_segs, s.sg_pad)

(** val to_strc0 : mem -> mem strc **)

let to_strc0 m = match m with
| MStruct (_, pad, flds) -> { st_pad = pad; st_flds = flds }
| _ -> st_of_raw (raw m)

(** val to_d : (valuation * mem) list -> mem disj **)

let to_d cases =
  map (fun c -> ((fst c), (to_strc0 (snd c)))) cases

(** val of_d : comp_id -> mem disj -> (valuation * mem) list **)

let of_d ci d =
  map (fun c -> ((fst c), (of_strc ci (snd c)))) d

(** val collapse : mem -> mem -> mem **)

let collapse m1 m2 =
  MRaw (bit_join (raw m1) (raw m2))

(** val tm_top : mem **)

let tm_top =
  MRaw bit_top

(** val tm_zero : mem **)

let tm_zero =
  MRaw bit_zero

(** val tm_is_top : mem -> bool **)

let tm_is_top = function
| MRaw b ->
  (match b with
   | BAny (bs, i) ->
     (match bs with
      | BasesTop -> (match i with
                     | SurelyInit -> false
                     | MaybeUninit -> true)
      | BasesSet _ -> false)
   | _ -> false)
| _ -> false

(** val of_value : mtyp -> mval -> mem **)

let of_value ty v =
  MScalar (v, ty)

(** val to_value : mtyp -> mem -> mval **)

let to_value ty m = match m with
| MScalar (v, t) -> if are_typ_compatible t ty then v else mv_of_bit (raw m)
| _ -> mv_of_bit (raw m)

(** val tm_toint : mem -> Zarith_shim.z option **)

let rec tm_toint = function
| MRaw b -> (match b with
             | BZero _ -> Some Zarith_shim.z_zero
             | _ -> None)
| MScalar (v, _) -> mv_to_integer v
| MUnion (_, _, m') -> tm_toint m'
| _ -> None

(** val mem_size : mem -> int **)

let rec mem_size = function
| MStruct (_, _, flds) ->
  Stdlib.succ (fold_right (fun kv acc -> (+) (mem_size (snd kv)) acc) 0 flds)
| MDisj (_, cases) ->
  Stdlib.succ (fold_right (fun c acc -> (+) (mem_size (snd c)) acc) 0 cases)
| MUnion (_, _, v) -> Stdlib.succ (mem_size v)
| MArray (_, _, segs, _) ->
  Stdlib.succ (fold_right (fun s acc -> (+) (mem_size (fst s)) acc) 0 segs)
| _ -> Stdlib.succ 0

(** val tm_weak_erase : bit -> mem -> mem **)

let rec tm_weak_erase b m = match m with
| MRaw b' -> MRaw (bit_join b' b)
| MScalar (v, ty) ->
  if bit_is_any b
  then MRaw (bit_join (mv_to_bit v) b)
  else MScalar ((mv_join (mv_of_bit b) v), ty)
| MStruct (ci, pad, flds) ->
  MStruct (ci, (bit_join b pad),
    (map (fun kv -> ((fst kv), (tm_weak_erase b (snd kv)))) flds))
| MDisj (ci, cases) ->
  (match cases with
   | [] -> MRaw b
   | _ :: _ ->
     MDisj (ci, (map (fun c -> ((fst c), (tm_weak_erase b (snd c)))) cases)))
| MUnion (fi, pad, v) -> MUnion (fi, (bit_join pad b), (tm_weak_erase b v))
| MArray (_, _, _, _) -> MRaw (bit_join (raw m) b)

(** val raw_to_array : oracle -> mem sgm -> bit -> mem sgm option **)

let raw_to_array o proto b =
  match seg_hull o proto with
  | Some lu ->
    if Zarith_shim.z_leb (fst lu) (snd lu)
    then Some (seg_single b (BConst (fst lu)) (BConst (snd lu)) (MRaw b))
    else None
  | None -> None

(** val u_arr :
    bioracle -> (side -> mem -> mem -> mem) -> (mem -> mem -> mem) -> mtyp ->
    mem sgm -> mem sgm -> mem -> mem **)

let u_arr bo sm rc cell a1 a2 fbk =
  match seg_unify bo sm (fun x -> MRaw x) rc a1 a2 with
  | Some r -> of_sgm cell r
  | None -> fbk

(** val u_struct :
    (mem -> mem -> mem) -> comp_id -> mem strc -> mem strc -> mem **)

let u_struct rc ci s1 s2 =
  of_strc ci (st_unify (fun x -> MRaw x) rc s1 s2)

(** val u_disj :
    (side -> mem -> mem -> mem) -> (mem -> mem -> mem) -> comp_id -> mem disj
    -> mem disj -> mem **)

let u_disj sm rc ci d1 d2 =
  MDisj (ci,
    (of_d ci
      (dj_unify tm_toint (fun x -> MRaw x)
        (st_unify (fun x -> MRaw x) (sm SLeft))
        (st_unify (fun x -> MRaw x) (sm SRight)) rc d1 d2)))

(** val unify_step :
    cfg -> bioracle -> (mval -> mval -> mval) -> (mem -> mem -> mem) -> (side
    -> mem -> mem -> mem) -> mem -> mem -> mem **)

let unify_step c bo fv rc sm m1 m2 =
  match m1 with
  | MRaw b1 ->
    (match m2 with
     | MRaw b2 -> MRaw (bit_join b1 b2)
     | MStruct (ci, pad, flds) ->
       u_struct rc ci (st_of_raw b1) { st_pad = pad; st_flds = flds }
     | MDisj (ci, cases) ->
       u_disj sm rc ci
         (dj_of_raw tm_toint (fun x -> MRaw x) (c.cfg_keys ci) b1)
         (to_d cases)
     | MArray (cell, st, sg, pd) ->
       (match raw_to_array (bo SRight) { sg_start = st; sg_segs = sg; sg_pad =
                pd } b1 with
        | Some a1 ->
          u_arr bo sm rc cell a1 { sg_start = st; sg_segs = sg; sg_pad = pd }
            (tm_weak_erase b1 m2)
        | None -> tm_weak_erase b1 m2)
     | _ -> tm_weak_erase b1 m2)
  | MScalar (v1, t1) ->
    (match m2 with
     | MRaw b2 -> tm_weak_erase b2 m1
     | MScalar (v2, t2) ->
       if are_typ_compatible t1 t2
       then MScalar ((fv v1 v2), t1)
       else collapse m1 m2
     | _ -> collapse m1 m2)
  | MStruct (ci1, pad1, flds1) ->
    (match m2 with
     | MRaw b2 ->
       u_struct rc ci1 { st_pad = pad1; st_flds = flds1 } (st_of_raw b2)
     | MStruct (ci2, pad2, flds2) ->
       if Zarith_shim.z_eqb ci1 ci2
       then u_struct rc ci1 { st_pad = pad1; st_flds = flds1 } { st_pad =
              pad2; st_flds = flds2 }
       else collapse m1 m2
     | _ -> collapse m1 m2)
  | MDisj (ci1, cases1) ->
    (match m2 with
     | MRaw b2 ->
       u_disj sm rc ci1 (to_d cases1)
         (dj_of_raw tm_toint (fun x -> MRaw x) (c.cfg_keys ci1) b2)
     | MDisj (ci2, cases2) ->
       if Zarith_shim.z_eqb ci1 ci2
       then u_disj sm rc ci1 (to_d cases1) (to_d cases2)
       else collapse m1 m2
     | _ -> collapse m1 m2)
  | MUnion (f1, p1, v1) ->
    (match m2 with
     | MRaw b2 -> tm_weak_erase b2 m1
     | MUnion (f2, p2, v2) ->
       if Zarith_shim.z_eqb f1 f2
       then MUnion (f1, (bit_join p1 p2), (rc v1 v2))
       else collapse m1 m2
     | _ -> collapse m1 m2)
  | MArray (c1, st1, sg1, pd1) ->
    (match m2 with
     | MRaw b2 ->
       (match raw_to_array (bo SLeft) { sg_start = st1; sg_segs = sg1;
                sg_pad = pd1 } b2 with
        | Some a2 ->
          u_arr bo sm rc c1 { sg_start = st1; sg_segs = sg1; sg_pad = pd1 } a2
            (tm_weak_erase b2 m1)
        | None -> tm_weak_erase b2 m1)
     | MArray (c2, st2, sg2, pd2) ->
       if are_typ_compatible c1 c2
       then u_arr bo sm rc c1 { sg_start = st1; sg_segs = sg1; sg_pad = pd1 }
              { sg_start = st2; sg_segs = sg2; sg_pad = pd2 } (collapse m1 m2)
       else collapse m1 m2
     | _ -> collapse m1 m2)

(** val tm_unify :
    int -> cfg -> bioracle -> (mval -> mval -> mval) -> mem -> mem -> mem **)

let rec tm_unify fuel c bo fv m1 m2 =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> collapse m1 m2)
    (fun n ->
    unify_step c bo fv (tm_unify n c bo fv) (fun sd ->
      tm_unify n c (fun _ -> bo sd) mv_join) m1 m2)
    fuel

(** val tm_join : cfg -> bioracle -> mem -> mem -> mem **)

let tm_join c bo m1 m2 =
  tm_unify (Stdlib.succ ((+) (mem_size m1) (mem_size m2))) c bo mv_join m1 m2

(** val tm_widen :
    cfg -> bioracle -> Zarith_shim.z list -> mem -> mem -> mem **)

let tm_widen c bo hints m1 m2 =
  tm_unify (Stdlib.succ ((+) (mem_size m1) (mem_size m2))) c bo
    (mv_widen hints) m1 m2

(** val tm_smash : cfg -> oracle -> mem -> mem -> mem **)

let tm_smash c o m1 m2 =
  tm_join c (fun _ -> o) m1 m2

(** val tm_read :
    oracle -> (mtyp -> mem -> 'a1) -> ('a1 -> 'a1 -> 'a1) -> aoffset -> mem ->
    'a1 **)

let rec tm_read o mp red off m =
  match off with
  | ANoOffset ty -> mp ty m
  | AIndex (lo, hi, elem, sub) ->
    (match m with
     | MArray (cell, st, sg, pd) ->
       if are_typ_compatible cell elem
       then (match seg_read o (fun x -> MRaw x) (tm_read o mp red sub) red
                     { sg_start = st; sg_segs = sg; sg_pad = pd } lo hi with
             | Some r -> r
             | None ->
               seg_read_any (fun x -> MRaw x) (tm_read o mp red sub) red
                 { sg_start = st; sg_segs = sg; sg_pad = pd })
       else tm_read o mp red sub (MRaw (raw m))
     | _ -> tm_read o mp red sub (MRaw (raw m)))
  | AField (ci, is_struct, fi, sub) ->
    if is_struct
    then (match m with
          | MStruct (cj, pad, flds) ->
            if Zarith_shim.z_eqb cj ci
            then tm_read o mp red sub
                   (st_read (fun x -> MRaw x) { st_pad = pad; st_flds = flds }
                     fi)
            else tm_read o mp red sub (MRaw (raw m))
          | MDisj (cj, cases) ->
            (match if Zarith_shim.z_eqb cj ci
                   then dj_read (fun x -> MRaw x) (tm_read o mp red sub) red
                          (to_d cases) fi
                   else None with
             | Some r -> r
             | None -> tm_read o mp red sub (MRaw (raw m)))
          | _ -> tm_read o mp red sub (MRaw (raw m)))
    else (match m with
          | MUnion (fj, _, v) ->
            if Zarith_shim.z_eqb fj fi
            then tm_read o mp red sub v
            else tm_read o mp red sub (MRaw (raw m))
          | _ -> tm_read o mp red sub (MRaw (raw m)))

(** val tm_get : oracle -> mem -> aoffset -> mval **)

let tm_get o m off =
  tm_read o to_value mv_join off m

(** val tm_extract : cfg -> oracle -> mem -> aoffset -> mem **)

let tm_extract c o m off =
  tm_read o (fun _ x -> x) (tm_smash c o) off m

(** val fb : bit -> mem -> mem **)

let fb nb m =
  MRaw (bit_join (raw m) nb)

(** val mg_strc : cfg -> oracle -> mem strc -> mem strc -> mem strc **)

let mg_strc c o =
  st_unify (fun x -> MRaw x) (tm_smash c o)

(** val to_strc : cfg -> oracle -> comp_id -> mem -> mem strc **)

let to_strc c o ci m = match m with
| MStruct (cj, pad, flds) ->
  if Zarith_shim.z_eqb cj ci
  then { st_pad = pad; st_flds = flds }
  else st_of_raw (raw m)
| MDisj (cj, cases) ->
  if Zarith_shim.z_eqb cj ci
  then dj_smash (mg_strc c o) (to_d cases)
  else st_of_raw (raw m)
| _ -> st_of_raw (raw m)

(** val to_disj : cfg -> comp_id -> mem -> mem disj **)

let to_disj c ci m = match m with
| MStruct (cj, pad, flds) ->
  if Zarith_shim.z_eqb cj ci
  then dj_of_struct tm_toint (fun x -> MRaw x) (c.cfg_keys ci) { st_pad = pad;
         st_flds = flds }
  else dj_of_raw tm_toint (fun x -> MRaw x) (c.cfg_keys ci) (raw m)
| MDisj (cj, cases) ->
  if Zarith_shim.z_eqb cj ci
  then to_d cases
  else dj_of_raw tm_toint (fun x -> MRaw x) (c.cfg_keys ci) (raw m)
| _ -> dj_of_raw tm_toint (fun x -> MRaw x) (c.cfg_keys ci) (raw m)

(** val un_old : field_id -> mem -> bit * mem **)

let un_old fi m = match m with
| MUnion (fj, pad, v) ->
  if Zarith_shim.z_eqb fj fi then (pad, v) else ((raw m), (MRaw (raw m)))
| _ -> ((raw m), (MRaw (raw m)))

(** val upd_fresh :
    (mem -> mem option) -> mbound -> mbound -> mtyp -> mem -> mem option **)

let upd_fresh fu lo hi elem m =
  match fu (MRaw (raw m)) with
  | Some nv -> Some (of_sgm elem (seg_single (raw m) lo (mb_succ hi) nv))
  | None -> None

(** val upd_arr :
    cfg -> oracle -> bit -> (mem -> mem option) -> mbound -> mbound -> mtyp ->
    mem sgm -> mem -> mem option **)

let upd_arr c o nb fu lo hi cell a m =
  match seg_update o (tm_smash c o) (fun x -> MRaw x) c.cfg_limit fu false a
          lo (mb_succ hi) with
  | TBTop -> Some (fb nb m)
  | TBBot -> None
  | TBVal r -> Some (of_sgm cell r)

(** val tm_update :
    cfg -> oracle -> (bool -> mtyp -> mem -> mem option) -> bit -> bool ->
    aoffset -> mem -> mem option **)

let rec tm_update c o f nb weak off m =
  match off with
  | ANoOffset ty -> f weak ty m
  | AIndex (lo, hi, elem, sub) ->
    (match m with
     | MArray (cell, st, sg, pd) ->
       if are_typ_compatible cell elem
       then upd_arr c o nb (tm_update c o f nb weak sub) lo hi cell
              { sg_start = st; sg_segs = sg; sg_pad = pd } m
       else upd_fresh (tm_update c o f nb weak sub) lo hi elem m
     | _ -> upd_fresh (tm_update c o f nb weak sub) lo hi elem m)
  | AField (ci, is_struct, fi, sub) ->
    if is_struct
    then if c.cfg_disj
         then (match dj_update tm_toint (fun x -> MRaw x) (mg_strc c o)
                       (tm_update c o f nb weak sub) (to_disj c ci m) fi with
               | Some d -> Some (MDisj (ci, (of_d ci d)))
               | None -> None)
         else (match st_update (fun x -> MRaw x) (tm_update c o f nb weak sub)
                       (to_strc c o ci m) fi with
               | Some s -> Some (of_strc ci s)
               | None -> None)
    else (match tm_update c o f nb weak sub (snd (un_old fi m)) with
          | Some v -> Some (MUnion (fi, (fst (un_old fi m)), v))
          | None -> None)

(** val tm_set :
    cfg -> oracle -> bool -> mem -> aoffset -> mval -> mem option **)

let tm_set c o weak m off nv =
  tm_update c o (fun w ty x -> Some
    (of_value ty (if w then mv_join (to_value ty x) nv else nv)))
    (mv_to_bit nv) weak off m

(** val tm_erase :
    cfg -> oracle -> bool -> mem -> aoffset -> bit -> mem option **)

let tm_erase c o weak m off b =
  tm_update c o (fun w _ x -> Some (if w then tm_weak_erase b x else MRaw b))
    b weak off m

(** val tm_overwrite :
    cfg -> oracle -> bool -> mem -> aoffset -> mem -> mem option **)

let tm_overwrite c o weak dst off src =
  tm_update c o (fun w _ x -> Some (if w then tm_smash c o x src else src))
    (raw src) weak off dst

(** val tm_reinforce :
    cfg -> oracle -> (mval -> mval option) -> mem -> aoffset -> mem option **)

let tm_reinforce c o red m off =
  tm_update c o (fun w ty x ->
    if w then Some x else option_map (of_value ty) (red (to_value ty x)))
    bit_top false off m

(** val add_bounds : cfg -> oracle -> mtyp -> mbound list -> mem -> mem **)

let add_bounds c o ty bounds x = match x with
| MRaw b ->
  (match bounds with
   | [] -> x
   | l :: l0 ->
     (match l0 with
      | [] -> x
      | u :: rest ->
        if b_le o l u
        then of_sgm ty
               (seg_add_bounds o (tm_smash c o) (fun x0 -> MRaw x0)
                 c.cfg_limit rest (seg_single b l u x))
        else x))
| MArray (cell, st, sg, pd) ->
  of_sgm cell
    (seg_add_bounds o (tm_smash c o) (fun x0 -> MRaw x0) c.cfg_limit bounds
      { sg_start = st; sg_segs = sg; sg_pad = pd })
| _ -> x

(** val tm_segmentation_hint :
    cfg -> oracle -> mem -> aoffset -> mbound list -> mem option **)

let tm_segmentation_hint c o m off bounds =
  tm_update c o (fun _ ty x -> Some (add_bounds c o ty bounds x)) bit_top true
    off m

(** val is_mstruct : mem -> bool **)

let is_mstruct = function
| MStruct (_, _, _) -> true
| _ -> false

(** val tm_incl : int -> mem -> mem -> bool **)

let rec tm_incl fuel m1 m2 =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> false)
    (fun n ->
    match m2 with
    | MRaw r -> bit_is_included (raw m1) r
    | MScalar (v2, t2) ->
      (match m1 with
       | MScalar (v1, t1) ->
         (&&) (are_typ_compatible t1 t2) (mv_is_included v1 v2)
       | _ -> false)
    | MStruct (c2, p2, f2) ->
      (match m1 with
       | MStruct (c1, p1, f1) ->
         (&&) (Zarith_shim.z_eqb c1 c2)
           (st_is_included (tm_incl n) (fun x -> MRaw x) { st_pad = p1;
             st_flds = f1 } { st_pad = p2; st_flds = f2 })
       | _ -> false)
    | MDisj (c2, cs2) ->
      (match m1 with
       | MDisj (c1, cs1) ->
         (&&)
           ((&&) (Zarith_shim.z_eqb c1 c2)
             (forallb (fun c -> is_mstruct (snd c)) cs2))
           (dj_is_included (tm_incl n) (fun x -> MRaw x) (to_d cs1)
             (to_d cs2))
       | _ -> false)
    | MUnion (f2, p2, v2) ->
      (match m1 with
       | MUnion (f1, p1, v1) ->
         (&&) ((&&) (Zarith_shim.z_eqb f1 f2) (bit_is_included p1 p2))
           (tm_incl n v1 v2)
       | _ -> false)
    | MArray (c2, s2, g2, d2) ->
      (match m1 with
       | MArray (c1, s1, g1, d1) ->
         (&&) (are_typ_compatible c1 c2)
           (seg_is_included (tm_incl n) { sg_start = s1; sg_segs = g1;
             sg_pad = d1 } { sg_start = s2; sg_segs = g2; sg_pad = d2 })
       | _ -> false))
    fuel

(** val tm_is_included : mem -> mem -> bool **)

let tm_is_included m1 m2 =
  tm_incl (Stdlib.succ ((+) (mem_size m1) (mem_size m2))) m1 m2

(** val tm_incr :
    int -> cfg -> oracle -> var_id -> Zarith_shim.z option -> mem -> mem **)

let rec tm_incr fuel c o x i m =
  (fun fO fS n -> if n = 0 then fO () else fS (n - 1))
    (fun _ -> MRaw (raw m))
    (fun n ->
    match m with
    | MStruct (ci, pad, flds) ->
      MStruct (ci, pad,
        (map (fun kv -> ((fst kv), (tm_incr n c o x i (snd kv)))) flds))
    | MDisj (ci, cases) ->
      MDisj (ci,
        (map (fun k -> ((fst k), (tm_incr n c o x i (snd k)))) cases))
    | MUnion (fi, pad, v) -> MUnion (fi, pad, (tm_incr n c o x i v))
    | MArray (cell, st, sg, pd) ->
      (match seg_incr_bound o (tm_smash c o) (fun x0 -> MRaw x0) raw x i
               { sg_start = st; sg_segs = sg; sg_pad = pd } with
       | Some r -> of_sgm cell (seg_map (tm_incr n c o x i) r)
       | None -> MRaw (raw m))
    | _ -> m)
    fuel

(** val tm_incr_bound :
    cfg -> oracle -> var_id -> Zarith_shim.z option -> mem -> mem **)

let tm_incr_bound c o x i m =
  tm_incr (mem_size m) c o x i m

(** val api_bit_join : bit -> bit -> bit **)

let api_bit_join =
  bit_join

(** val api_bit_is_included : bit -> bit -> bool **)

let api_bit_is_included =
  bit_is_included

(** val api_bit_eqb : bit -> bit -> bool **)

let api_bit_eqb =
  bit_eqb

(** val api_mv_top : mval **)

let api_mv_top =
  mv_top

(** val api_mv_of_int : Zarith_shim.z -> mval **)

let api_mv_of_int =
  mv_of_int

(** val api_mv_of_itv : itv -> mval **)

let api_mv_of_itv =
  mv_of_itv

(** val api_mv_of_bit : bit -> mval **)

let api_mv_of_bit =
  mv_of_bit

(** val api_mv_to_bit : mval -> bit **)

let api_mv_to_bit =
  mv_to_bit

(** val api_mv_to_integer : mval -> Zarith_shim.z option **)

let api_mv_to_integer =
  mv_to_integer

(** val api_mv_is_initialized : mval -> bool **)

let api_mv_is_initialized =
  mv_is_initialized

(** val api_mv_join : mval -> mval -> mval **)

let api_mv_join =
  mv_join

(** val api_mv_widen : Zarith_shim.z list -> mval -> mval -> mval **)

let api_mv_widen =
  mv_widen

(** val api_mv_is_included : mval -> mval -> bool **)

let api_mv_is_included =
  mv_is_included

(** val api_mv_narrow : mval -> mval -> mval option **)

let api_mv_narrow =
  mv_narrow

(** val api_typ_eqb : mtyp -> mtyp -> bool **)

let api_typ_eqb =
  typ_eqb

(** val api_typ_size : mtyp -> Zarith_shim.z option **)

let api_typ_size =
  typ_size

(** val api_are_typ_compatible : mtyp -> mtyp -> bool **)

let api_are_typ_compatible =
  are_typ_compatible

(** val api_ao_eqb : aoffset -> aoffset -> bool **)

let api_ao_eqb =
  ao_eqb

(** val api_ao_append : aoffset -> aoffset -> aoffset **)

let api_ao_append =
  ao_append

(** val api_ao_add_index : oracle -> aoffset -> mbound -> aoffset option **)

let api_ao_add_index =
  ao_add_index

(** val api_ao_is_singleton : oracle -> aoffset -> bool **)

let api_ao_is_singleton =
  ao_is_singleton

(** val api_ao_references : aoffset -> var_id list **)

let api_ao_references =
  ao_references

(** val api_ao_of_var_address : mtyp -> aoffset **)

let api_ao_of_var_address =
  ao_of_var_address

(** val api_ao_of_ival : comp_env -> mtyp -> mtyp -> itv -> aoffset option **)

let api_ao_of_ival =
  ao_of_ival

(** val api_path_bit_offset :
    comp_env -> mtyp -> pstep list -> Zarith_shim.z option **)

let api_path_bit_offset =
  path_bit_offset

(** val api_b_cmp : oracle -> mbound -> mbound -> bcmp **)

let api_b_cmp =
  b_cmp

(** val api_b_lt : oracle -> mbound -> mbound -> bool **)

let api_b_lt =
  b_lt

(** val api_b_le : oracle -> mbound -> mbound -> bool **)

let api_b_le =
  b_le

(** val api_b_eq : oracle -> mbound -> mbound -> bool **)

let api_b_eq =
  b_eq

(** val api_b_to_integer : oracle -> mbound -> Zarith_shim.z option **)

let api_b_to_integer =
  b_to_integer

(** val api_b_lower_bound : bioracle -> mbound -> mbound -> mbound option **)

let api_b_lower_bound =
  b_lower_bound

(** val api_b_upper_bound : bioracle -> mbound -> mbound -> mbound option **)

let api_b_upper_bound =
  b_upper_bound

(** val api_mb_succ : mbound -> mbound **)

let api_mb_succ =
  mb_succ

(** val api_mb_pred : mbound -> mbound **)

let api_mb_pred =
  mb_pred

(** val api_mb_incr :
    var_id -> Zarith_shim.z option -> mbound -> mbound option **)

let api_mb_incr =
  mb_incr

(** val api_seg_single : bit -> mbound -> mbound -> mem -> mem sgm **)

let api_seg_single =
  seg_single

(** val api_seg_raw : mem sgm -> bit **)

let api_seg_raw =
  seg_raw raw

(** val api_seg_hull :
    oracle -> mem sgm -> (Zarith_shim.z * Zarith_shim.z) option **)

let api_seg_hull =
  seg_hull

(** val api_seg_remove_empty : oracle -> mem sgm -> mem sgm **)

let api_seg_remove_empty =
  seg_remove_empty

(** val api_seg_aging : mem sgm -> mem sgm **)

let api_seg_aging =
  seg_aging

(** val api_st_read : mem strc -> field_id -> mem **)

let api_st_read =
  st_read (fun x -> MRaw x)

(** val api_st_raw : mem strc -> bit **)

let api_st_raw =
  st_raw raw

(** val api_mk_cfg : bool -> int -> (comp_id -> field_id list) -> cfg **)

let api_mk_cfg x x0 x1 =
  { cfg_disj = x; cfg_limit = x0; cfg_keys = x1 }

(** val api_raw : mem -> bit **)

let api_raw =
  raw

(** val api_of_raw : bit -> mem **)

let api_of_raw =
  of_raw

(** val api_of_value : mtyp -> mval -> mem **)

let api_of_value =
  of_value

(** val api_to_value : mtyp -> mem -> mval **)

let api_to_value =
  to_value

(** val api_top : mem **)

let api_top =
  tm_top

(** val api_zero : mem **)

let api_zero =
  tm_zero

(** val api_is_top : mem -> bool **)

let api_is_top =
  tm_is_top

(** val api_get : oracle -> mem -> aoffset -> mval **)

let api_get =
  tm_get

(** val api_extract : cfg -> oracle -> mem -> aoffset -> mem **)

let api_extract =
  tm_extract

(** val api_weak_erase : bit -> mem -> mem **)

let api_weak_erase =
  tm_weak_erase

(** val api_erase :
    cfg -> oracle -> bool -> mem -> aoffset -> bit -> mem option **)

let api_erase =
  tm_erase

(** val api_set :
    cfg -> oracle -> bool -> mem -> aoffset -> mval -> mem option **)

let api_set =
  tm_set

(** val api_overwrite :
    cfg -> oracle -> bool -> mem -> aoffset -> mem -> mem option **)

let api_overwrite =
  tm_overwrite

(** val api_reinforce :
    cfg -> oracle -> (mval -> mval option) -> mem -> aoffset -> mem option **)

let api_reinforce =
  tm_reinforce

(** val api_is_included : mem -> mem -> bool **)

let api_is_included =
  tm_is_included

(** val api_join : cfg -> bioracle -> mem -> mem -> mem **)

let api_join =
  tm_join

(** val api_widen :
    cfg -> bioracle -> Zarith_shim.z list -> mem -> mem -> mem **)

let api_widen =
  tm_widen

(** val api_smash : cfg -> oracle -> mem -> mem -> mem **)

let api_smash =
  tm_smash

(** val api_incr_bound :
    cfg -> oracle -> var_id -> Zarith_shim.z option -> mem -> mem **)

let api_incr_bound =
  tm_incr_bound

(** val api_segmentation_hint :
    cfg -> oracle -> mem -> aoffset -> mbound list -> mem option **)

let api_segmentation_hint =
  tm_segmentation_hint
