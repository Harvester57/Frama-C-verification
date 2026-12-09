
type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val fst : __ -> __ -> ('a1 * 'a2) -> 'a1 **)

let fst _ _ = function
| (x, _) -> x

(** val snd : __ -> __ -> ('a1 * 'a2) -> 'a2 **)

let snd _ _ = function
| (_, y) -> y



(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

module Pos =
 struct
  (** val add_carry : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

  let rec add_carry x y =
    Zarith_shim.z_pos_case
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> Zarith_shim.z_2p1 (add_carry p q))
        (fun q -> Zarith_shim.z_2p (add_carry p q))
        (fun _ -> Zarith_shim.z_2p1 (Zarith_shim.z_succ p))
        y)
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> Zarith_shim.z_2p (add_carry p q))
        (fun q -> Zarith_shim.z_2p1 (Zarith_shim.z_add p q))
        (fun _ -> Zarith_shim.z_2p (Zarith_shim.z_succ p))
        y)
      (fun _ ->
      Zarith_shim.z_pos_case
        (fun q -> Zarith_shim.z_2p1 (Zarith_shim.z_succ q))
        (fun q -> Zarith_shim.z_2p (Zarith_shim.z_succ q))
        (fun _ -> Zarith_shim.z_2p1 Zarith_shim.z_one)
        y)
      x

  (** val pred_double : Zarith_shim.z -> Zarith_shim.z **)

  let rec pred_double x =
    Zarith_shim.z_pos_case
      (fun p -> Zarith_shim.z_2p1 (Zarith_shim.z_2p p))
      (fun p -> Zarith_shim.z_2p1 (pred_double p))
      (fun _ -> Zarith_shim.z_one)
      x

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
      (fun p -> IsPos (Zarith_shim.z_2p (pred_double p)))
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
        (fun _ -> IsPos (pred_double p))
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
        (fun _ -> IsPos (pred_double p))
        y)
      (fun p ->
      Zarith_shim.z_pos_case
        (fun q -> double_mask (sub_mask_carry p q))
        (fun q -> succ_double_mask (sub_mask_carry p q))
        (fun _ -> double_pred_mask p)
        y)
      (fun _ -> IsNeg)
      x

  (** val iter : __ -> ('a1 -> 'a1) -> 'a1 -> Zarith_shim.z -> 'a1 **)

  let rec iter a f x n0 =
    Zarith_shim.z_pos_case
      (fun n' -> f (iter a f (iter a f x n') n'))
      (fun n' -> iter a f (iter a f x n') n')
      (fun _ -> f x)
      n0

  (** val div2 : Zarith_shim.z -> Zarith_shim.z **)

  let div2 p =
    Zarith_shim.z_pos_case
      (fun p0 -> p0)
      (fun p0 -> p0)
      (fun _ -> Zarith_shim.z_one)
      p

  (** val div2_up : Zarith_shim.z -> Zarith_shim.z **)

  let div2_up p =
    Zarith_shim.z_pos_case
      (fun p0 -> Zarith_shim.z_succ p0)
      (fun p0 -> p0)
      (fun _ -> Zarith_shim.z_one)
      p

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

module N =
 struct
  (** val succ_double : Zarith_shim.z -> Zarith_shim.z **)

  let succ_double x =
    Zarith_shim.z_n_case
      (fun _ -> Zarith_shim.z_one)
      (fun p -> (Zarith_shim.z_2p1 p))
      x

  (** val double : Zarith_shim.z -> Zarith_shim.z **)

  let double n0 =
    Zarith_shim.z_n_case
      (fun _ -> Zarith_shim.z_zero)
      (fun p -> (Zarith_shim.z_2p p))
      n0

  (** val sub : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z **)

  let sub n0 m =
    Zarith_shim.z_n_case
      (fun _ -> Zarith_shim.z_zero)
      (fun n' ->
      Zarith_shim.z_n_case
        (fun _ -> n0)
        (fun m' ->
        match Pos.sub_mask n' m' with
        | Pos.IsPos p -> p
        | _ -> Zarith_shim.z_zero)
        m)
      n0

  (** val compare : Zarith_shim.z -> Zarith_shim.z -> int **)

  let compare n0 m =
    Zarith_shim.z_n_case
      (fun _ -> Zarith_shim.z_n_case
                  (fun _ -> 0)
                  (fun _ -> (-1))
                  m)
      (fun n' ->
      Zarith_shim.z_n_case
        (fun _ -> 1)
        (fun m' -> Zarith_shim.z_compare n' m')
        m)
      n0

  (** val leb : Zarith_shim.z -> Zarith_shim.z -> bool **)

  let leb x y =
    (fun fEq fLt fGt c -> if c = 0 then fEq () else if c < 0 then fLt () else fGt ())
      (fun _ -> true)
      (fun _ -> true)
      (fun _ -> false)
      (compare x y)

  (** val pos_div_eucl :
      Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z * Zarith_shim.z **)

  let rec pos_div_eucl a b =
    Zarith_shim.z_pos_case
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = succ_double r in
      if leb b r' then ((succ_double q), (sub r' b)) else ((double q), r'))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = double r in
      if leb b r' then ((succ_double q), (sub r' b)) else ((double q), r'))
      (fun _ ->
      Zarith_shim.z_n_case
        (fun _ -> (Zarith_shim.z_zero, Zarith_shim.z_one))
        (fun p ->
        Zarith_shim.z_pos_case
          (fun _ -> (Zarith_shim.z_zero, Zarith_shim.z_one))
          (fun _ -> (Zarith_shim.z_zero, Zarith_shim.z_one))
          (fun _ -> (Zarith_shim.z_one, Zarith_shim.z_zero))
          p)
        b)
      a
 end

module Z =
 struct
 end

(** val map : __ -> __ -> ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map a b f = function
| [] -> []
| a0 :: l0 -> (f a0) :: (map a b f l0)

type bridge_error =
| MachdepMismatch of Zarith_shim.z
| TypeOrSignednessMismatch of Zarith_shim.z
| ImplicitCastMismatch of Zarith_shim.z
| VolatileMismatch of Zarith_shim.z
| BitfieldUnsupported of Zarith_shim.z
| EvalOrderSideEffectHazard of Zarith_shim.z
| FloatLiteralMismatch of Zarith_shim.z
| UnsupportedAsmOrGnuExt of Zarith_shim.z
| ControlFlowMismatch of Zarith_shim.z
| GlobalInitMismatch of Zarith_shim.z

type 'a validation_result =
| VOk of 'a
| VErr of bridge_error

(** val vbind :
    __ -> __ -> 'a1 validation_result -> ('a1 -> 'a2 validation_result) -> 'a2
    validation_result **)

let vbind _ _ r f =
  match r with
  | VOk a -> f a
  | VErr e -> VErr e

(** val bridge_error_code : bridge_error -> Zarith_shim.z **)

let bridge_error_code = function
| MachdepMismatch _ -> Zarith_shim.z_one
| TypeOrSignednessMismatch _ -> (Zarith_shim.z_2p Zarith_shim.z_one)
| ImplicitCastMismatch _ -> (Zarith_shim.z_2p1 Zarith_shim.z_one)
| VolatileMismatch _ ->
  (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one))
| BitfieldUnsupported _ ->
  (Zarith_shim.z_2p1 (Zarith_shim.z_2p Zarith_shim.z_one))
| EvalOrderSideEffectHazard _ ->
  (Zarith_shim.z_2p (Zarith_shim.z_2p1 Zarith_shim.z_one))
| FloatLiteralMismatch _ ->
  (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 Zarith_shim.z_one))
| UnsupportedAsmOrGnuExt _ ->
  (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one)))
| ControlFlowMismatch _ ->
  (Zarith_shim.z_2p1 (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one)))
| GlobalInitMismatch _ ->
  (Zarith_shim.z_2p (Zarith_shim.z_2p1 (Zarith_shim.z_2p Zarith_shim.z_one)))

(** val bridge_error_detail : bridge_error -> Zarith_shim.z **)

let bridge_error_detail = function
| MachdepMismatch c -> c
| TypeOrSignednessMismatch c -> c
| ImplicitCastMismatch c -> c
| VolatileMismatch c -> c
| BitfieldUnsupported c -> c
| EvalOrderSideEffectHazard c -> c
| FloatLiteralMismatch c -> c
| UnsupportedAsmOrGnuExt c -> c
| ControlFlowMismatch c -> c
| GlobalInitMismatch c -> c

type bsignedness =
| BSigned
| BUnsigned

type bintsize =
| BI8
| BI16
| BI32
| BIBool

type bfloatsize =
| BF32
| BF64

type btype =
| BTvoid
| BTint of bintsize * bsignedness * bool
| BTlong of bsignedness * bool
| BTfloat of bfloatsize * bool
| BTpointer of btype * bool
| BTarray of btype * Zarith_shim.z * bool
| BTstruct of Zarith_shim.z * bool
| BTunion of Zarith_shim.z * bool
| BTfunction of btype list * btype

(** val bsignedness_eqb : bsignedness -> bsignedness -> bool **)

let bsignedness_eqb s1 s2 =
  match s1 with
  | BSigned -> (match s2 with
                | BSigned -> true
                | BUnsigned -> false)
  | BUnsigned -> (match s2 with
                  | BSigned -> false
                  | BUnsigned -> true)

(** val bintsize_eqb : bintsize -> bintsize -> bool **)

let bintsize_eqb s1 s2 =
  match s1 with
  | BI8 -> (match s2 with
            | BI8 -> true
            | _ -> false)
  | BI16 -> (match s2 with
             | BI16 -> true
             | _ -> false)
  | BI32 -> (match s2 with
             | BI32 -> true
             | _ -> false)
  | BIBool -> (match s2 with
               | BIBool -> true
               | _ -> false)

(** val bfloatsize_eqb : bfloatsize -> bfloatsize -> bool **)

let bfloatsize_eqb s1 s2 =
  match s1 with
  | BF32 -> (match s2 with
             | BF32 -> true
             | BF64 -> false)
  | BF64 -> (match s2 with
             | BF32 -> false
             | BF64 -> true)

(** val btype_volatile : btype -> bool **)

let btype_volatile = function
| BTint (_, _, v) -> v
| BTlong (_, v) -> v
| BTfloat (_, v) -> v
| BTpointer (_, v) -> v
| BTarray (_, _, v) -> v
| BTstruct (_, v) -> v
| BTunion (_, v) -> v
| _ -> false

(** val btype_strip_volatile : btype -> btype **)

let btype_strip_volatile = function
| BTint (sz, sg, _) -> BTint (sz, sg, false)
| BTlong (sg, _) -> BTlong (sg, false)
| BTfloat (fsz, _) -> BTfloat (fsz, false)
| BTpointer (p, _) -> BTpointer (p, false)
| BTarray (e, n0, _) -> BTarray (e, n0, false)
| BTstruct (c, _) -> BTstruct (c, false)
| BTunion (c, _) -> BTunion (c, false)
| x -> x

(** val btype_eqb : btype -> btype -> bool **)

let rec btype_eqb t1 t2 =
  match t1 with
  | BTvoid -> (match t2 with
               | BTvoid -> true
               | _ -> false)
  | BTint (sz1, sg1, v1) ->
    (match t2 with
     | BTint (sz2, sg2, v2) ->
       (&&) ((&&) (bintsize_eqb sz1 sz2) (bsignedness_eqb sg1 sg2))
         (eqb v1 v2)
     | _ -> false)
  | BTlong (sg1, v1) ->
    (match t2 with
     | BTlong (sg2, v2) -> (&&) (bsignedness_eqb sg1 sg2) (eqb v1 v2)
     | _ -> false)
  | BTfloat (f1, v1) ->
    (match t2 with
     | BTfloat (f2, v2) -> (&&) (bfloatsize_eqb f1 f2) (eqb v1 v2)
     | _ -> false)
  | BTpointer (p1, v1) ->
    (match t2 with
     | BTpointer (p2, v2) -> (&&) (btype_eqb p1 p2) (eqb v1 v2)
     | _ -> false)
  | BTarray (e1, n1, v1) ->
    (match t2 with
     | BTarray (e2, n2, v2) ->
       (&&) ((&&) (btype_eqb e1 e2) (Zarith_shim.z_eqb n1 n2)) (eqb v1 v2)
     | _ -> false)
  | BTstruct (c1, v1) ->
    (match t2 with
     | BTstruct (c2, v2) -> (&&) (Zarith_shim.z_eqb c1 c2) (eqb v1 v2)
     | _ -> false)
  | BTunion (c1, v1) ->
    (match t2 with
     | BTunion (c2, v2) -> (&&) (Zarith_shim.z_eqb c1 c2) (eqb v1 v2)
     | _ -> false)
  | BTfunction (a1, r1) ->
    (match t2 with
     | BTfunction (a2, r2) ->
       (&&)
         (let rec list_eq l1 l2 =
            match l1 with
            | [] -> (match l2 with
                     | [] -> true
                     | _ :: _ -> false)
            | x1 :: t1' ->
              (match l2 with
               | [] -> false
               | x2 :: t2' -> (&&) (btype_eqb x1 x2) (list_eq t1' t2'))
          in list_eq a1 a2)
         (btype_eqb r1 r2)
     | _ -> false)

type cil_machdep =
| Mk_cil_machdep of Zarith_shim.z * bool * bool * Zarith_shim.z
   * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
   * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
   * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z

(** val md_ptr_size : cil_machdep -> Zarith_shim.z **)

let md_ptr_size = function
| Mk_cil_machdep (md_ptr_size0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) ->
  md_ptr_size0

(** val md_big_endian : cil_machdep -> bool **)

let md_big_endian = function
| Mk_cil_machdep (_, md_big_endian0, _, _, _, _, _, _, _, _, _, _, _, _, _, _) ->
  md_big_endian0

(** val md_char_signed : cil_machdep -> bool **)

let md_char_signed = function
| Mk_cil_machdep (_, _, md_char_signed0, _, _, _, _, _, _, _, _, _, _, _, _, _) ->
  md_char_signed0

(** val md_sizeof_short : cil_machdep -> Zarith_shim.z **)

let md_sizeof_short = function
| Mk_cil_machdep (_, _, _, md_sizeof_short0, _, _, _, _, _, _, _, _, _, _, _,
                  _) ->
  md_sizeof_short0

(** val md_sizeof_int : cil_machdep -> Zarith_shim.z **)

let md_sizeof_int = function
| Mk_cil_machdep (_, _, _, _, md_sizeof_int0, _, _, _, _, _, _, _, _, _, _, _) ->
  md_sizeof_int0

(** val md_sizeof_long : cil_machdep -> Zarith_shim.z **)

let md_sizeof_long = function
| Mk_cil_machdep (_, _, _, _, _, md_sizeof_long0, _, _, _, _, _, _, _, _, _, _) ->
  md_sizeof_long0

(** val md_sizeof_longlong : cil_machdep -> Zarith_shim.z **)

let md_sizeof_longlong = function
| Mk_cil_machdep (_, _, _, _, _, _, md_sizeof_longlong0, _, _, _, _, _, _, _,
                  _, _) ->
  md_sizeof_longlong0

(** val md_sizeof_float : cil_machdep -> Zarith_shim.z **)

let md_sizeof_float = function
| Mk_cil_machdep (_, _, _, _, _, _, _, md_sizeof_float0, _, _, _, _, _, _, _,
                  _) ->
  md_sizeof_float0

(** val md_sizeof_double : cil_machdep -> Zarith_shim.z **)

let md_sizeof_double = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, md_sizeof_double0, _, _, _, _, _, _,
                  _) ->
  md_sizeof_double0

(** val md_alignof_short : cil_machdep -> Zarith_shim.z **)

let md_alignof_short = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, _, md_alignof_short0, _, _, _, _, _,
                  _) ->
  md_alignof_short0

(** val md_alignof_int : cil_machdep -> Zarith_shim.z **)

let md_alignof_int = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, _, _, md_alignof_int0, _, _, _, _, _) ->
  md_alignof_int0

(** val md_alignof_long : cil_machdep -> Zarith_shim.z **)

let md_alignof_long = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, _, _, _, md_alignof_long0, _, _, _,
                  _) ->
  md_alignof_long0

(** val md_alignof_longlong : cil_machdep -> Zarith_shim.z **)

let md_alignof_longlong = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, _, _, _, _, md_alignof_longlong0, _,
                  _, _) ->
  md_alignof_longlong0

(** val md_alignof_float : cil_machdep -> Zarith_shim.z **)

let md_alignof_float = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, _, _, _, _, _, md_alignof_float0, _,
                  _) ->
  md_alignof_float0

(** val md_alignof_double : cil_machdep -> Zarith_shim.z **)

let md_alignof_double = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, _, _, _, _, _, _,
                  md_alignof_double0, _) ->
  md_alignof_double0

(** val md_alignof_ptr : cil_machdep -> Zarith_shim.z **)

let md_alignof_ptr = function
| Mk_cil_machdep (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, md_alignof_ptr0) ->
  md_alignof_ptr0

type compcert_target_cfg =
| Mk_compcert_target_cfg of bool * bool * bool * Zarith_shim.z * Zarith_shim.z

(** val cc_ptr64 : compcert_target_cfg -> bool **)

let cc_ptr64 = function
| Mk_compcert_target_cfg (cc_ptr65, _, _, _, _) -> cc_ptr65

(** val cc_big_endian : compcert_target_cfg -> bool **)

let cc_big_endian = function
| Mk_compcert_target_cfg (_, cc_big_endian0, _, _, _) -> cc_big_endian0

(** val cc_char_signed : compcert_target_cfg -> bool **)

let cc_char_signed = function
| Mk_compcert_target_cfg (_, _, cc_char_signed0, _, _) -> cc_char_signed0

(** val cc_align_int64 : compcert_target_cfg -> Zarith_shim.z **)

let cc_align_int64 = function
| Mk_compcert_target_cfg (_, _, _, cc_align_int65, _) -> cc_align_int65

(** val cc_align_float64 : compcert_target_cfg -> Zarith_shim.z **)

let cc_align_float64 = function
| Mk_compcert_target_cfg (_, _, _, _, cc_align_float65) -> cc_align_float65

type field_desc =
| Mk_field_desc of Zarith_shim.z * btype * Zarith_shim.z * bool

(** val fd_id : field_desc -> Zarith_shim.z **)

let fd_id = function
| Mk_field_desc (fd_id0, _, _, _) -> fd_id0

(** val fd_type : field_desc -> btype **)

let fd_type = function
| Mk_field_desc (_, fd_type0, _, _) -> fd_type0

(** val fd_offset : field_desc -> Zarith_shim.z **)

let fd_offset = function
| Mk_field_desc (_, _, fd_offset0, _) -> fd_offset0

(** val fd_is_bitfield : field_desc -> bool **)

let fd_is_bitfield = function
| Mk_field_desc (_, _, _, fd_is_bitfield0) -> fd_is_bitfield0

type comp_desc =
| Mk_comp_desc of Zarith_shim.z * bool * bool * Zarith_shim.z * Zarith_shim.z
   * field_desc list

(** val cd_id : comp_desc -> Zarith_shim.z **)

let cd_id = function
| Mk_comp_desc (cd_id0, _, _, _, _, _) -> cd_id0

(** val cd_is_struct : comp_desc -> bool **)

let cd_is_struct = function
| Mk_comp_desc (_, cd_is_struct0, _, _, _, _) -> cd_is_struct0

(** val cd_packed : comp_desc -> bool **)

let cd_packed = function
| Mk_comp_desc (_, _, cd_packed0, _, _, _) -> cd_packed0

(** val cd_sizeof : comp_desc -> Zarith_shim.z **)

let cd_sizeof = function
| Mk_comp_desc (_, _, _, cd_sizeof0, _, _) -> cd_sizeof0

(** val cd_alignof : comp_desc -> Zarith_shim.z **)

let cd_alignof = function
| Mk_comp_desc (_, _, _, _, cd_alignof0, _) -> cd_alignof0

(** val cd_fields : comp_desc -> field_desc list **)

let cd_fields = function
| Mk_comp_desc (_, _, _, _, _, cd_fields0) -> cd_fields0

type bunop =
| BNotbool
| BNotint
| BNeg
| BAbsfloat

type bbinop =
| BAdd
| BSub
| BMul
| BDiv
| BMod
| BAnd
| BOr
| BXor
| BShl
| BShr
| BEq
| BNe
| BLt
| BGt
| BLe
| BGe

(** val bunop_eqb : bunop -> bunop -> bool **)

let bunop_eqb o1 o2 =
  match o1 with
  | BNotbool -> (match o2 with
                 | BNotbool -> true
                 | _ -> false)
  | BNotint -> (match o2 with
                | BNotint -> true
                | _ -> false)
  | BNeg -> (match o2 with
             | BNeg -> true
             | _ -> false)
  | BAbsfloat -> (match o2 with
                  | BAbsfloat -> true
                  | _ -> false)

(** val bbinop_eqb : bbinop -> bbinop -> bool **)

let bbinop_eqb o1 o2 =
  match o1 with
  | BAdd -> (match o2 with
             | BAdd -> true
             | _ -> false)
  | BSub -> (match o2 with
             | BSub -> true
             | _ -> false)
  | BMul -> (match o2 with
             | BMul -> true
             | _ -> false)
  | BDiv -> (match o2 with
             | BDiv -> true
             | _ -> false)
  | BMod -> (match o2 with
             | BMod -> true
             | _ -> false)
  | BAnd -> (match o2 with
             | BAnd -> true
             | _ -> false)
  | BOr -> (match o2 with
            | BOr -> true
            | _ -> false)
  | BXor -> (match o2 with
             | BXor -> true
             | _ -> false)
  | BShl -> (match o2 with
             | BShl -> true
             | _ -> false)
  | BShr -> (match o2 with
             | BShr -> true
             | _ -> false)
  | BEq -> (match o2 with
            | BEq -> true
            | _ -> false)
  | BNe -> (match o2 with
            | BNe -> true
            | _ -> false)
  | BLt -> (match o2 with
            | BLt -> true
            | _ -> false)
  | BGt -> (match o2 with
            | BGt -> true
            | _ -> false)
  | BLe -> (match o2 with
            | BLe -> true
            | _ -> false)
  | BGe -> (match o2 with
            | BGe -> true
            | _ -> false)

type cil_expr =
| CEConstInt of Zarith_shim.z * btype
| CEConstLong of Zarith_shim.z * btype
| CEConstFloat32 of Zarith_shim.z * btype
| CEConstFloat64 of Zarith_shim.z * btype
| CEVar of Zarith_shim.z * btype
| CETemp of Zarith_shim.z * btype
| CEDeref of cil_expr * btype
| CEAddrof of cil_expr * btype
| CEUnop of bunop * cil_expr * btype
| CEBinop of bbinop * cil_expr * cil_expr * btype
| CECast of cil_expr * btype
| CEField of cil_expr * Zarith_shim.z * btype
| CESizeof of btype * btype
| CEAlignof of btype * btype
| CECond of cil_expr * cil_expr * cil_expr * btype
| CEBitfield of cil_expr * Zarith_shim.z * btype
| CESideEffectHazard of Zarith_shim.z * btype

type cil_lval =
| CLVar of Zarith_shim.z * btype
| CLDeref of cil_expr * btype
| CLField of cil_lval * Zarith_shim.z * btype
| CLBitfield of cil_lval * Zarith_shim.z * btype

(** val cil_lval_typeof : cil_lval -> btype **)

let cil_lval_typeof = function
| CLVar (_, ty) -> ty
| CLDeref (_, ty) -> ty
| CLField (_, _, ty) -> ty
| CLBitfield (_, _, ty) -> ty

(** val cil_lval_to_expr : cil_lval -> cil_expr **)

let rec cil_lval_to_expr = function
| CLVar (id, ty) -> CEVar (id, ty)
| CLDeref (e, ty) -> CEDeref (e, ty)
| CLField (b, fid, ty) -> CEField ((cil_lval_to_expr b), fid, ty)
| CLBitfield (b, fid, ty) -> CEBitfield ((cil_lval_to_expr b), fid, ty)

type cil_stmt =
| CSSkip
| CSAssign of cil_lval * cil_expr
| CSSetTemp of Zarith_shim.z * cil_expr
| CSCall of Zarith_shim.z option * cil_expr * cil_expr list
| CSVolatileLoad of Zarith_shim.z * cil_expr * btype
| CSVolatileStore of cil_expr * cil_expr * btype
| CSSeq of cil_stmt * cil_stmt
| CSIf of cil_expr * cil_stmt * cil_stmt
| CSLoop of cil_stmt * cil_stmt
| CSSwitch of cil_expr * (Zarith_shim.z option * cil_stmt) list
| CSBreak
| CSContinue
| CSReturn of cil_expr option
| CSAsm of Zarith_shim.z
| CSGoto of Zarith_shim.z
| CSGnuExt of Zarith_shim.z

type clight_expr =
| KEConstInt of Zarith_shim.z * btype
| KEConstLong of Zarith_shim.z * btype
| KEConstFloat32 of Zarith_shim.z * btype
| KEConstFloat64 of Zarith_shim.z * btype
| KEVar of Zarith_shim.z * btype
| KETemp of Zarith_shim.z * btype
| KEDeref of clight_expr * btype
| KEAddrof of clight_expr * btype
| KEUnop of bunop * clight_expr * btype
| KEBinop of bbinop * clight_expr * clight_expr * btype
| KECast of clight_expr * btype
| KEField of clight_expr * Zarith_shim.z * btype
| KESizeof of btype * btype
| KEAlignof of btype * btype

(** val clight_typeof : clight_expr -> btype **)

let clight_typeof = function
| KEConstInt (_, ty) -> ty
| KEConstLong (_, ty) -> ty
| KEConstFloat32 (_, ty) -> ty
| KEConstFloat64 (_, ty) -> ty
| KEVar (_, ty) -> ty
| KETemp (_, ty) -> ty
| KEDeref (_, ty) -> ty
| KEAddrof (_, ty) -> ty
| KEUnop (_, _, ty) -> ty
| KEBinop (_, _, _, ty) -> ty
| KECast (_, ty) -> ty
| KEField (_, _, ty) -> ty
| KESizeof (_, ty) -> ty
| KEAlignof (_, ty) -> ty

type clight_stmt =
| KSSkip
| KSAssign of clight_expr * clight_expr
| KSSet of Zarith_shim.z * clight_expr
| KSCall of Zarith_shim.z option * clight_expr * clight_expr list
| KSVolatileLoad of Zarith_shim.z * clight_expr * btype
| KSVolatileStore of clight_expr * clight_expr * btype
| KSSeq of clight_stmt * clight_stmt
| KSIf of clight_expr * clight_stmt * clight_stmt
| KSLoop of clight_stmt * clight_stmt
| KSSwitch of clight_expr * (Zarith_shim.z option * clight_stmt) list
| KSBreak
| KSContinue
| KSReturn of clight_expr option
| KSAsm of Zarith_shim.z
| KSGoto of Zarith_shim.z

type init_datum =
| IDInt8 of Zarith_shim.z
| IDInt16 of Zarith_shim.z
| IDInt32 of Zarith_shim.z
| IDInt64 of Zarith_shim.z
| IDFloat32 of Zarith_shim.z
| IDFloat64 of Zarith_shim.z
| IDSpace of Zarith_shim.z
| IDAddrof of Zarith_shim.z * Zarith_shim.z

(** val init_datum_eqb : init_datum -> init_datum -> bool **)

let init_datum_eqb d1 d2 =
  match d1 with
  | IDInt8 a -> (match d2 with
                 | IDInt8 b -> Zarith_shim.z_eqb a b
                 | _ -> false)
  | IDInt16 a ->
    (match d2 with
     | IDInt16 b -> Zarith_shim.z_eqb a b
     | _ -> false)
  | IDInt32 a ->
    (match d2 with
     | IDInt32 b -> Zarith_shim.z_eqb a b
     | _ -> false)
  | IDInt64 a ->
    (match d2 with
     | IDInt64 b -> Zarith_shim.z_eqb a b
     | _ -> false)
  | IDFloat32 a ->
    (match d2 with
     | IDFloat32 b -> Zarith_shim.z_eqb a b
     | _ -> false)
  | IDFloat64 a ->
    (match d2 with
     | IDFloat64 b -> Zarith_shim.z_eqb a b
     | _ -> false)
  | IDSpace a ->
    (match d2 with
     | IDSpace b -> Zarith_shim.z_eqb a b
     | _ -> false)
  | IDAddrof (s1, o1) ->
    (match d2 with
     | IDAddrof (s2, o2) ->
       (&&) (Zarith_shim.z_eqb s1 s2) (Zarith_shim.z_eqb o1 o2)
     | _ -> false)

(** val init_list_eqb : init_datum list -> init_datum list -> bool **)

let rec init_list_eqb l1 l2 =
  match l1 with
  | [] -> (match l2 with
           | [] -> true
           | _ :: _ -> false)
  | d1 :: t1 ->
    (match l2 with
     | [] -> false
     | d2 :: t2 -> (&&) (init_datum_eqb d1 d2) (init_list_eqb t1 t2))

type global_var_desc =
| Mk_global_var_desc of Zarith_shim.z * btype * bool * bool * init_datum list

(** val gv_id : global_var_desc -> Zarith_shim.z **)

let gv_id = function
| Mk_global_var_desc (gv_id0, _, _, _, _) -> gv_id0

(** val gv_type : global_var_desc -> btype **)

let gv_type = function
| Mk_global_var_desc (_, gv_type0, _, _, _) -> gv_type0

(** val gv_readonly : global_var_desc -> bool **)

let gv_readonly = function
| Mk_global_var_desc (_, _, gv_readonly0, _, _) -> gv_readonly0

(** val gv_volatile : global_var_desc -> bool **)

let gv_volatile = function
| Mk_global_var_desc (_, _, _, gv_volatile0, _) -> gv_volatile0

(** val gv_init : global_var_desc -> init_datum list **)

let gv_init = function
| Mk_global_var_desc (_, _, _, _, gv_init0) -> gv_init0

type cil_function =
| Mk_cil_function of Zarith_shim.z * btype * (Zarith_shim.z * btype) list
   * (Zarith_shim.z * btype) list * cil_stmt

(** val cf_id : cil_function -> Zarith_shim.z **)

let cf_id = function
| Mk_cil_function (cf_id0, _, _, _, _) -> cf_id0

(** val cf_return : cil_function -> btype **)

let cf_return = function
| Mk_cil_function (_, cf_return0, _, _, _) -> cf_return0

(** val cf_params : cil_function -> (Zarith_shim.z * btype) list **)

let cf_params = function
| Mk_cil_function (_, _, cf_params0, _, _) -> cf_params0

(** val cf_vars : cil_function -> (Zarith_shim.z * btype) list **)

let cf_vars = function
| Mk_cil_function (_, _, _, cf_vars0, _) -> cf_vars0

(** val cf_body : cil_function -> cil_stmt **)

let cf_body = function
| Mk_cil_function (_, _, _, _, cf_body0) -> cf_body0

type clight_function =
| Mk_clight_function of Zarith_shim.z * btype * (Zarith_shim.z * btype) list
   * (Zarith_shim.z * btype) list * (Zarith_shim.z * btype) list * clight_stmt

(** val kf_id : clight_function -> Zarith_shim.z **)

let kf_id = function
| Mk_clight_function (kf_id0, _, _, _, _, _) -> kf_id0

(** val kf_return : clight_function -> btype **)

let kf_return = function
| Mk_clight_function (_, kf_return0, _, _, _, _) -> kf_return0

(** val kf_params : clight_function -> (Zarith_shim.z * btype) list **)

let kf_params = function
| Mk_clight_function (_, _, kf_params0, _, _, _) -> kf_params0

(** val kf_vars : clight_function -> (Zarith_shim.z * btype) list **)

let kf_vars = function
| Mk_clight_function (_, _, _, kf_vars0, _, _) -> kf_vars0

(** val kf_body : clight_function -> clight_stmt **)

let kf_body = function
| Mk_clight_function (_, _, _, _, _, kf_body0) -> kf_body0

type cil_program =
| Mk_cil_program of cil_machdep * comp_desc list * global_var_desc list
   * cil_function list * Zarith_shim.z

(** val cp_machdep : cil_program -> cil_machdep **)

let cp_machdep = function
| Mk_cil_program (cp_machdep0, _, _, _, _) -> cp_machdep0

(** val cp_composites : cil_program -> comp_desc list **)

let cp_composites = function
| Mk_cil_program (_, cp_composites0, _, _, _) -> cp_composites0

(** val cp_globals : cil_program -> global_var_desc list **)

let cp_globals = function
| Mk_cil_program (_, _, cp_globals0, _, _) -> cp_globals0

(** val cp_functions : cil_program -> cil_function list **)

let cp_functions = function
| Mk_cil_program (_, _, _, cp_functions0, _) -> cp_functions0

(** val cp_main : cil_program -> Zarith_shim.z **)

let cp_main = function
| Mk_cil_program (_, _, _, _, cp_main0) -> cp_main0

type clight_program =
| Mk_clight_program of compcert_target_cfg * comp_desc list
   * global_var_desc list * clight_function list * Zarith_shim.z

(** val kp_target : clight_program -> compcert_target_cfg **)

let kp_target = function
| Mk_clight_program (kp_target0, _, _, _, _) -> kp_target0

(** val kp_composites : clight_program -> comp_desc list **)

let kp_composites = function
| Mk_clight_program (_, kp_composites0, _, _, _) -> kp_composites0

(** val kp_globals : clight_program -> global_var_desc list **)

let kp_globals = function
| Mk_clight_program (_, _, kp_globals0, _, _) -> kp_globals0

(** val kp_functions : clight_program -> clight_function list **)

let kp_functions = function
| Mk_clight_program (_, _, _, kp_functions0, _) -> kp_functions0

(** val kp_main : clight_program -> Zarith_shim.z **)

let kp_main = function
| Mk_clight_program (_, _, _, _, kp_main0) -> kp_main0

(** val ptr64 : bool **)

let ptr64 =
  true

(** val big_endian : bool **)

let big_endian =
  false

(** val align_int64 : Zarith_shim.z **)

let align_int64 =
  (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one)))

(** val align_float64 : Zarith_shim.z **)

let align_float64 =
  (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one)))

(** val x86_64_linux_compcert_cfg : compcert_target_cfg **)

let x86_64_linux_compcert_cfg =
  Mk_compcert_target_cfg (ptr64, big_endian, true, align_int64, align_float64)

(** val x86_64_linux_cil_machdep : cil_machdep **)

let x86_64_linux_cil_machdep =
  Mk_cil_machdep ((Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one))), false, true, (Zarith_shim.z_2p Zarith_shim.z_one),
    (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one)), (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one))),
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one))), (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one)), (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one))), (Zarith_shim.z_2p Zarith_shim.z_one),
    (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one)), (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one))),
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one))), (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one)), (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one))), (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p Zarith_shim.z_one))))

(** val expected_ptr_size : compcert_target_cfg -> Zarith_shim.z **)

let expected_ptr_size cfg =
  if cc_ptr64 cfg
  then (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
         Zarith_shim.z_one)))
  else (Zarith_shim.z_2p (Zarith_shim.z_2p Zarith_shim.z_one))

(** val check_machdep :
    cil_machdep -> compcert_target_cfg -> unit validation_result **)

let check_machdep md cfg =
  if negb (Zarith_shim.z_eqb (md_ptr_size md) (expected_ptr_size cfg))
  then VErr (MachdepMismatch Zarith_shim.z_one)
  else if negb (eqb (md_big_endian md) (cc_big_endian cfg))
       then VErr (MachdepMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
       else if negb (eqb (md_char_signed md) (cc_char_signed cfg))
            then VErr (MachdepMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
            else if negb
                      ((&&)
                        (Zarith_shim.z_eqb (md_sizeof_short md)
                          (Zarith_shim.z_2p Zarith_shim.z_one))
                        (Zarith_shim.z_eqb (md_alignof_short md)
                          (Zarith_shim.z_2p Zarith_shim.z_one)))
                 then VErr (MachdepMismatch (Zarith_shim.z_2p
                        (Zarith_shim.z_2p Zarith_shim.z_one)))
                 else if negb
                           ((&&)
                             (Zarith_shim.z_eqb (md_sizeof_int md)
                               (Zarith_shim.z_2p (Zarith_shim.z_2p
                               Zarith_shim.z_one)))
                             (Zarith_shim.z_eqb (md_alignof_int md)
                               (Zarith_shim.z_2p (Zarith_shim.z_2p
                               Zarith_shim.z_one))))
                      then VErr (MachdepMismatch (Zarith_shim.z_2p1
                             (Zarith_shim.z_2p Zarith_shim.z_one)))
                      else if negb
                                ((&&)
                                  (Zarith_shim.z_eqb (md_sizeof_long md)
                                    (expected_ptr_size cfg))
                                  (Zarith_shim.z_eqb (md_alignof_long md)
                                    (expected_ptr_size cfg)))
                           then VErr (MachdepMismatch (Zarith_shim.z_2p
                                  (Zarith_shim.z_2p1 Zarith_shim.z_one)))
                           else if negb
                                     ((&&)
                                       (Zarith_shim.z_eqb
                                         (md_sizeof_longlong md)
                                         (Zarith_shim.z_2p (Zarith_shim.z_2p
                                         (Zarith_shim.z_2p
                                         Zarith_shim.z_one))))
                                       (Zarith_shim.z_eqb
                                         (md_alignof_longlong md)
                                         (cc_align_int64 cfg)))
                                then VErr (MachdepMismatch (Zarith_shim.z_2p1
                                       (Zarith_shim.z_2p1 Zarith_shim.z_one)))
                                else if negb
                                          ((&&)
                                            (Zarith_shim.z_eqb
                                              (md_sizeof_float md)
                                              (Zarith_shim.z_2p
                                              (Zarith_shim.z_2p
                                              Zarith_shim.z_one)))
                                            (Zarith_shim.z_eqb
                                              (md_alignof_float md)
                                              (Zarith_shim.z_2p
                                              (Zarith_shim.z_2p
                                              Zarith_shim.z_one))))
                                     then VErr (MachdepMismatch
                                            (Zarith_shim.z_2p
                                            (Zarith_shim.z_2p
                                            (Zarith_shim.z_2p
                                            Zarith_shim.z_one))))
                                     else if negb
                                               ((&&)
                                                 (Zarith_shim.z_eqb
                                                   (md_sizeof_double md)
                                                   (Zarith_shim.z_2p
                                                   (Zarith_shim.z_2p
                                                   (Zarith_shim.z_2p
                                                   Zarith_shim.z_one))))
                                                 (Zarith_shim.z_eqb
                                                   (md_alignof_double md)
                                                   (cc_align_float64 cfg)))
                                          then VErr (MachdepMismatch
                                                 (Zarith_shim.z_2p1
                                                 (Zarith_shim.z_2p
                                                 (Zarith_shim.z_2p
                                                 Zarith_shim.z_one))))
                                          else if negb
                                                    (Zarith_shim.z_eqb
                                                      (md_alignof_ptr md)
                                                      (expected_ptr_size cfg))
                                               then VErr (MachdepMismatch
                                                      (Zarith_shim.z_2p
                                                      (Zarith_shim.z_2p1
                                                      (Zarith_shim.z_2p
                                                      Zarith_shim.z_one))))
                                               else VOk ()

(** val lookup_comp : comp_desc list -> Zarith_shim.z -> comp_desc option **)

let rec lookup_comp ce cid =
  match ce with
  | [] -> None
  | c :: tl ->
    if Zarith_shim.z_eqb (cd_id c) cid then Some c else lookup_comp tl cid

(** val cil_sizeof_type :
    cil_machdep -> comp_desc list -> btype -> Zarith_shim.z **)

let rec cil_sizeof_type md ce = function
| BTint (sz, _, _) ->
  (match sz with
   | BI16 -> md_sizeof_short md
   | BI32 -> md_sizeof_int md
   | _ -> Zarith_shim.z_one)
| BTlong (_, _) -> md_sizeof_longlong md
| BTfloat (fsz, _) ->
  (match fsz with
   | BF32 -> md_sizeof_float md
   | BF64 -> md_sizeof_double md)
| BTpointer (_, _) -> md_ptr_size md
| BTarray (elem, n0, _) ->
  Zarith_shim.z_mul (cil_sizeof_type md ce elem)
    (Zarith_shim.z_max Zarith_shim.z_zero n0)
| BTstruct (cid, _) ->
  (match lookup_comp ce cid with
   | Some c -> cd_sizeof c
   | None -> Zarith_shim.z_zero)
| BTunion (cid, _) ->
  (match lookup_comp ce cid with
   | Some c -> cd_sizeof c
   | None -> Zarith_shim.z_zero)
| _ -> Zarith_shim.z_one

(** val cil_alignof_type :
    cil_machdep -> comp_desc list -> btype -> Zarith_shim.z **)

let rec cil_alignof_type md ce = function
| BTint (sz, _, _) ->
  (match sz with
   | BI16 -> md_alignof_short md
   | BI32 -> md_alignof_int md
   | _ -> Zarith_shim.z_one)
| BTlong (_, _) -> md_alignof_longlong md
| BTfloat (fsz, _) ->
  (match fsz with
   | BF32 -> md_alignof_float md
   | BF64 -> md_alignof_double md)
| BTpointer (_, _) -> md_alignof_ptr md
| BTarray (elem, _, _) -> cil_alignof_type md ce elem
| BTstruct (cid, _) ->
  (match lookup_comp ce cid with
   | Some c -> cd_alignof c
   | None -> Zarith_shim.z_one)
| BTunion (cid, _) ->
  (match lookup_comp ce cid with
   | Some c -> cd_alignof c
   | None -> Zarith_shim.z_one)
| _ -> Zarith_shim.z_one

(** val check_fields_pair :
    field_desc list -> field_desc list -> unit validation_result **)

let rec check_fields_pair fs1 fs2 =
  match fs1 with
  | [] ->
    (match fs2 with
     | [] -> VOk ()
     | _ :: _ ->
       VErr (MachdepMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         (Zarith_shim.z_2p1 (Zarith_shim.z_2p Zarith_shim.z_one))))))
  | f1 :: t1 ->
    (match fs2 with
     | [] ->
       VErr (MachdepMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         (Zarith_shim.z_2p1 (Zarith_shim.z_2p Zarith_shim.z_one)))))
     | f2 :: t2 ->
       if (||) (fd_is_bitfield f1) (fd_is_bitfield f2)
       then VErr (BitfieldUnsupported (fd_id f1))
       else if negb (Zarith_shim.z_eqb (fd_id f1) (fd_id f2))
            then VErr (MachdepMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p
                   (Zarith_shim.z_2p1 (Zarith_shim.z_2p Zarith_shim.z_one)))))
            else if negb (Zarith_shim.z_eqb (fd_offset f1) (fd_offset f2))
                 then VErr (MachdepMismatch (Zarith_shim.z_2p
                        (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
                        (Zarith_shim.z_2p Zarith_shim.z_one)))))
                 else if negb (btype_eqb (fd_type f1) (fd_type f2))
                      then if btype_eqb (btype_strip_volatile (fd_type f1))
                                (btype_strip_volatile (fd_type f2))
                           then VErr (VolatileMismatch (fd_id f1))
                           else VErr (TypeOrSignednessMismatch (fd_id f1))
                      else check_fields_pair t1 t2)

(** val check_composite_pair :
    comp_desc -> comp_desc -> unit validation_result **)

let check_composite_pair c1 c2 =
  if (||) (cd_packed c1) (cd_packed c2)
  then VErr (BitfieldUnsupported (cd_id c1))
  else if negb (Zarith_shim.z_eqb (cd_id c1) (cd_id c2))
       then VErr (MachdepMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
              (Zarith_shim.z_2p (Zarith_shim.z_2p1 Zarith_shim.z_one)))))
       else if negb (eqb (cd_is_struct c1) (cd_is_struct c2))
            then VErr (MachdepMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p
                   (Zarith_shim.z_2p (Zarith_shim.z_2p1 Zarith_shim.z_one)))))
            else if negb (Zarith_shim.z_eqb (cd_sizeof c1) (cd_sizeof c2))
                 then VErr (MachdepMismatch (Zarith_shim.z_2p
                        (Zarith_shim.z_2p1 (Zarith_shim.z_2p
                        (Zarith_shim.z_2p1 Zarith_shim.z_one)))))
                 else if negb
                           (Zarith_shim.z_eqb (cd_alignof c1) (cd_alignof c2))
                      then VErr (MachdepMismatch (Zarith_shim.z_2p1
                             (Zarith_shim.z_2p1 (Zarith_shim.z_2p
                             (Zarith_shim.z_2p1 Zarith_shim.z_one)))))
                      else check_fields_pair (cd_fields c1) (cd_fields c2)

(** val check_composite_env_list :
    comp_desc list -> comp_desc list -> unit validation_result **)

let rec check_composite_env_list ce1 ce2 =
  match ce1 with
  | [] ->
    (match ce2 with
     | [] -> VOk ()
     | _ :: _ ->
       VErr (MachdepMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 Zarith_shim.z_one))))))
  | c1 :: t1 ->
    (match ce2 with
     | [] ->
       VErr (MachdepMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 Zarith_shim.z_one)))))
     | c2 :: t2 ->
       vbind __ __ (check_composite_pair c1 c2) (fun _ ->
         check_composite_env_list t1 t2))

type temp_map = (Zarith_shim.z * Zarith_shim.z) list

(** val tm_lookup_cil : temp_map -> Zarith_shim.z -> Zarith_shim.z option **)

let rec tm_lookup_cil tm cid =
  match tm with
  | [] -> None
  | p :: tl ->
    let (c, k) = p in
    if Zarith_shim.z_eqb c cid then Some k else tm_lookup_cil tl cid

(** val tm_lookup_clight :
    temp_map -> Zarith_shim.z -> Zarith_shim.z option **)

let rec tm_lookup_clight tm kid =
  match tm with
  | [] -> None
  | p :: tl ->
    let (c, k) = p in
    if Zarith_shim.z_eqb k kid then Some c else tm_lookup_clight tl kid

(** val tm_match : temp_map -> Zarith_shim.z -> Zarith_shim.z -> bool **)

let tm_match tm cid kid =
  match tm_lookup_cil tm cid with
  | Some k' ->
    (match tm_lookup_clight tm kid with
     | Some c' -> (&&) (Zarith_shim.z_eqb k' kid) (Zarith_shim.z_eqb c' cid)
     | None -> false)
  | None -> false

(** val tm_clight_free : temp_map -> Zarith_shim.z -> bool **)

let tm_clight_free tm kid =
  match tm_lookup_clight tm kid with
  | Some _ -> false
  | None -> true

(** val tm_bind :
    temp_map -> Zarith_shim.z -> Zarith_shim.z -> temp_map validation_result **)

let tm_bind tm cid kid =
  if negb
       ((&&) (Zarith_shim.z_gtb cid Zarith_shim.z_zero)
         (Zarith_shim.z_gtb kid Zarith_shim.z_zero))
  then VErr (ControlFlowMismatch Zarith_shim.z_one)
  else (match tm_lookup_cil tm cid with
        | Some k' ->
          (match tm_lookup_clight tm kid with
           | Some c' ->
             if (&&) (Zarith_shim.z_eqb k' kid) (Zarith_shim.z_eqb c' cid)
             then VOk tm
             else VErr (ControlFlowMismatch (Zarith_shim.z_2p
                    Zarith_shim.z_one))
           | None ->
             VErr (ControlFlowMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one)))
        | None ->
          (match tm_lookup_clight tm kid with
           | Some _ ->
             VErr (ControlFlowMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
           | None -> VOk ((cid, kid) :: tm)))

(** val expr_has_clight_temp : Zarith_shim.z -> clight_expr -> bool **)

let rec expr_has_clight_temp kid = function
| KETemp (t, _) ->
  (||) (Zarith_shim.z_eqb t kid) (Zarith_shim.z_leb t Zarith_shim.z_zero)
| KEDeref (a, _) -> expr_has_clight_temp kid a
| KEAddrof (a, _) -> expr_has_clight_temp kid a
| KEUnop (_, a, _) -> expr_has_clight_temp kid a
| KEBinop (_, a, b, _) ->
  (||) (expr_has_clight_temp kid a) (expr_has_clight_temp kid b)
| KECast (a, _) -> expr_has_clight_temp kid a
| KEField (a, _, _) -> expr_has_clight_temp kid a
| _ -> false

(** val inline_clight_temp :
    Zarith_shim.z -> clight_expr -> clight_expr -> clight_expr **)

let rec inline_clight_temp kid sub0 e = match e with
| KETemp (t, ty) ->
  if (&&) (Zarith_shim.z_eqb t kid) (btype_eqb ty (clight_typeof sub0))
  then sub0
  else e
| KEDeref (a, ty) -> KEDeref ((inline_clight_temp kid sub0 a), ty)
| KEAddrof (a, ty) -> KEAddrof (a, ty)
| KEUnop (op, a, ty) -> KEUnop (op, (inline_clight_temp kid sub0 a), ty)
| KEBinop (op, a, b, ty) ->
  KEBinop (op, (inline_clight_temp kid sub0 a),
    (inline_clight_temp kid sub0 b), ty)
| KECast (a, ty) -> KECast ((inline_clight_temp kid sub0 a), ty)
| KEField (a, fid, ty) -> KEField ((inline_clight_temp kid sub0 a), fid, ty)
| _ -> e

(** val validate_type : btype -> btype -> unit validation_result **)

let validate_type t1 t2 =
  if btype_eqb t1 t2
  then VOk ()
  else if btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2)
       then VErr (VolatileMismatch Zarith_shim.z_one)
       else VErr (TypeOrSignednessMismatch Zarith_shim.z_one)

(** val validate_cast_type : btype -> btype -> unit validation_result **)

let validate_cast_type t1 t2 =
  if btype_eqb t1 t2
  then VOk ()
  else if btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2)
       then VErr (VolatileMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
       else VErr (ImplicitCastMismatch Zarith_shim.z_one)

(** val validate_expr :
    temp_map -> cil_expr -> clight_expr -> unit validation_result **)

let rec validate_expr tm ce ke =
  match ce with
  | CEConstInt (v1, t1) ->
    (match ke with
     | KEConstInt (v2, t2) ->
       vbind __ __ (validate_type t1 t2) (fun _ ->
         if Zarith_shim.z_eqb v1 v2
         then VOk ()
         else VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p
                Zarith_shim.z_one)))
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CEConstLong (v1, t1) ->
    (match ke with
     | KEConstLong (v2, t2) ->
       vbind __ __ (validate_type t1 t2) (fun _ ->
         if Zarith_shim.z_eqb v1 v2
         then VOk ()
         else VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p1
                Zarith_shim.z_one)))
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CEConstFloat32 (b1, t1) ->
    (match ke with
     | KEConstFloat32 (b2, t2) ->
       vbind __ __ (validate_type t1 t2) (fun _ ->
         if Zarith_shim.z_eqb b1 b2
         then VOk ()
         else VErr (FloatLiteralMismatch Zarith_shim.z_one))
     | _ -> VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one)))
  | CEConstFloat64 (b1, t1) ->
    (match ke with
     | KEConstFloat64 (b2, t2) ->
       vbind __ __ (validate_type t1 t2) (fun _ ->
         if Zarith_shim.z_eqb b1 b2
         then VOk ()
         else VErr (FloatLiteralMismatch (Zarith_shim.z_2p Zarith_shim.z_one)))
     | _ -> VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one)))
  | CEVar (id1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEVar (id2, t2) ->
       if negb
            ((&&) (Zarith_shim.z_gtb id1 Zarith_shim.z_zero)
              (Zarith_shim.z_eqb id1 id2))
       then VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
              Zarith_shim.z_one)))
       else validate_type t1 t2
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CETemp (cid, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KETemp (kid, t2) ->
       if negb (tm_match tm cid kid)
       then VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
              Zarith_shim.z_one)))
       else validate_type t1 t2
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CEDeref (e1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEDeref (e2, t2) ->
       vbind __ __ (validate_type t1 t2) (fun _ -> validate_expr tm e1 e2)
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CEAddrof (e1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEAddrof (e2, t2) ->
       vbind __ __ (validate_type t1 t2) (fun _ -> validate_expr tm e1 e2)
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CEUnop (op1, e1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEUnop (op2, e2, t2) ->
       if negb (bunop_eqb op1 op2)
       then VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p1
              (Zarith_shim.z_2p Zarith_shim.z_one)))
       else vbind __ __ (validate_type t1 t2) (fun _ ->
              validate_expr tm e1 e2)
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CEBinop (op1, a1, b1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEBinop (op2, a2, b2, t2) ->
       if negb (bbinop_eqb op1 op2)
       then VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p
              (Zarith_shim.z_2p1 Zarith_shim.z_one)))
       else vbind __ __ (validate_type t1 t2) (fun _ ->
              vbind __ __ (validate_expr tm a1 a2) (fun _ ->
                validate_expr tm b1 b2))
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CECast (e1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KECast (e2, t2) ->
       vbind __ __ (validate_cast_type t1 t2) (fun _ ->
         validate_expr tm e1 e2)
     | _ -> VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one)))
  | CEField (e1, f1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | KEField (e2, f2, t2) ->
       if negb
            ((&&) (Zarith_shim.z_gtb f1 Zarith_shim.z_zero)
              (Zarith_shim.z_eqb f1 f2))
       then VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p1
              (Zarith_shim.z_2p1 Zarith_shim.z_one)))
       else vbind __ __ (validate_type t1 t2) (fun _ ->
              validate_expr tm e1 e2)
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CESizeof (a1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | KESizeof (a2, t2) ->
       vbind __ __ (validate_type a1 a2) (fun _ -> validate_type t1 t2)
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CEAlignof (a1, t1) ->
    (match ke with
     | KEConstFloat32 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KEConstFloat64 (_, _) ->
       VErr (FloatLiteralMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
     | KECast (_, _) ->
       VErr (ImplicitCastMismatch (Zarith_shim.z_2p Zarith_shim.z_one))
     | KEAlignof (a2, t2) ->
       vbind __ __ (validate_type a1 a2) (fun _ -> validate_type t1 t2)
     | _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CECond (_, _, _, _) ->
    VErr (ImplicitCastMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
  | CEBitfield (_, fid, _) -> VErr (BitfieldUnsupported fid)
  | CESideEffectHazard (c, _) -> VErr (EvalOrderSideEffectHazard c)

(** val validate_expr_list :
    temp_map -> cil_expr list -> clight_expr list -> unit validation_result **)

let rec validate_expr_list tm ces kes =
  match ces with
  | [] ->
    (match kes with
     | [] -> VOk ()
     | _ :: _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | c :: ct ->
    (match kes with
     | [] ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p
         (Zarith_shim.z_2p Zarith_shim.z_one))))
     | k :: kt ->
       vbind __ __ (validate_expr tm c k) (fun _ ->
         validate_expr_list tm ct kt))

(** val validate_lval :
    temp_map -> cil_lval -> clight_expr -> unit validation_result **)

let validate_lval tm lv ke =
  match lv with
  | CLBitfield (_, fid, _) -> VErr (BitfieldUnsupported fid)
  | _ -> validate_expr tm (cil_lval_to_expr lv) ke

(** val norm_cil_stmt : cil_stmt -> cil_stmt **)

let rec norm_cil_stmt s = match s with
| CSSeq (s1, s2) ->
  let n1 = norm_cil_stmt s1 in
  let n2 = norm_cil_stmt s2 in
  (match n1 with
   | CSSkip -> n2
   | _ -> (match n2 with
           | CSSkip -> n1
           | _ -> CSSeq (n1, n2)))
| CSIf (c, t, f) -> CSIf (c, (norm_cil_stmt t), (norm_cil_stmt f))
| CSLoop (b, i) -> CSLoop ((norm_cil_stmt b), (norm_cil_stmt i))
| CSSwitch (c, cs) ->
  CSSwitch (c,
    (map __ __ (fun p -> ((fst __ __ p), (norm_cil_stmt (snd __ __ p)))) cs))
| _ -> s

(** val norm_clight_stmt : clight_stmt -> clight_stmt **)

let rec norm_clight_stmt s = match s with
| KSSeq (s1, s2) ->
  let n1 = norm_clight_stmt s1 in
  let n2 = norm_clight_stmt s2 in
  (match n1 with
   | KSSkip -> n2
   | _ -> (match n2 with
           | KSSkip -> n1
           | _ -> KSSeq (n1, n2)))
| KSIf (c, t, f) -> KSIf (c, (norm_clight_stmt t), (norm_clight_stmt f))
| KSLoop (b, i) -> KSLoop ((norm_clight_stmt b), (norm_clight_stmt i))
| KSSwitch (c, cs) ->
  KSSwitch (c,
    (map __ __ (fun p -> ((fst __ __ p), (norm_clight_stmt (snd __ __ p))))
      cs))
| _ -> s

(** val validate_stmt_core :
    temp_map -> cil_stmt -> clight_stmt -> temp_map validation_result **)

let rec validate_stmt_core tm cs ks =
  match cs with
  | CSSkip ->
    (match ks with
     | KSSkip -> VOk tm
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSAssign (lv, rhs) ->
    (match ks with
     | KSAssign (lhs', rhs') ->
       if (||) (btype_volatile (cil_lval_typeof lv))
            (btype_volatile (clight_typeof lhs'))
       then VErr (VolatileMismatch (Zarith_shim.z_2p1 Zarith_shim.z_one))
       else vbind __ __ (validate_lval tm lv lhs') (fun _ ->
              vbind __ __ (validate_expr tm rhs rhs') (fun _ -> VOk tm))
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         Zarith_shim.z_one)))
     | KSSeq (s1, s2) ->
       (match s1 with
        | KSSet (kid, sub0) ->
          (match s2 with
           | KSAssign (lhs', rhs') ->
             if (||) (btype_volatile (cil_lval_typeof lv))
                  (btype_volatile (clight_typeof lhs'))
             then VErr (VolatileMismatch (Zarith_shim.z_2p1
                    Zarith_shim.z_one))
             else if negb
                       ((&&)
                         ((&&)
                           ((&&) (Zarith_shim.z_gtb kid Zarith_shim.z_zero)
                             (tm_clight_free tm kid))
                           (negb (expr_has_clight_temp kid sub0)))
                         (negb (expr_has_clight_temp kid lhs')))
                  then VErr (ControlFlowMismatch (Zarith_shim.z_2p1
                         (Zarith_shim.z_2p Zarith_shim.z_one)))
                  else vbind __ __ (validate_lval tm lv lhs') (fun _ ->
                         vbind __ __
                           (validate_expr tm rhs
                             (inline_clight_temp kid sub0 rhs'))
                           (fun _ -> VOk tm))
           | _ ->
             VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
               (Zarith_shim.z_2p Zarith_shim.z_one)))))
        | _ ->
          VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
            (Zarith_shim.z_2p Zarith_shim.z_one)))))
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSSetTemp (cid, rhs) ->
    (match ks with
     | KSSet (kid, rhs') ->
       vbind __ __ (validate_expr tm rhs rhs') (fun _ -> tm_bind tm cid kid)
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSCall (ret1, fn1, args1) ->
    (match ks with
     | KSCall (ret2, fn2, args2) ->
       vbind __ __ (validate_expr tm fn1 fn2) (fun _ ->
         vbind __ __ (validate_expr_list tm args1 args2) (fun _ ->
           match ret1 with
           | Some cid ->
             (match ret2 with
              | Some kid -> tm_bind tm cid kid
              | None ->
                VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
                  Zarith_shim.z_one))))
           | None ->
             (match ret2 with
              | Some _ ->
                VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
                  Zarith_shim.z_one)))
              | None -> VOk tm)))
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSVolatileLoad (r1, a1, t1) ->
    (match ks with
     | KSVolatileLoad (r2, a2, t2) ->
       if negb (btype_eqb t1 t2)
       then VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p
              Zarith_shim.z_one)))
       else vbind __ __ (validate_expr tm a1 a2) (fun _ -> tm_bind tm r1 r2)
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one))))
  | CSVolatileStore (a1, v1, t1) ->
    (match ks with
     | KSAssign (_, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         Zarith_shim.z_one)))
     | KSVolatileStore (a2, v2, t2) ->
       if negb (btype_eqb t1 t2)
       then VErr (VolatileMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
              Zarith_shim.z_one)))
       else vbind __ __ (validate_expr tm a1 a2) (fun _ ->
              vbind __ __ (validate_expr tm v1 v2) (fun _ -> VOk tm))
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one))))
  | CSSeq (s1, s2) ->
    (match ks with
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSSeq (k1, k2) ->
       vbind __ __ (validate_stmt_core tm s1 k1) (fun tm1 ->
         validate_stmt_core tm1 s2 k2)
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSIf (c1, t1, f1) ->
    (match ks with
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSIf (c2, t2, f2) ->
       vbind __ __ (validate_expr tm c1 c2) (fun _ ->
         vbind __ __ (validate_stmt_core tm t1 t2) (fun _ ->
           vbind __ __ (validate_stmt_core tm f1 f2) (fun _ -> VOk tm)))
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSLoop (b1, i1) ->
    (match ks with
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSLoop (b2, i2) ->
       vbind __ __ (validate_stmt_core tm b1 b2) (fun _ ->
         vbind __ __ (validate_stmt_core tm i1 i2) (fun _ -> VOk tm))
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSSwitch (c1, cases1) ->
    (match ks with
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSSwitch (c2, cases2) ->
       vbind __ __ (validate_expr tm c1 c2) (fun _ ->
         let rec val_cases l1 l2 =
           match l1 with
           | [] ->
             (match l2 with
              | [] -> VOk tm
              | _ :: _ ->
                VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
                  (Zarith_shim.z_2p Zarith_shim.z_one)))))
           | y :: tl1 ->
             let (k1, b1) = y in
             (match l2 with
              | [] ->
                VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
                  (Zarith_shim.z_2p Zarith_shim.z_one))))
              | y0 :: tl2 ->
                let (k2, b2) = y0 in
                let key_ok =
                  match k1 with
                  | Some z1 ->
                    (match k2 with
                     | Some z2 -> Zarith_shim.z_eqb z1 z2
                     | None -> false)
                  | None -> (match k2 with
                             | Some _ -> false
                             | None -> true)
                in
                if negb key_ok
                then VErr (ControlFlowMismatch (Zarith_shim.z_2p1
                       (Zarith_shim.z_2p1 Zarith_shim.z_one)))
                else vbind __ __ (validate_stmt_core tm b1 b2) (fun _ ->
                       val_cases tl1 tl2))
         in val_cases cases1 cases2)
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSBreak ->
    (match ks with
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSBreak -> VOk tm
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSContinue ->
    (match ks with
     | KSVolatileLoad (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSVolatileStore (_, _, _) ->
       VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         Zarith_shim.z_one)))
     | KSContinue -> VOk tm
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | KSGoto l -> VErr (ControlFlowMismatch l)
     | _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | CSReturn e ->
    (match e with
     | Some e1 ->
       (match ks with
        | KSVolatileLoad (_, _, _) ->
          VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
            Zarith_shim.z_one)))
        | KSVolatileStore (_, _, _) ->
          VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
            Zarith_shim.z_one)))
        | KSSeq (s1, s2) ->
          (match s1 with
           | KSSet (kid, sub0) ->
             (match s2 with
              | KSReturn e0 ->
                (match e0 with
                 | Some e2 ->
                   if negb
                        ((&&)
                          ((&&) (Zarith_shim.z_gtb kid Zarith_shim.z_zero)
                            (tm_clight_free tm kid))
                          (negb (expr_has_clight_temp kid sub0)))
                   then VErr (ControlFlowMismatch (Zarith_shim.z_2p1
                          (Zarith_shim.z_2p (Zarith_shim.z_2p
                          Zarith_shim.z_one))))
                   else vbind __ __
                          (validate_expr tm e1
                            (inline_clight_temp kid sub0 e2))
                          (fun _ -> VOk tm)
                 | None ->
                   VErr (ControlFlowMismatch (Zarith_shim.z_2p
                     (Zarith_shim.z_2p1 (Zarith_shim.z_2p
                     Zarith_shim.z_one)))))
              | _ ->
                VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
                  (Zarith_shim.z_2p Zarith_shim.z_one)))))
           | _ ->
             VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
               (Zarith_shim.z_2p Zarith_shim.z_one)))))
        | KSReturn e0 ->
          (match e0 with
           | Some e2 -> vbind __ __ (validate_expr tm e1 e2) (fun _ -> VOk tm)
           | None ->
             VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
               (Zarith_shim.z_2p Zarith_shim.z_one)))))
        | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
        | KSGoto l -> VErr (ControlFlowMismatch l)
        | _ ->
          VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
            (Zarith_shim.z_2p Zarith_shim.z_one)))))
     | None ->
       (match ks with
        | KSVolatileLoad (_, _, _) ->
          VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
            Zarith_shim.z_one)))
        | KSVolatileStore (_, _, _) ->
          VErr (VolatileMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
            Zarith_shim.z_one)))
        | KSReturn e0 ->
          (match e0 with
           | Some _ ->
             VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
               (Zarith_shim.z_2p Zarith_shim.z_one))))
           | None -> VOk tm)
        | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
        | KSGoto l -> VErr (ControlFlowMismatch l)
        | _ ->
          VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p1
            (Zarith_shim.z_2p Zarith_shim.z_one))))))
  | CSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
  | CSGoto l ->
    (match ks with
     | KSAsm c -> VErr (UnsupportedAsmOrGnuExt c)
     | _ -> VErr (ControlFlowMismatch l))
  | CSGnuExt c ->
    (match ks with
     | KSAsm c0 -> VErr (UnsupportedAsmOrGnuExt c0)
     | _ -> VErr (UnsupportedAsmOrGnuExt c))

(** val validate_stmt :
    temp_map -> cil_stmt -> clight_stmt -> temp_map validation_result **)

let validate_stmt tm cs ks =
  validate_stmt_core tm (norm_cil_stmt cs) (norm_clight_stmt ks)

(** val validate_var_list :
    (Zarith_shim.z * btype) list -> (Zarith_shim.z * btype) list -> unit
    validation_result **)

let rec validate_var_list vs1 vs2 =
  match vs1 with
  | [] ->
    (match vs2 with
     | [] -> VOk ()
     | _ :: _ ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one)))))
  | p :: tl1 ->
    let (id1, t1) = p in
    (match vs2 with
     | [] ->
       VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one))))
     | p0 :: tl2 ->
       let (id2, t2) = p0 in
       if negb
            ((&&) (Zarith_shim.z_gtb id1 Zarith_shim.z_zero)
              (Zarith_shim.z_eqb id1 id2))
       then VErr (TypeOrSignednessMismatch (Zarith_shim.z_2p
              (Zarith_shim.z_2p1 (Zarith_shim.z_2p Zarith_shim.z_one))))
       else vbind __ __ (validate_type t1 t2) (fun _ ->
              validate_var_list tl1 tl2))

(** val validate_global :
    global_var_desc -> global_var_desc -> unit validation_result **)

let validate_global g1 g2 =
  if negb
       ((&&) (Zarith_shim.z_gtb (gv_id g1) Zarith_shim.z_zero)
         (Zarith_shim.z_eqb (gv_id g1) (gv_id g2)))
  then VErr (GlobalInitMismatch Zarith_shim.z_one)
  else if negb (eqb (gv_volatile g1) (gv_volatile g2))
       then VErr (VolatileMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
              (Zarith_shim.z_2p Zarith_shim.z_one))))
       else if negb (eqb (gv_readonly g1) (gv_readonly g2))
            then VErr (GlobalInitMismatch (Zarith_shim.z_2p
                   Zarith_shim.z_one))
            else vbind __ __ (validate_type (gv_type g1) (gv_type g2))
                   (fun _ ->
                   if init_list_eqb (gv_init g1) (gv_init g2)
                   then VOk ()
                   else VErr (GlobalInitMismatch (Zarith_shim.z_2p1
                          Zarith_shim.z_one)))

(** val validate_globals :
    global_var_desc list -> global_var_desc list -> unit validation_result **)

let rec validate_globals gs1 gs2 =
  match gs1 with
  | [] ->
    (match gs2 with
     | [] -> VOk ()
     | _ :: _ ->
       VErr (GlobalInitMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         Zarith_shim.z_one))))
  | g1 :: tl1 ->
    (match gs2 with
     | [] ->
       VErr (GlobalInitMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         Zarith_shim.z_one)))
     | g2 :: tl2 ->
       vbind __ __ (validate_global g1 g2) (fun _ -> validate_globals tl1 tl2))

(** val validate_function :
    cil_function -> clight_function -> unit validation_result **)

let validate_function cf kf =
  if negb
       ((&&) (Zarith_shim.z_gtb (cf_id cf) Zarith_shim.z_zero)
         (Zarith_shim.z_eqb (cf_id cf) (kf_id kf)))
  then VErr (ControlFlowMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
         (Zarith_shim.z_2p Zarith_shim.z_one))))
  else vbind __ __ (validate_type (cf_return cf) (kf_return kf)) (fun _ ->
         vbind __ __ (validate_var_list (cf_params cf) (kf_params kf))
           (fun _ ->
           vbind __ __ (validate_var_list (cf_vars cf) (kf_vars kf)) (fun _ ->
             vbind __ __ (validate_stmt [] (cf_body cf) (kf_body kf))
               (fun _ -> VOk ()))))

(** val validate_functions :
    cil_function list -> clight_function list -> unit validation_result **)

let rec validate_functions fs1 fs2 =
  match fs1 with
  | [] ->
    (match fs2 with
     | [] -> VOk ()
     | _ :: _ ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p1 Zarith_shim.z_one)))))
  | f1 :: tl1 ->
    (match fs2 with
     | [] ->
       VErr (ControlFlowMismatch (Zarith_shim.z_2p (Zarith_shim.z_2p
         (Zarith_shim.z_2p1 Zarith_shim.z_one))))
     | f2 :: tl2 ->
       vbind __ __ (validate_function f1 f2) (fun _ ->
         validate_functions tl1 tl2))

(** val validate_program :
    cil_program -> clight_program -> unit validation_result **)

let validate_program cp kp =
  vbind __ __ (check_machdep (cp_machdep cp) (kp_target kp)) (fun _ ->
    vbind __ __
      (check_composite_env_list (cp_composites cp) (kp_composites kp))
      (fun _ ->
      vbind __ __ (validate_globals (cp_globals cp) (kp_globals kp)) (fun _ ->
        vbind __ __ (validate_functions (cp_functions cp) (kp_functions kp))
          (fun _ ->
          if (&&) (Zarith_shim.z_gtb (cp_main cp) Zarith_shim.z_zero)
               (Zarith_shim.z_eqb (cp_main cp) (kp_main kp))
          then VOk ()
          else VErr (ControlFlowMismatch (Zarith_shim.z_2p1 (Zarith_shim.z_2p
                 (Zarith_shim.z_2p1 Zarith_shim.z_one))))))))

(** val i32_min : Zarith_shim.z **)

let i32_min =
  Zarith_shim.z_opp (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
    Zarith_shim.z_one)))))))))))))))))))))))))))))))

(** val i32_max : Zarith_shim.z **)

let i32_max =
  (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
    Zarith_shim.z_one))))))))))))))))))))))))))))))

type abs_val =
| AVBot
| AVInt of Zarith_shim.z * Zarith_shim.z
| AVPtr of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| AVTop

type abs_env = (Zarith_shim.z * abs_val) list

(** val ae_get : abs_env -> Zarith_shim.z -> abs_val **)

let rec ae_get ae id =
  match ae with
  | [] -> AVTop
  | p :: tl ->
    let (k, v) = p in if Zarith_shim.z_eqb k id then v else ae_get tl id

(** val ae_set : abs_env -> Zarith_shim.z -> abs_val -> abs_env **)

let ae_set ae id v =
  (id, v) :: ae

(** val av_le : abs_val -> abs_val -> bool **)

let av_le v1 v2 =
  match v1 with
  | AVBot -> true
  | AVInt (l1, h1) ->
    (match v2 with
     | AVInt (l2, h2) ->
       (&&) ((&&) (Zarith_shim.z_leb l1 h1) (Zarith_shim.z_leb l2 l1))
         (Zarith_shim.z_leb h1 h2)
     | AVTop -> true
     | _ -> false)
  | AVPtr (b1, l1, h1, s1) ->
    (match v2 with
     | AVPtr (b2, l2, h2, s2) ->
       (&&)
         ((&&)
           ((&&) ((&&) (Zarith_shim.z_eqb b1 b2) (Zarith_shim.z_eqb s1 s2))
             (Zarith_shim.z_leb l1 h1))
           (Zarith_shim.z_leb l2 l1))
         (Zarith_shim.z_leb h1 h2)
     | AVTop -> true
     | _ -> false)
  | AVTop -> (match v2 with
              | AVTop -> true
              | _ -> false)

(** val ae_le : abs_env -> abs_env -> bool **)

let rec ae_le ae1 = function
| [] -> true
| p :: tl -> let (k, v2) = p in (&&) (av_le (ae_get ae1 k) v2) (ae_le ae1 tl)

(** val av_is_i32_safe : abs_val -> bool **)

let av_is_i32_safe = function
| AVBot -> true
| AVInt (lo, hi) ->
  (&&) ((&&) (Zarith_shim.z_leb lo hi) (Zarith_shim.z_leb i32_min lo))
    (Zarith_shim.z_leb hi i32_max)
| _ -> false

(** val abs_eval_binop_itv :
    bbinop -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z
    -> abs_val **)

let abs_eval_binop_itv op l1 h1 l2 h2 =
  match op with
  | BAdd -> AVInt ((Zarith_shim.z_add l1 l2), (Zarith_shim.z_add h1 h2))
  | BSub -> AVInt ((Zarith_shim.z_sub l1 h2), (Zarith_shim.z_sub h1 l2))
  | BMul ->
    let p1 = Zarith_shim.z_mul l1 l2 in
    let p2 = Zarith_shim.z_mul l1 h2 in
    let p3 = Zarith_shim.z_mul h1 l2 in
    let p4 = Zarith_shim.z_mul h1 h2 in
    AVInt
    ((Zarith_shim.z_min (Zarith_shim.z_min p1 p2) (Zarith_shim.z_min p3 p4)),
    (Zarith_shim.z_max (Zarith_shim.z_max p1 p2) (Zarith_shim.z_max p3 p4)))
  | BDiv ->
    if Zarith_shim.z_ltb Zarith_shim.z_zero l2
    then AVInt
           ((Zarith_shim.z_min (Zarith_shim.z_quot l1 l2)
              (Zarith_shim.z_quot l1 h2)),
           (Zarith_shim.z_max (Zarith_shim.z_quot h1 l2)
             (Zarith_shim.z_quot h1 h2)))
    else AVTop
  | BMod ->
    if Zarith_shim.z_ltb Zarith_shim.z_zero l2
    then AVInt ((Zarith_shim.z_opp (Zarith_shim.z_sub h2 Zarith_shim.z_one)),
           (Zarith_shim.z_sub h2 Zarith_shim.z_one))
    else AVTop
  | BAnd ->
    if (&&) (Zarith_shim.z_leb Zarith_shim.z_zero l1)
         (Zarith_shim.z_leb Zarith_shim.z_zero l2)
    then AVInt (Zarith_shim.z_zero, (Zarith_shim.z_min h1 h2))
    else AVTop
  | BOr ->
    if (&&) (Zarith_shim.z_leb Zarith_shim.z_zero l1)
         (Zarith_shim.z_leb Zarith_shim.z_zero l2)
    then AVInt (Zarith_shim.z_zero,
           (Zarith_shim.z_add
             (Zarith_shim.z_mul (Zarith_shim.z_max h1 h2) (Zarith_shim.z_2p
               Zarith_shim.z_one))
             Zarith_shim.z_one))
    else AVTop
  | BXor ->
    if (&&) (Zarith_shim.z_leb Zarith_shim.z_zero l1)
         (Zarith_shim.z_leb Zarith_shim.z_zero l2)
    then AVInt (Zarith_shim.z_zero,
           (Zarith_shim.z_add
             (Zarith_shim.z_mul (Zarith_shim.z_max h1 h2) (Zarith_shim.z_2p
               Zarith_shim.z_one))
             Zarith_shim.z_one))
    else AVTop
  | BShl ->
    if (&&)
         ((&&) (Zarith_shim.z_leb Zarith_shim.z_zero l1)
           (Zarith_shim.z_leb Zarith_shim.z_zero l2))
         (Zarith_shim.z_ltb h2 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
           (Zarith_shim.z_2p1 (Zarith_shim.z_2p1 Zarith_shim.z_one)))))
    then AVInt ((Zarith_shim.z_shiftl l1 l2), (Zarith_shim.z_shiftl h1 h2))
    else AVTop
  | BShr ->
    if (&&)
         ((&&) (Zarith_shim.z_leb Zarith_shim.z_zero l1)
           (Zarith_shim.z_leb Zarith_shim.z_zero l2))
         (Zarith_shim.z_ltb h2 (Zarith_shim.z_2p (Zarith_shim.z_2p
           (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
           Zarith_shim.z_one))))))
    then AVInt ((Zarith_shim.z_shiftr l1 h2), (Zarith_shim.z_shiftr h1 l2))
    else AVTop
  | _ -> AVInt (Zarith_shim.z_zero, Zarith_shim.z_one)

(** val abs_eval_binop : bbinop -> abs_val -> abs_val -> abs_val **)

let abs_eval_binop op v1 v2 =
  match v1 with
  | AVBot -> AVBot
  | AVInt (l1, h1) ->
    (match v2 with
     | AVBot -> AVBot
     | AVInt (l2, h2) ->
       if (&&) (Zarith_shim.z_leb l1 h1) (Zarith_shim.z_leb l2 h2)
       then abs_eval_binop_itv op l1 h1 l2 h2
       else AVTop
     | _ -> AVTop)
  | AVPtr (b, ol, oh, sz) ->
    (match v2 with
     | AVBot -> AVBot
     | AVInt (l2, h2) ->
       (match op with
        | BAdd ->
          if (&&) (Zarith_shim.z_leb ol oh) (Zarith_shim.z_leb l2 h2)
          then AVPtr (b, (Zarith_shim.z_add ol l2), (Zarith_shim.z_add oh h2),
                 sz)
          else AVTop
        | BSub ->
          if (&&) (Zarith_shim.z_leb ol oh) (Zarith_shim.z_leb l2 h2)
          then AVPtr (b, (Zarith_shim.z_sub ol h2), (Zarith_shim.z_sub oh l2),
                 sz)
          else AVTop
        | _ -> AVTop)
     | _ -> AVTop)
  | AVTop -> (match v2 with
              | AVBot -> AVBot
              | _ -> AVTop)

(** val abs_eval_expr : abs_env -> clight_expr -> abs_val **)

let rec abs_eval_expr ae = function
| KEConstInt (v, ty) ->
  (match ty with
   | BTint (sz, sg, _) ->
     (match sz with
      | BI32 ->
        (match sg with
         | BSigned ->
           if (&&) (Zarith_shim.z_leb i32_min v) (Zarith_shim.z_leb v i32_max)
           then AVInt (v, v)
           else AVTop
         | BUnsigned -> AVTop)
      | _ -> AVTop)
   | _ -> AVTop)
| KETemp (tid, ty) ->
  (match ty with
   | BTint (sz, sg, _) ->
     (match sz with
      | BI32 ->
        (match sg with
         | BSigned ->
           if Zarith_shim.z_gtb tid Zarith_shim.z_zero
           then ae_get ae tid
           else AVTop
         | BUnsigned -> AVTop)
      | _ -> AVTop)
   | BTpointer (_, _) ->
     if Zarith_shim.z_gtb tid Zarith_shim.z_zero then ae_get ae tid else AVTop
   | _ -> AVTop)
| KEUnop (op, a, ty) ->
  (match op with
   | BNeg ->
     (match ty with
      | BTint (sz, sg, _) ->
        (match sz with
         | BI32 ->
           (match sg with
            | BSigned ->
              (match abs_eval_expr ae a with
               | AVBot -> AVBot
               | AVInt (lo, hi) ->
                 if Zarith_shim.z_leb lo hi
                 then AVInt ((Zarith_shim.z_opp hi), (Zarith_shim.z_opp lo))
                 else AVTop
               | _ -> AVTop)
            | BUnsigned -> AVTop)
         | _ -> AVTop)
      | _ -> AVTop)
   | _ -> AVTop)
| KEBinop (op, a, b, ty) ->
  (match ty with
   | BTint (sz, sg, _) ->
     (match sz with
      | BI32 ->
        (match sg with
         | BSigned ->
           abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
         | BUnsigned -> AVTop)
      | _ -> AVTop)
   | BTpointer (_, _) ->
     abs_eval_binop op (abs_eval_expr ae a) (abs_eval_expr ae b)
   | _ -> AVTop)
| _ -> AVTop

(** val abs_binop_ub_free : bbinop -> abs_val -> abs_val -> bool **)

let abs_binop_ub_free op v1 v2 =
  match v1 with
  | AVBot -> true
  | AVInt (l1, h1) ->
    (match v2 with
     | AVBot -> true
     | AVInt (l2, h2) ->
       if negb
            ((&&)
              ((&&)
                ((&&)
                  ((&&)
                    ((&&) (Zarith_shim.z_leb l1 h1) (Zarith_shim.z_leb l2 h2))
                    (Zarith_shim.z_leb i32_min l1))
                  (Zarith_shim.z_leb h1 i32_max))
                (Zarith_shim.z_leb i32_min l2))
              (Zarith_shim.z_leb h2 i32_max))
       then false
       else (match op with
             | BAdd ->
               (&&) (Zarith_shim.z_leb i32_min (Zarith_shim.z_add l1 l2))
                 (Zarith_shim.z_leb (Zarith_shim.z_add h1 h2) i32_max)
             | BSub ->
               (&&) (Zarith_shim.z_leb i32_min (Zarith_shim.z_sub l1 h2))
                 (Zarith_shim.z_leb (Zarith_shim.z_sub h1 l2) i32_max)
             | BMul ->
               let res = abs_eval_binop_itv BMul l1 h1 l2 h2 in
               av_is_i32_safe res
             | BDiv ->
               (&&)
                 ((||) (Zarith_shim.z_ltb Zarith_shim.z_zero l2)
                   (Zarith_shim.z_ltb h2 Zarith_shim.z_zero))
                 (negb
                   ((&&)
                     ((&&) (Zarith_shim.z_leb l1 i32_min)
                       (Zarith_shim.z_leb (Zarith_shim.z_opp
                         Zarith_shim.z_one) h2))
                     (Zarith_shim.z_leb l2 (Zarith_shim.z_opp
                       Zarith_shim.z_one))))
             | BMod ->
               (&&)
                 ((||) (Zarith_shim.z_ltb Zarith_shim.z_zero l2)
                   (Zarith_shim.z_ltb h2 Zarith_shim.z_zero))
                 (negb
                   ((&&)
                     ((&&) (Zarith_shim.z_leb l1 i32_min)
                       (Zarith_shim.z_leb (Zarith_shim.z_opp
                         Zarith_shim.z_one) h2))
                     (Zarith_shim.z_leb l2 (Zarith_shim.z_opp
                       Zarith_shim.z_one))))
             | BShl ->
               (&&)
                 ((&&)
                   ((&&) (Zarith_shim.z_leb Zarith_shim.z_zero l1)
                     (Zarith_shim.z_leb Zarith_shim.z_zero l2))
                   (Zarith_shim.z_ltb h2 (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
                     (Zarith_shim.z_2p1 (Zarith_shim.z_2p1
                     Zarith_shim.z_one))))))
                 (Zarith_shim.z_leb (Zarith_shim.z_shiftl h1 h2) i32_max)
             | BShr ->
               (&&)
                 ((&&) (Zarith_shim.z_leb Zarith_shim.z_zero l1)
                   (Zarith_shim.z_leb Zarith_shim.z_zero l2))
                 (Zarith_shim.z_ltb h2 (Zarith_shim.z_2p (Zarith_shim.z_2p
                   (Zarith_shim.z_2p (Zarith_shim.z_2p (Zarith_shim.z_2p
                   Zarith_shim.z_one))))))
             | _ -> true)
     | _ -> false)
  | AVPtr (_, ol, oh, sz) ->
    (match v2 with
     | AVBot -> true
     | AVInt (l2, h2) ->
       (match op with
        | BAdd ->
          (&&)
            ((&&) ((&&) (Zarith_shim.z_leb ol oh) (Zarith_shim.z_leb l2 h2))
              (Zarith_shim.z_leb Zarith_shim.z_zero (Zarith_shim.z_add ol l2)))
            (Zarith_shim.z_leb (Zarith_shim.z_add oh h2) sz)
        | BSub ->
          (&&)
            ((&&) ((&&) (Zarith_shim.z_leb ol oh) (Zarith_shim.z_leb l2 h2))
              (Zarith_shim.z_leb Zarith_shim.z_zero (Zarith_shim.z_sub ol h2)))
            (Zarith_shim.z_leb (Zarith_shim.z_sub oh l2) sz)
        | _ -> false)
     | _ -> false)
  | AVTop -> (match v2 with
              | AVBot -> true
              | _ -> false)

(** val abs_ptr_deref_safe : abs_val -> Zarith_shim.z -> bool **)

let abs_ptr_deref_safe av elem_size =
  match av with
  | AVBot -> true
  | AVPtr (_, ol, oh, sz) ->
    (&&)
      ((&&)
        ((&&) (Zarith_shim.z_ltb Zarith_shim.z_zero elem_size)
          (Zarith_shim.z_leb Zarith_shim.z_zero ol))
        (Zarith_shim.z_leb ol oh))
      (Zarith_shim.z_leb (Zarith_shim.z_add oh elem_size) sz)
  | _ -> false

(** val abs_expr_ub_free : abs_env -> clight_expr -> bool **)

let rec abs_expr_ub_free ae = function
| KEConstInt (v, ty) ->
  (match ty with
   | BTint (sz, sg, vol) ->
     (match sz with
      | BI32 ->
        (match sg with
         | BSigned ->
           if vol
           then false
           else (&&) (Zarith_shim.z_leb i32_min v)
                  (Zarith_shim.z_leb v i32_max)
         | BUnsigned -> false)
      | _ -> false)
   | _ -> false)
| KETemp (tid, ty) ->
  (match ty with
   | BTint (sz, sg, vol) ->
     (match sz with
      | BI32 ->
        (match sg with
         | BSigned ->
           if vol
           then false
           else (&&) (Zarith_shim.z_gtb tid Zarith_shim.z_zero)
                  (av_is_i32_safe (ae_get ae tid))
         | BUnsigned -> false)
      | _ -> false)
   | BTpointer (_, vol) ->
     if vol
     then false
     else (&&) (Zarith_shim.z_gtb tid Zarith_shim.z_zero)
            (match ae_get ae tid with
             | AVBot -> true
             | AVPtr (_, _, _, _) -> true
             | _ -> false)
   | _ -> false)
| KEUnop (op, a, ty) ->
  (match op with
   | BNeg ->
     (match ty with
      | BTint (sz, sg, vol) ->
        (match sz with
         | BI32 ->
           (match sg with
            | BSigned ->
              if vol
              then false
              else (&&) (abs_expr_ub_free ae a)
                     (match abs_eval_expr ae a with
                      | AVBot -> true
                      | AVInt (lo, hi) ->
                        (&&)
                          ((&&) (Zarith_shim.z_leb lo hi)
                            (Zarith_shim.z_ltb i32_min lo))
                          (Zarith_shim.z_leb hi i32_max)
                      | _ -> false)
            | BUnsigned -> false)
         | _ -> false)
      | _ -> false)
   | _ -> false)
| KEBinop (op, a, b, ty) ->
  (match ty with
   | BTint (sz, sg, vol) ->
     (match sz with
      | BI32 ->
        (match sg with
         | BSigned ->
           if vol
           then false
           else (&&)
                  ((&&)
                    ((&&)
                      ((&&)
                        (btype_eqb (clight_typeof a) (BTint (BI32, BSigned,
                          false)))
                        (btype_eqb (clight_typeof b) (BTint (BI32, BSigned,
                          false))))
                      (abs_expr_ub_free ae a))
                    (abs_expr_ub_free ae b))
                  (abs_binop_ub_free op (abs_eval_expr ae a)
                    (abs_eval_expr ae b))
         | BUnsigned -> false)
      | _ -> false)
   | _ -> false)
| _ -> false

type cfg_instr =
| CISkip of Zarith_shim.z
| CISet of Zarith_shim.z * clight_expr * Zarith_shim.z
| CIBranchLt of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| CIBoundsCheck of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| CIReturn of clight_expr

type cfg_node =
| Mk_cfg_node of Zarith_shim.z * cfg_instr

(** val cn_pc : cfg_node -> Zarith_shim.z **)

let cn_pc = function
| Mk_cfg_node (cn_pc0, _) -> cn_pc0

(** val cn_instr : cfg_node -> cfg_instr **)

let cn_instr = function
| Mk_cfg_node (_, cn_instr0) -> cn_instr0

type cfg_func =
| Mk_cfg_func of Zarith_shim.z * abs_env * cfg_node list

(** val cg_entry : cfg_func -> Zarith_shim.z **)

let cg_entry = function
| Mk_cfg_func (cg_entry0, _, _) -> cg_entry0

(** val cg_entry_env : cfg_func -> abs_env **)

let cg_entry_env = function
| Mk_cfg_func (_, cg_entry_env0, _) -> cg_entry_env0

(** val cg_nodes : cfg_func -> cfg_node list **)

let cg_nodes = function
| Mk_cfg_func (_, _, cg_nodes0) -> cg_nodes0

type inv_map = (Zarith_shim.z * abs_env) list

(** val inv_lookup : inv_map -> Zarith_shim.z -> abs_env option **)

let rec inv_lookup inv pc =
  match inv with
  | [] -> None
  | p0 :: tl ->
    let (p, ae) = p0 in
    if Zarith_shim.z_eqb p pc then Some ae else inv_lookup tl pc

(** val refine_lt_true : abs_val -> Zarith_shim.z -> abs_val **)

let refine_lt_true v bound =
  match v with
  | AVBot -> AVBot
  | AVInt (lo, hi) ->
    let hi' = Zarith_shim.z_min hi (Zarith_shim.z_sub bound Zarith_shim.z_one)
    in
    if Zarith_shim.z_leb lo hi' then AVInt (lo, hi') else AVBot
  | _ -> v

(** val refine_lt_false : abs_val -> Zarith_shim.z -> abs_val **)

let refine_lt_false v bound =
  match v with
  | AVBot -> AVBot
  | AVInt (lo, hi) ->
    let lo' = Zarith_shim.z_max lo bound in
    if Zarith_shim.z_leb lo' hi then AVInt (lo', hi) else AVBot
  | _ -> v

(** val check_edge :
    inv_map -> abs_env -> Zarith_shim.z -> unit validation_result **)

let check_edge inv post dst_pc =
  match inv_lookup inv dst_pc with
  | Some dst_ae ->
    if ae_le post dst_ae then VOk () else VErr (ControlFlowMismatch dst_pc)
  | None -> VErr (ControlFlowMismatch dst_pc)

(** val check_cfg_node : inv_map -> cfg_node -> unit validation_result **)

let check_cfg_node inv nd =
  match inv_lookup inv (cn_pc nd) with
  | Some ae ->
    (match cn_instr nd with
     | CISkip next -> check_edge inv ae next
     | CISet (dst, rhs, next) ->
       if negb
            ((&&) (Zarith_shim.z_gtb dst Zarith_shim.z_zero)
              (abs_expr_ub_free ae rhs))
       then VErr (TypeOrSignednessMismatch (cn_pc nd))
       else let post = ae_set ae dst (abs_eval_expr ae rhs) in
            check_edge inv post next
     | CIBranchLt (vid, bound, t_next, f_next) ->
       if negb
            ((&&) (Zarith_shim.z_gtb vid Zarith_shim.z_zero)
              (av_is_i32_safe (ae_get ae vid)))
       then VErr (TypeOrSignednessMismatch (cn_pc nd))
       else let v = ae_get ae vid in
            let ae_t = ae_set ae vid (refine_lt_true v bound) in
            let ae_f = ae_set ae vid (refine_lt_false v bound) in
            vbind __ __ (check_edge inv ae_t t_next) (fun _ ->
              check_edge inv ae_f f_next)
     | CIBoundsCheck (pvar, esz, next) ->
       if negb
            ((&&) (Zarith_shim.z_gtb pvar Zarith_shim.z_zero)
              (abs_ptr_deref_safe (ae_get ae pvar) esz))
       then VErr (TypeOrSignednessMismatch (cn_pc nd))
       else check_edge inv ae next
     | CIReturn rhs ->
       if abs_expr_ub_free ae rhs
       then VOk ()
       else VErr (TypeOrSignednessMismatch (cn_pc nd)))
  | None -> VErr (ControlFlowMismatch (cn_pc nd))

(** val check_cfg_nodes :
    inv_map -> cfg_node list -> unit validation_result **)

let rec check_cfg_nodes inv = function
| [] -> VOk ()
| nd :: tl ->
  vbind __ __ (check_cfg_node inv nd) (fun _ -> check_cfg_nodes inv tl)

(** val check_cfg_fixpoint : cfg_func -> inv_map -> unit validation_result **)

let check_cfg_fixpoint f inv =
  vbind __ __ (check_edge inv (cg_entry_env f) (cg_entry f)) (fun _ ->
    check_cfg_nodes inv (cg_nodes f))

(** val api_x86_64_cil_machdep : cil_machdep **)

let api_x86_64_cil_machdep =
  x86_64_linux_cil_machdep

(** val api_x86_64_compcert_cfg : compcert_target_cfg **)

let api_x86_64_compcert_cfg =
  x86_64_linux_compcert_cfg

(** val api_error_code : bridge_error -> Zarith_shim.z **)

let api_error_code =
  bridge_error_code

(** val api_error_detail : bridge_error -> Zarith_shim.z **)

let api_error_detail =
  bridge_error_detail

(** val api_check_machdep :
    cil_machdep -> compcert_target_cfg -> unit validation_result **)

let api_check_machdep =
  check_machdep

(** val api_check_composite_env :
    comp_desc list -> comp_desc list -> unit validation_result **)

let api_check_composite_env =
  check_composite_env_list

(** val api_cil_sizeof :
    cil_machdep -> comp_desc list -> btype -> Zarith_shim.z **)

let api_cil_sizeof =
  cil_sizeof_type

(** val api_cil_alignof :
    cil_machdep -> comp_desc list -> btype -> Zarith_shim.z **)

let api_cil_alignof =
  cil_alignof_type

(** val api_validate_type : btype -> btype -> unit validation_result **)

let api_validate_type =
  validate_type

(** val api_validate_lval :
    temp_map -> cil_lval -> clight_expr -> unit validation_result **)

let api_validate_lval =
  validate_lval

(** val api_validate_expr :
    temp_map -> cil_expr -> clight_expr -> unit validation_result **)

let api_validate_expr =
  validate_expr

(** val api_validate_stmt :
    temp_map -> cil_stmt -> clight_stmt -> temp_map validation_result **)

let api_validate_stmt =
  validate_stmt

(** val api_validate_global :
    global_var_desc -> global_var_desc -> unit validation_result **)

let api_validate_global =
  validate_global

(** val api_validate_function :
    cil_function -> clight_function -> unit validation_result **)

let api_validate_function =
  validate_function

(** val api_validate_program :
    cil_program -> clight_program -> unit validation_result **)

let api_validate_program =
  validate_program

(** val api_abs_eval_expr : abs_env -> clight_expr -> abs_val **)

let api_abs_eval_expr =
  abs_eval_expr

(** val api_abs_expr_ub_free : abs_env -> clight_expr -> bool **)

let api_abs_expr_ub_free =
  abs_expr_ub_free

(** val api_check_cfg_fixpoint :
    cfg_func -> inv_map -> unit validation_result **)

let api_check_cfg_fixpoint =
  check_cfg_fixpoint
