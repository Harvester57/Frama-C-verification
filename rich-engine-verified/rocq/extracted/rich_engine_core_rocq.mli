
val implb : bool -> bool -> bool

val negb : bool -> bool

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list



val max : int -> int -> int

val eqb : bool -> bool -> bool

module Nat :
 sig
  val pred : int -> int
 end

module Pos :
 sig
  type mask =
  | IsNul
  | IsPos of Zarith_shim.z
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : Zarith_shim.z -> mask

  val sub_mask : Zarith_shim.z -> Zarith_shim.z -> mask

  val sub_mask_carry : Zarith_shim.z -> Zarith_shim.z -> mask

  val compare_cont : int -> Zarith_shim.z -> Zarith_shim.z -> int

  val iter_op : ('a1 -> 'a1 -> 'a1) -> Zarith_shim.z -> 'a1 -> 'a1

  val to_nat : Zarith_shim.z -> int

  val of_succ_nat : int -> Zarith_shim.z
 end

module Coq_Pos :
 sig
  val pred_N : Zarith_shim.z -> Zarith_shim.z

  type mask = Pos.mask =
  | IsNul
  | IsPos of Zarith_shim.z
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : Zarith_shim.z -> mask

  val sub_mask : Zarith_shim.z -> Zarith_shim.z -> mask

  val sub_mask_carry : Zarith_shim.z -> Zarith_shim.z -> mask

  val iter : ('a1 -> 'a1) -> 'a1 -> Zarith_shim.z -> 'a1

  val compare_cont : int -> Zarith_shim.z -> Zarith_shim.z -> int

  val eqb : Zarith_shim.z -> Zarith_shim.z -> bool

  val size_nat : Zarith_shim.z -> int

  val gcdn : int -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

  val testbit : Zarith_shim.z -> Zarith_shim.z -> bool

  val eq_dec : Zarith_shim.z -> Zarith_shim.z -> bool
 end

module N :
 sig
  val pos_div_eucl :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z * Zarith_shim.z

  val coq_land : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z
 end

module Coq_N :
 sig
  val testbit : Zarith_shim.z -> Zarith_shim.z -> bool
 end

module Z :
 sig
  val pos_div_eucl :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z * Zarith_shim.z
 end

module Coq_Z :
 sig
  val pos_div_eucl :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z * Zarith_shim.z

  val iter : Zarith_shim.z -> ('a1 -> 'a1) -> 'a1 -> 'a1

  val testbit : Zarith_shim.z -> Zarith_shim.z -> bool

  val eq_dec : Zarith_shim.z -> Zarith_shim.z -> bool
 end

val z_lt_dec : Zarith_shim.z -> Zarith_shim.z -> bool

val z_le_dec : Zarith_shim.z -> Zarith_shim.z -> bool

val z_le_gt_dec : Zarith_shim.z -> Zarith_shim.z -> bool

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : int -> int -> int list

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

val shift_nat : int -> Zarith_shim.z -> Zarith_shim.z

val shift_pos : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val two_power_nat : int -> Zarith_shim.z

val two_power_pos : Zarith_shim.z -> Zarith_shim.z

val two_p : Zarith_shim.z -> Zarith_shim.z

val emin : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

type itv = { min : Zarith_shim.z option; max0 : Zarith_shim.z option;
             rem : Zarith_shim.z; modu : Zarith_shim.z }

type 'a or_bottom =
| Bottom
| Value of 'a

type relation =
| Lt
| Le
| Gt
| Ge
| Eq
| Ne

type truth =
| True
| False
| Unknown

val z_cast : Zarith_shim.z -> bool -> Zarith_shim.z -> Zarith_shim.z

val option_map0 : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val opt_map2 : ('a1 -> 'a2 -> 'a3) -> 'a1 option -> 'a2 option -> 'a3 option

val min_le_elt : Zarith_shim.z option -> Zarith_shim.z -> bool

val max_ge_elt : Zarith_shim.z option -> Zarith_shim.z -> bool

val min_is_lower : Zarith_shim.z option -> Zarith_shim.z option -> bool

val max_is_greater : Zarith_shim.z option -> Zarith_shim.z option -> bool

val min_min :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val max_max :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val bound_eqb : Zarith_shim.z option -> Zarith_shim.z option -> bool

val itv_eqb : itv -> itv -> bool

val round_up_to_r :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val round_down_to_r :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val top : itv

val inject_singleton : Zarith_shim.z -> itv

val inject_range : Zarith_shim.z option -> Zarith_shim.z option -> itv

val make_or_bottom :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
  Zarith_shim.z -> itv or_bottom

val make :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
  Zarith_shim.z -> itv or_bottom

val mem : Zarith_shim.z -> itv -> bool

val rem_is_included :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> bool

val is_included : itv -> itv -> bool

type fprec =
| Single
| Double
| Long_Double
| Real

val prec_of : fprec -> Zarith_shim.z

val emax_of : fprec -> Zarith_shim.z

val is_exact_prec : fprec -> bool

type flt = float

type relation0 =
| Lt0
| Le0
| Gt0
| Ge0
| Eq0
| Ne0

val flt_pos_zero : Zarith_shim.z -> Zarith_shim.z -> flt

val flt_neg_zero : Zarith_shim.z -> Zarith_shim.z -> flt

val flt_pos_inf : Zarith_shim.z -> Zarith_shim.z -> flt

val flt_neg_inf : Zarith_shim.z -> Zarith_shim.z -> flt

val flt_min_fin : Zarith_shim.z -> Zarith_shim.z -> flt

val flt_leb : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> bool

val flt_ltb : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> bool

val flt_eqb : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> bool

val flt_min : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt

val flt_max : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt

val flt_next_ieee : Zarith_shim.z -> Zarith_shim.z -> flt -> flt

val flt_prev_ieee : Zarith_shim.z -> Zarith_shim.z -> flt -> flt



type fval =
| FNaN
| FItv of flt * flt * bool

type 'a or_bottom0 =
| Bottom0
| Value0 of 'a

type truth0 =
| True0
| False0
| Unknown0

val singleton : Zarith_shim.z -> Zarith_shim.z -> flt -> fval

val top0 : Zarith_shim.z -> Zarith_shim.z -> fval

val add_nan : Zarith_shim.z -> Zarith_shim.z -> fval -> fval

val contains_pos_zero : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

val contains_neg_zero : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

val contains_a_zero : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

val contains_non_zero : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

val contains_pos_infinity : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

val contains_neg_infinity : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

val contains_nan : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

type full_float =
| F754_zero of bool
| F754_infinity of bool
| F754_nan of bool * Zarith_shim.z
| F754_finite of bool * Zarith_shim.z * Zarith_shim.z

type binary_float0 =
| B754_zero of bool
| B754_infinity of bool
| B754_nan of bool * Zarith_shim.z
| B754_finite of bool * Zarith_shim.z * Zarith_shim.z

val fF2B : Zarith_shim.z -> Zarith_shim.z -> full_float -> binary_float0

val join_bits :
  Zarith_shim.z -> Zarith_shim.z -> bool -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z

val split_bits :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  (bool * Zarith_shim.z) * Zarith_shim.z

val bits_of_binary_float :
  Zarith_shim.z -> Zarith_shim.z -> binary_float0 -> Zarith_shim.z

val binary_float_of_bits_aux :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> full_float

val binary_float_of_bits :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> binary_float0

type binary32 = binary_float0

val b32_of_bits : Zarith_shim.z -> binary32

val bits_of_b32 : binary32 -> Zarith_shim.z

type binary64 = binary_float0

val b64_of_bits : Zarith_shim.z -> binary64

val bits_of_b64 : binary64 -> Zarith_shim.z

val euclid_ext_aux :
  Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z * (Zarith_shim.z * Zarith_shim.z)

val euclid_ext :
  Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z * (Zarith_shim.z * Zarith_shim.z)

val join : itv -> itv -> itv

val compute_first_common :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z option

val compute_last_common :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z option

val narrow : itv -> itv -> itv or_bottom

val nearest_le_acc :
  Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z list -> Zarith_shim.z
  option

val nearest_le : Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z option

val nearest_ge_acc :
  Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z list -> Zarith_shim.z
  option

val nearest_ge : Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z option

val widen : Zarith_shim.z list -> itv -> itv -> itv

val neg : itv -> itv

val add_singleton_int : Zarith_shim.z -> itv -> itv

val add : itv -> itv -> itv

val sub : itv -> itv -> itv

val scale : Zarith_shim.z -> itv -> itv

type ext_value =
| Ninf
| Pinf
| Val of Zarith_shim.z

val inject_min : Zarith_shim.z option -> ext_value

val inject_max : Zarith_shim.z option -> ext_value

val ext_mul : ext_value -> ext_value -> ext_value

val ext_min : ext_value -> ext_value -> ext_value

val ext_max : ext_value -> ext_value -> ext_value

val ext_proj : ext_value -> Zarith_shim.z option

val mul : itv -> itv -> itv

val div_range :
  (Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z) -> itv -> Zarith_shim.z ->
  Zarith_shim.z -> itv

val bottom_join : itv or_bottom -> itv or_bottom -> itv or_bottom

val div_generic :
  (Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z) -> itv -> itv -> itv
  or_bottom

val div : itv -> itv -> itv or_bottom

val c_rem : itv -> itv -> itv or_bottom

val cast : Zarith_shim.z -> bool -> itv -> itv

val shift_cap : Zarith_shim.z

val bit_mask : Zarith_shim.z -> Zarith_shim.z

val pow2_factor_aux : Zarith_shim.z -> Zarith_shim.z

val pow2_factor : Zarith_shim.z -> Zarith_shim.z

val bitwise_signed_not : itv -> itv

val is_singleton_val : itv -> Zarith_shim.z option

val refine_with_mod : itv -> Zarith_shim.z -> Zarith_shim.z -> itv

val opt_min_upper :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val bitwise_and_quad : itv -> itv -> itv

val quad_app :
  (itv -> itv -> itv) -> itv or_bottom -> itv or_bottom -> itv or_bottom

val eval_quads : (itv -> itv -> itv) -> itv -> itv -> itv

val bitwise_and : itv -> itv -> itv

val bitwise_or : itv -> itv -> itv

val bitwise_xor_quad : itv -> itv -> itv

val bitwise_xor : itv -> itv -> itv

val is_zero_singleton : itv -> bool

val shift_left : itv -> itv -> itv or_bottom

val shift_right_exact : itv -> Zarith_shim.z -> itv

val shift_right : itv -> itv -> itv or_bottom

val inv_truth : truth -> truth

val forward_le : itv -> itv -> truth

val forward_lt : itv -> itv -> truth

val forward_eq : itv -> itv -> truth

val forward_comp : relation -> itv -> itv -> truth

val diff_if_one : itv -> itv -> itv or_bottom

val backward_comp_left : relation -> itv -> itv -> itv or_bottom

val is_included0 : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> bool

val join0 : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val narrow0 :
  Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval or_bottom0

val nearest_le_flt_acc :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt option -> flt list -> flt
  option

val nearest_le_flt :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt list -> flt option

val nearest_ge_flt_acc :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt option -> flt list -> flt
  option

val nearest_ge_flt :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt list -> flt option

val widen_down_bound :
  Zarith_shim.z -> Zarith_shim.z -> flt list -> flt -> flt

val widen_up_bound : Zarith_shim.z -> Zarith_shim.z -> flt list -> flt -> flt

val widen0 :
  Zarith_shim.z -> Zarith_shim.z -> flt list -> fval -> fval -> fval

val forward_cast_gen :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> fval ->
  fval

val forward_cast_s2d : fval -> fval

val forward_cast_d2s : fval -> fval

val forward_cast_id : Zarith_shim.z -> Zarith_shim.z -> fval -> fval

val cast_int_to_float :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z
  option -> fval

val cast_int_to_float_outward :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z
  option -> fval

val min_int : bool -> Zarith_shim.z -> Zarith_shim.z

val max_int : bool -> Zarith_shim.z -> Zarith_shim.z

type trunc_bound =
| TB_Underflow
| TB_InRange of Zarith_shim.z
| TB_Overflow

val classify_trunc_bound :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> flt ->
  trunc_bound

val cast_float_to_int :
  Zarith_shim.z -> Zarith_shim.z -> bool -> Zarith_shim.z -> fval ->
  (Zarith_shim.z * Zarith_shim.z) or_bottom0

type 'a or_bottom1 =
| Bottom1
| Value1 of 'a

type ival_in =
| IBot
| IRange of Zarith_shim.z option * Zarith_shim.z option * Zarith_shim.z
   * Zarith_shim.z

val ival_in_is_bottom : ival_in -> bool

val round_up_mod :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val round_down_mod :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val extract_shift :
  bool -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val place_shift :
  bool -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

type base_validity =
| VInvalid
| VEmpty
| VKnown of Zarith_shim.z * Zarith_shim.z
| VUnknown of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| VVariable of bool * Zarith_shim.z * Zarith_shim.z

type tr_offset =
| TrInvalid
| TrSet of Zarith_shim.z list
| TrInterval of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| TrOverlap of Zarith_shim.z * Zarith_shim.z

val size_from_validity : base_validity -> Zarith_shim.z or_bottom1

val validity_bounds : base_validity -> (Zarith_shim.z * Zarith_shim.z) option

val trim_by_validity : ival_in -> Zarith_shim.z -> base_validity -> tr_offset

type crel =
| CLt
| CLe
| CGt
| CGe
| CEq
| CNe

val crel_to_ival : crel -> relation

val crel_to_fval : crel -> relation0

type ctruth =
| CTTrue
| CTFalse
| CTUnknown

val ctruth_of_ival : truth -> ctruth

val ctruth_of_fval : truth0 -> ctruth

type 'a atruth =
| TTrue
| TFalse
| TUnknown of 'a

type int_set = Zarith_shim.z list

val default_small_cardinal : Zarith_shim.z

type ival =
| ISet of int_set
| IFloat32 of fval
| IFloat64 of fval
| ITop of itv

type base_id = Zarith_shim.z

val base_null : base_id

type base_set =
| BSTop
| BSFin of base_id list

type origin = Zarith_shim.z

type cval =
| CVTop of base_set * origin
| CVMap of (base_id * ival) list

val map_lookup : base_id -> (base_id * ival) list -> ival option

type binop =
| BPlusA
| BMinusA
| BMult
| BDiv
| BMod
| BShiftlt
| BShiftrt
| BBAnd
| BBOr
| BBXor
| BLt
| BGt
| BLe
| BGe
| BEq
| BNe
| BPlusPI of Zarith_shim.z
| BMinusPI of Zarith_shim.z
| BMinusPP of Zarith_shim.z

type ikind = { ik_size : Zarith_shim.z; ik_signed : bool }

val is_singleton : Zarith_shim.z -> int_set

val is_insert : Zarith_shim.z -> int_set -> int_set

val is_of_list : Zarith_shim.z list -> int_set

val is_last : Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z

val gcd_diffs :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z

val is_to_itv : int_set -> itv

val gen_arith : int -> Zarith_shim.z -> Zarith_shim.z -> int_set

val is_of_itv_opt : Zarith_shim.z -> itv -> int_set option

val is_promote_or_set : Zarith_shim.z -> int_set -> ival

val iv_of_itv : Zarith_shim.z -> itv -> ival

val iv_bottom : ival

val iv_inject_singleton : Zarith_shim.z -> Zarith_shim.z -> ival

val iv_inject_set : Zarith_shim.z -> Zarith_shim.z list -> ival

val iv_inject_range :
  Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z option -> ival



type ascii =
| Ascii of bool * bool * bool * bool * bool * bool * bool * bool

type string =
| EmptyString
| String of ascii * string

val peq : Zarith_shim.z -> Zarith_shim.z -> bool

val zeq : Zarith_shim.z -> Zarith_shim.z -> bool

val zlt : Zarith_shim.z -> Zarith_shim.z -> bool

val zle : Zarith_shim.z -> Zarith_shim.z -> bool

val align : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val floor : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val option_map1 : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val proj_sumbool : bool -> bool

module PTree :
 sig
  type 'a tree' =
  | Node001 of 'a tree'
  | Node010 of 'a
  | Node011 of 'a * 'a tree'
  | Node100 of 'a tree'
  | Node101 of 'a tree' * 'a tree'
  | Node110 of 'a tree' * 'a
  | Node111 of 'a tree' * 'a * 'a tree'

  type 'a tree =
  | Empty
  | Nodes of 'a tree'

  type 'a t = 'a tree

  val empty : 'a1 t

  val get' : Zarith_shim.z -> 'a1 tree' -> 'a1 option

  val get : Zarith_shim.z -> 'a1 tree -> 'a1 option

  val set0 : Zarith_shim.z -> 'a1 -> 'a1 tree'

  val set' : Zarith_shim.z -> 'a1 -> 'a1 tree' -> 'a1 tree'

  val set : Zarith_shim.z -> 'a1 -> 'a1 tree -> 'a1 tree
 end

val p_mod_two_p : Zarith_shim.z -> int -> Zarith_shim.z

val zshiftin : bool -> Zarith_shim.z -> Zarith_shim.z

val zzero_ext : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val zsign_ext : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val z_one_bits : int -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z list

val p_is_power2 : Zarith_shim.z -> bool

val z_is_power2 : Zarith_shim.z -> Zarith_shim.z option

val zsize : Zarith_shim.z -> Zarith_shim.z

val ptr64 : bool

val big_endian : bool

val align_int64 : Zarith_shim.z

val align_float64 : Zarith_shim.z

type comparison0 =
| Ceq
| Cne
| Clt
| Cle
| Cgt
| Cge

val negate_comparison : comparison0 -> comparison0

val swap_comparison : comparison0 -> comparison0

module type WORDSIZE =
 sig
  val wordsize : int
 end

module Make :
 functor (WS:WORDSIZE) ->
 sig
  val wordsize : int

  val zwordsize : Zarith_shim.z

  val modulus : Zarith_shim.z

  val half_modulus : Zarith_shim.z

  val max_unsigned : Zarith_shim.z

  val max_signed : Zarith_shim.z

  val min_signed : Zarith_shim.z

  type int =
    Zarith_shim.z
    (* singleton inductive, whose constructor was mkint *)

  val intval : int -> Zarith_shim.z

  val coq_Z_mod_modulus : Zarith_shim.z -> Zarith_shim.z

  val unsigned : int -> Zarith_shim.z

  val signed : int -> Zarith_shim.z

  val repr : Zarith_shim.z -> int

  val zero : int

  val one : int

  val mone : int

  val iwordsize : int

  val eq_dec : int -> int -> bool

  val eq : int -> int -> bool

  val lt : int -> int -> bool

  val ltu : int -> int -> bool

  val neg : int -> int

  val add : int -> int -> int

  val sub : int -> int -> int

  val mul : int -> int -> int

  val divs : int -> int -> int

  val mods : int -> int -> int

  val divu : int -> int -> int

  val modu : int -> int -> int

  val coq_and : int -> int -> int

  val coq_or : int -> int -> int

  val xor : int -> int -> int

  val not : int -> int

  val shl : int -> int -> int

  val shru : int -> int -> int

  val shr : int -> int -> int

  val rol : int -> int -> int

  val ror : int -> int -> int

  val rolm : int -> int -> int -> int

  val shrx : int -> int -> int

  val mulhu : int -> int -> int

  val mulhs : int -> int -> int

  val negative : int -> int

  val add_carry : int -> int -> int -> int

  val add_overflow : int -> int -> int -> int

  val sub_borrow : int -> int -> int -> int

  val sub_overflow : int -> int -> int -> int

  val shr_carry : int -> int -> int

  val zero_ext : Zarith_shim.z -> int -> int

  val sign_ext : Zarith_shim.z -> int -> int

  val one_bits : int -> int list

  val is_power2 : int -> int option

  val cmp : comparison0 -> int -> int -> bool

  val cmpu : comparison0 -> int -> int -> bool

  val notbool : int -> int

  val divmodu2 : int -> int -> int -> (int * int) option

  val divmods2 : int -> int -> int -> (int * int) option

  val testbit : int -> Zarith_shim.z -> bool

  val int_of_one_bits : int list -> int

  val no_overlap : int -> Zarith_shim.z -> int -> Zarith_shim.z -> bool

  val size : int -> Zarith_shim.z

  val unsigned_bitfield_extract : Zarith_shim.z -> Zarith_shim.z -> int -> int

  val signed_bitfield_extract : Zarith_shim.z -> Zarith_shim.z -> int -> int

  val bitfield_insert : Zarith_shim.z -> Zarith_shim.z -> int -> int -> int
 end

module Wordsize_32 :
 sig
  val wordsize : int
 end

module Int :
 sig
  val wordsize : int

  val zwordsize : Zarith_shim.z

  val modulus : Zarith_shim.z

  val half_modulus : Zarith_shim.z

  val max_unsigned : Zarith_shim.z

  val max_signed : Zarith_shim.z

  val min_signed : Zarith_shim.z

  type int =
    Zarith_shim.z
    (* singleton inductive, whose constructor was mkint *)

  val intval : int -> Zarith_shim.z

  val coq_Z_mod_modulus : Zarith_shim.z -> Zarith_shim.z

  val unsigned : int -> Zarith_shim.z

  val signed : int -> Zarith_shim.z

  val repr : Zarith_shim.z -> int

  val zero : int

  val one : int

  val mone : int

  val iwordsize : int

  val eq_dec : int -> int -> bool

  val eq : int -> int -> bool

  val lt : int -> int -> bool

  val ltu : int -> int -> bool

  val neg : int -> int

  val add : int -> int -> int

  val sub : int -> int -> int

  val mul : int -> int -> int

  val divs : int -> int -> int

  val mods : int -> int -> int

  val divu : int -> int -> int

  val modu : int -> int -> int

  val coq_and : int -> int -> int

  val coq_or : int -> int -> int

  val xor : int -> int -> int

  val not : int -> int

  val shl : int -> int -> int

  val shru : int -> int -> int

  val shr : int -> int -> int

  val rol : int -> int -> int

  val ror : int -> int -> int

  val rolm : int -> int -> int -> int

  val shrx : int -> int -> int

  val mulhu : int -> int -> int

  val mulhs : int -> int -> int

  val negative : int -> int

  val add_carry : int -> int -> int -> int

  val add_overflow : int -> int -> int -> int

  val sub_borrow : int -> int -> int -> int

  val sub_overflow : int -> int -> int -> int

  val shr_carry : int -> int -> int

  val zero_ext : Zarith_shim.z -> int -> int

  val sign_ext : Zarith_shim.z -> int -> int

  val one_bits : int -> int list

  val is_power2 : int -> int option

  val cmp : comparison0 -> int -> int -> bool

  val cmpu : comparison0 -> int -> int -> bool

  val notbool : int -> int

  val divmodu2 : int -> int -> int -> (int * int) option

  val divmods2 : int -> int -> int -> (int * int) option

  val testbit : int -> Zarith_shim.z -> bool

  val int_of_one_bits : int list -> int

  val no_overlap : int -> Zarith_shim.z -> int -> Zarith_shim.z -> bool

  val size : int -> Zarith_shim.z

  val unsigned_bitfield_extract : Zarith_shim.z -> Zarith_shim.z -> int -> int

  val signed_bitfield_extract : Zarith_shim.z -> Zarith_shim.z -> int -> int

  val bitfield_insert : Zarith_shim.z -> Zarith_shim.z -> int -> int -> int
 end

module Wordsize_64 :
 sig
  val wordsize : int
 end

module Int64 :
 sig
  val wordsize : int

  val modulus : Zarith_shim.z

  val half_modulus : Zarith_shim.z

  type int =
    Zarith_shim.z
    (* singleton inductive, whose constructor was mkint *)

  val intval : int -> Zarith_shim.z

  val coq_Z_mod_modulus : Zarith_shim.z -> Zarith_shim.z

  val unsigned : int -> Zarith_shim.z

  val signed : int -> Zarith_shim.z

  val repr : Zarith_shim.z -> int

  val mone : int
 end

type float = binary64

type float32 = binary32

module Float :
 sig
  val of_bits : Int64.int -> float
 end

module Float32 :
 sig
  val of_bits : Int.int -> float32
 end

type errcode =
| MSG of string
| CTX of Zarith_shim.z
| POS of Zarith_shim.z

type errmsg = errcode list

val msg : string -> errmsg

type 'a res =
| OK of 'a
| Error of errmsg

val bind : 'a1 res -> ('a1 -> 'a2 res) -> 'a2 res

type ident = Zarith_shim.z

val ident_eq : Zarith_shim.z -> Zarith_shim.z -> bool

type typ =
| Tint
| Tfloat
| Tlong
| Tsingle
| Tany32
| Tany64

type xtype =
| Xbool
| Xint8signed
| Xint8unsigned
| Xint16signed
| Xint16unsigned
| Xint
| Xfloat
| Xlong
| Xsingle
| Xptr
| Xany32
| Xany64
| Xvoid

type calling_convention = { cc_vararg : Zarith_shim.z option;
                            cc_unproto : bool; cc_structret : bool }

val cc_default : calling_convention

type signature = { sig_args : xtype list; sig_res : xtype;
                   sig_cc : calling_convention }

type memory_chunk =
| Mbool
| Mint8signed
| Mint8unsigned
| Mint16signed
| Mint16unsigned
| Mint32
| Mint64
| Mfloat32
| Mfloat64
| Many32
| Many64

val chunk_eq : memory_chunk -> memory_chunk -> bool

val mptr : memory_chunk

type external_function =
| EF_external of string * signature
| EF_builtin of string * signature
| EF_runtime of string * signature
| EF_vload of memory_chunk
| EF_vstore of memory_chunk
| EF_malloc
| EF_free
| EF_memcpy of Zarith_shim.z * Zarith_shim.z
| EF_annot of Zarith_shim.z * string * typ list
| EF_annot_val of Zarith_shim.z * string * typ
| EF_inline_asm of string * signature * string list
| EF_debug of Zarith_shim.z * ident * typ list

val size_chunk : memory_chunk -> Zarith_shim.z

type signedness =
| Signed
| Unsigned

type intsize =
| I8
| I16
| I32
| IBool

type floatsize =
| F32
| F64

type attr = { attr_volatile : bool; attr_alignas : Zarith_shim.z option }

val noattr : attr

type type0 =
| Tvoid
| Tint0 of intsize * signedness * attr
| Tlong0 of signedness * attr
| Tfloat0 of floatsize * attr
| Tpointer of type0 * attr
| Tarray of type0 * Zarith_shim.z * attr
| Tfunction of type0 list * type0 * calling_convention
| Tstruct of ident * attr
| Tunion of ident * attr

val intsize_eq : intsize -> intsize -> bool

val attr_of_type : type0 -> attr

val change_attributes : (attr -> attr) -> type0 -> type0

val remove_attributes : type0 -> type0

val bitsize_intsize : intsize -> Zarith_shim.z

type struct_or_union =
| Struct
| Union

type member =
| Member_plain of ident * type0
| Member_bitfield of ident * intsize * signedness * attr * Zarith_shim.z
   * bool

type members = member list

type composite_definition =
| Composite of ident * struct_or_union * members * attr

val name_member : member -> ident

val type_member : member -> type0

val member_is_padding : member -> bool

type composite = { co_su : struct_or_union; co_members : members;
                   co_attr : attr; co_sizeof : Zarith_shim.z;
                   co_alignof : Zarith_shim.z; co_rank : int }

type composite_env = composite PTree.t

type bitfield =
| Full
| Bits of intsize * signedness * Zarith_shim.z * Zarith_shim.z

val typeconv : type0 -> type0

val complete_type : composite_env -> type0 -> bool

val align_attr : attr -> Zarith_shim.z -> Zarith_shim.z

val alignof : composite_env -> type0 -> Zarith_shim.z

val sizeof : composite_env -> type0 -> Zarith_shim.z

val bitalignof : composite_env -> type0 -> Zarith_shim.z

val bitsizeof : composite_env -> type0 -> Zarith_shim.z

val bitalignof_intsize : intsize -> Zarith_shim.z

val next_field : composite_env -> Zarith_shim.z -> member -> Zarith_shim.z

val layout_field :
  composite_env -> Zarith_shim.z -> member -> (Zarith_shim.z * bitfield) res

val alignof_composite : composite_env -> members -> Zarith_shim.z

val bitsizeof_struct :
  composite_env -> Zarith_shim.z -> members -> Zarith_shim.z

val bytes_of_bits : Zarith_shim.z -> Zarith_shim.z

val sizeof_struct : composite_env -> members -> Zarith_shim.z

val sizeof_union : composite_env -> members -> Zarith_shim.z

val field_offset_rec :
  composite_env -> ident -> members -> Zarith_shim.z ->
  (Zarith_shim.z * bitfield) res

val field_offset :
  composite_env -> ident -> members -> (Zarith_shim.z * bitfield) res

val union_field_offset :
  composite_env -> ident -> members -> (Zarith_shim.z * bitfield) res

type mode0 =
| By_value of memory_chunk
| By_reference
| By_copy
| By_nothing

val access_mode : type0 -> mode0

val rank_type : composite_env -> type0 -> int

val rank_members : composite_env -> members -> int

val type_of_params : (ident * type0) list -> type0 list

val sizeof_composite :
  composite_env -> struct_or_union -> members -> Zarith_shim.z

val complete_members : composite_env -> members -> bool

val composite_of_def :
  composite_env -> ident -> struct_or_union -> members -> attr -> composite
  res

val add_composite_definitions :
  composite_env -> composite_definition list -> composite_env res

val build_composite_env : composite_definition list -> composite_env res

type unary_operation =
| Onotbool
| Onotint
| Oneg
| Oabsfloat

type binary_operation =
| Oadd
| Osub
| Omul
| Odiv
| Omod
| Oand
| Oor
| Oxor
| Oshl
| Oshr
| Oeq
| One
| Olt
| Ogt
| Ole
| Oge

type classify_cast_cases =
| Cast_case_pointer
| Cast_case_i2i of intsize * signedness
| Cast_case_f2f
| Cast_case_s2s
| Cast_case_f2s
| Cast_case_s2f
| Cast_case_i2f of signedness
| Cast_case_i2s of signedness
| Cast_case_f2i of intsize * signedness
| Cast_case_s2i of intsize * signedness
| Cast_case_l2l
| Cast_case_i2l of signedness
| Cast_case_l2i of intsize * signedness
| Cast_case_l2f of signedness
| Cast_case_l2s of signedness
| Cast_case_f2l of signedness
| Cast_case_s2l of signedness
| Cast_case_i2bool
| Cast_case_l2bool
| Cast_case_f2bool
| Cast_case_s2bool
| Cast_case_struct of ident * ident
| Cast_case_union of ident * ident
| Cast_case_void
| Cast_case_default

val classify_cast : type0 -> type0 -> classify_cast_cases

type classify_bool_cases =
| Bool_case_i
| Bool_case_l
| Bool_case_f
| Bool_case_s
| Bool_default

val classify_bool : type0 -> classify_bool_cases

type classify_neg_cases =
| Neg_case_i of signedness
| Neg_case_f
| Neg_case_s
| Neg_case_l of signedness
| Neg_default

val classify_neg : type0 -> classify_neg_cases

type classify_notint_cases =
| Notint_case_i of signedness
| Notint_case_l of signedness
| Notint_default

val classify_notint : type0 -> classify_notint_cases

type binarith_cases =
| Bin_case_i of signedness
| Bin_case_l of signedness
| Bin_case_f
| Bin_case_s
| Bin_default

val classify_binarith : type0 -> type0 -> binarith_cases

type classify_add_cases =
| Add_case_pi of type0 * signedness
| Add_case_pl of type0
| Add_case_ip of signedness * type0
| Add_case_lp of type0
| Add_default

val classify_add : type0 -> type0 -> classify_add_cases

type classify_sub_cases =
| Sub_case_pi of type0 * signedness
| Sub_case_pp of type0
| Sub_case_pl of type0
| Sub_default

val classify_sub : type0 -> type0 -> classify_sub_cases

type classify_shift_cases =
| Shift_case_ii of signedness
| Shift_case_ll of signedness
| Shift_case_il of signedness
| Shift_case_li of signedness
| Shift_default

val classify_shift : type0 -> type0 -> classify_shift_cases

type classify_cmp_cases =
| Cmp_case_pp
| Cmp_case_pi of signedness
| Cmp_case_ip of signedness
| Cmp_case_pl
| Cmp_case_lp
| Cmp_default

val classify_cmp : type0 -> type0 -> classify_cmp_cases

type classify_switch_cases =
| Switch_case_i
| Switch_case_l
| Switch_default

val classify_switch : type0 -> classify_switch_cases

type expr =
| Econst_int of Int.int * type0
| Econst_float of float * type0
| Econst_single of float32 * type0
| Econst_long of Int64.int * type0
| Evar of ident * type0
| Etempvar of ident * type0
| Ederef of expr * type0
| Eaddrof of expr * type0
| Eunop of unary_operation * expr * type0
| Ebinop of binary_operation * expr * expr * type0
| Ecast of expr * type0
| Efield of expr * ident * type0
| Esizeof of type0 * type0
| Ealignof of type0 * type0

val typeof : expr -> type0

type label = ident

type statement =
| Sskip
| Sassign of expr * expr
| Sset of ident * expr
| Scall of ident option * expr * expr list
| Sbuiltin of ident option * external_function * type0 list * expr list
| Ssequence of statement * statement
| Sifthenelse of expr * statement * statement
| Sloop of statement * statement
| Sbreak
| Scontinue
| Sreturn of expr option
| Sswitch of expr * labeled_statements
| Slabel of label * statement
| Sgoto of label
and labeled_statements =
| LSnil
| LScons of Zarith_shim.z option * statement * labeled_statements

val swhile : expr -> statement -> statement

val sdowhile : statement -> expr -> statement

val sfor : statement -> expr -> statement -> statement -> statement

type function0 = { fn_return : type0; fn_callconv : calling_convention;
                   fn_params : (ident * type0) list;
                   fn_vars : (ident * type0) list;
                   fn_temps : (ident * type0) list; fn_body : statement }

val select_switch_case :
  Zarith_shim.z -> labeled_statements -> labeled_statements option

type v_flags = { v_init : bool; v_esc : bool }

type v_scalar =
| VBot
| VZero
| VInt of Zarith_shim.z option * Zarith_shim.z option * Zarith_shim.z
   * Zarith_shim.z
| VTop

type v_or_uninit = { vou_flags : v_flags; vou_val : v_scalar }

val mk_v_int :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
  Zarith_shim.z -> v_scalar

val vou_bottom : v_or_uninit

val vou_uninitialized : v_or_uninit

val vou_zero : v_or_uninit

val vou_top : v_or_uninit

val vou_merge_neutral_element : v_or_uninit

val vou_is_bottom : v_or_uninit -> bool

val vou_is_isotropic : v_or_uninit -> bool

val vou_topify : v_or_uninit -> v_or_uninit

val vou_extract_bits :
  bool -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> v_or_uninit ->
  v_or_uninit

val opt_mul : Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z option

val vou_shift_bits : Zarith_shim.z -> v_or_uninit -> v_or_uninit

val opt_add :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val vou_merge_distinct_bits :
  bool -> v_or_uninit -> v_or_uninit -> v_or_uninit

val opt_min :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val opt_max :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val v_int_join :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z ->
  Zarith_shim.z -> Zarith_shim.z option -> Zarith_shim.z option ->
  Zarith_shim.z -> Zarith_shim.z -> v_scalar

val v_scalar_join : v_scalar -> v_scalar -> v_scalar

val vou_join : v_or_uninit -> v_or_uninit -> v_or_uninit

type int_intervals =
| IItvBot
| IItvTop
| IItvList of (Zarith_shim.z * Zarith_shim.z) list

val itv_inject_bounds : Zarith_shim.z -> Zarith_shim.z -> int_intervals

val itv_list_intersects :
  (Zarith_shim.z * Zarith_shim.z) list -> (Zarith_shim.z * Zarith_shim.z) list
  -> bool

val itv_intersects : int_intervals -> int_intervals -> bool

type slice = { sl_lo : Zarith_shim.z; sl_hi : Zarith_shim.z;
               sl_rem : Zarith_shim.z; sl_modu : Zarith_shim.z;
               sl_val : v_or_uninit }

type offsetmap = slice list

val abs_rem : slice -> Zarith_shim.z

val om_last_hi : offsetmap -> Zarith_shim.z

val om_size : offsetmap -> Zarith_shim.z

val om_create_isotropic : Zarith_shim.z -> v_or_uninit -> offsetmap

val om_find_imprecise_everywhere : offsetmap -> v_or_uninit

val om_find_imprecise_aux : int_intervals -> offsetmap -> v_or_uninit

val om_find_imprecise : int_intervals -> offsetmap -> v_or_uninit

val read_slice_windows :
  int -> bool -> bool -> Zarith_shim.z -> Zarith_shim.z -> slice ->
  Zarith_shim.z -> Zarith_shim.z -> v_or_uninit -> v_or_uninit

val read_slices_stitch :
  int -> bool -> bool -> Zarith_shim.z -> Zarith_shim.z -> offsetmap ->
  v_or_uninit -> v_or_uninit

val find_single_fast :
  bool -> Zarith_shim.z -> Zarith_shim.z -> offsetmap -> v_or_uninit option

val om_find_single :
  bool -> bool -> Zarith_shim.z -> Zarith_shim.z -> offsetmap -> v_or_uninit

val om_find_set :
  bool -> bool -> Zarith_shim.z -> offsetmap -> Zarith_shim.z list ->
  v_or_uninit

val om_find_interval_loop :
  int -> bool -> bool -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  offsetmap -> v_or_uninit -> v_or_uninit

val om_find :
  bool -> bool -> base_validity -> ival_in -> Zarith_shim.z -> offsetmap ->
  v_or_uninit

val cc_le : bool

val sorted_mem_b : Zarith_shim.z -> Zarith_shim.z list -> bool

val sorted_remove : Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z list

val sorted_union :
  Zarith_shim.z list -> Zarith_shim.z list -> Zarith_shim.z list

val sorted_inter :
  Zarith_shim.z list -> Zarith_shim.z list -> Zarith_shim.z list

val sorted_subset_b : Zarith_shim.z list -> Zarith_shim.z list -> bool

val bs_singleton : base_id -> base_set

val bs_mem_b : base_id -> base_set -> bool

val bs_subset_b : base_set -> base_set -> bool

val bs_union : base_set -> base_set -> base_set

val bs_inter : base_set -> base_set -> base_set

val cv_map_insert :
  base_id -> ival -> (base_id * ival) list -> (base_id * ival) list

val cv_map_remove : base_id -> (base_id * ival) list -> (base_id * ival) list

val cv_map_filter :
  (base_id -> bool) -> (base_id * ival) list -> (base_id * ival) list

val cv_map_bases_list : (base_id * ival) list -> base_id list

val cv_map_bases : (base_id * ival) list -> base_set

val ival_is_bottom_b : ival -> bool

val ival_is_int_only_b : ival -> bool

val ival_contains_zero_b : ival -> bool

val ival_contains_non_zero_b : ival -> bool

val list_last_Z : Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z

val int_set_to_itv : int_set -> itv

val ival_to_itv_over : ival -> itv

val cv_bottom : cval

val cv_top : cval

val cv_singleton_zero : cval

val cv_inject_int : Zarith_shim.z -> cval

val cv_inject_ival : ival -> cval

val cv_inject_float32 : fval -> cval

val cv_inject_float64 : fval -> cval

val cv_inject_ptr : base_id -> ival -> cval

val cv_is_bottom : cval -> bool

val cv_contains_zero : cval -> bool

val cv_contains_non_zero : cval -> bool

val cv_topify_with_origin : origin -> cval -> cval

val iv_is_included : ival -> ival -> bool

val cv_lat_iv_join : Zarith_shim.z -> ival -> ival -> ival option

val iv_narrow : ival -> ival -> ival

val iv_widen :
  Zarith_shim.z -> Zarith_shim.z list -> ival -> ival -> ival option

val cv_map_is_included :
  (base_id * ival) list -> (base_id * ival) list -> bool

val cv_map_merge_opt :
  (ival -> ival -> ival option) -> (base_id * ival) list -> (base_id * ival)
  list -> (base_id * ival) list option

val cv_map_narrow :
  (base_id * ival) list -> (base_id * ival) list -> (base_id * ival) list

val cv_is_included : cval -> cval -> bool

val cv_join : Zarith_shim.z -> cval -> cval -> cval

val cv_narrow : cval -> cval -> cval

val cv_widen : Zarith_shim.z -> Zarith_shim.z list -> cval -> cval -> cval

val flt_ieee_ltb : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> bool

val flt_ieee_leb : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> bool

val flt_ieee_eqb : Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> bool

val flt_is_a_zero : Zarith_shim.z -> Zarith_shim.z -> flt -> bool

val inv_truth0 : truth0 -> truth0

val opposite_rel : relation0 -> relation0

val ob_join :
  Zarith_shim.z -> Zarith_shim.z -> fval or_bottom0 -> fval or_bottom0 -> fval
  or_bottom0

val forward_eq0 :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> flt -> truth0

val forward_le0 :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> flt -> truth0

val forward_lt0 :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> flt -> truth0

val forward_comp0 :
  Zarith_shim.z -> Zarith_shim.z -> relation0 -> fval -> fval -> truth0

val backward_le_aux :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> fval or_bottom0

val backward_le :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> fval or_bottom0

val backward_lt :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> fval or_bottom0

val backward_ge_aux :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> fval or_bottom0

val backward_ge :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> fval or_bottom0

val backward_gt :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> fval or_bottom0

val backward_comp_left_true_finite :
  Zarith_shim.z -> Zarith_shim.z -> relation0 -> flt -> flt -> flt -> flt ->
  fval or_bottom0

val backward_comp_no_nan :
  Zarith_shim.z -> Zarith_shim.z -> (flt -> flt -> flt -> flt -> fval
  or_bottom0) -> fval -> fval -> fval or_bottom0

val backward_comp_with_nan :
  Zarith_shim.z -> Zarith_shim.z -> (flt -> flt -> flt -> flt -> fval
  or_bottom0) -> fval -> fval -> fval or_bottom0

val backward_comp_left_true :
  Zarith_shim.z -> Zarith_shim.z -> relation0 -> fval -> fval -> fval
  or_bottom0

val backward_comp_left_false :
  Zarith_shim.z -> Zarith_shim.z -> relation0 -> fval -> fval -> fval
  or_bottom0

val cv_topify_pair : cval -> cval -> cval

val cv_map_all_int_only : (base_id * ival) list -> bool

val cv_map_values :
  (base_id -> ival -> ival) -> (base_id * ival) list -> (base_id * ival) list

val cv_lift_binop_itv : (itv -> itv -> itv) -> cval -> cval -> cval

val cv_lift_binop_itv_opt :
  (itv -> itv -> itv or_bottom) -> cval -> cval -> cval

val cv_add_untyped : Zarith_shim.z -> cval -> cval -> cval

val cv_sub_untyped_pointwise : Zarith_shim.z -> cval -> cval -> cval

val cv_cast_int_to_int : Zarith_shim.z -> bool -> cval -> cval

val cv_mul : cval -> cval -> cval

val cv_div : cval -> cval -> cval

val cv_c_rem : cval -> cval -> cval

val cv_shift_left : cval -> cval -> cval

val cv_shift_right : cval -> cval -> cval

val cv_bitwise_and : cval -> cval -> cval

val cv_bitwise_or : cval -> cval -> cval

val cv_bitwise_xor : cval -> cval -> cval

val cv_forward_comp_int : crel -> cval -> cval -> ctruth

val cv_backward_comp_float32_left_true : crel -> cval -> cval -> cval

val cv_backward_comp_float32_left_false : crel -> cval -> cval -> cval

val cv_backward_comp_float64_left_true : crel -> cval -> cval -> cval

val cv_backward_comp_float64_left_false : crel -> cval -> cval -> cval

val join_opt :
  Zarith_shim.z -> Zarith_shim.z -> fval option -> fval option -> fval option

val neg0 : Zarith_shim.z -> Zarith_shim.z -> fval -> fval

val abs : Zarith_shim.z -> Zarith_shim.z -> fval -> fval

val add0 : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val sub0 : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val split_sign_bounds :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> (flt * flt)
  option * (flt * flt) option

val combine_quadrants :
  Zarith_shim.z -> Zarith_shim.z -> (flt -> flt -> flt -> flt -> fval) -> fval
  -> fval -> fval

val mul_pp :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> flt -> fval

val mul0 : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val div_pp :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> flt -> fval

val div0 : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val add_outward : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val sub_outward : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val mul_pp_outward :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> flt -> fval

val mul_outward : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val div_pp_outward :
  Zarith_shim.z -> Zarith_shim.z -> flt -> flt -> flt -> flt -> fval

val div_outward : Zarith_shim.z -> Zarith_shim.z -> fval -> fval -> fval

val cv_of_ctruth : Zarith_shim.z -> ctruth -> cval

val ival_remove_zero : ival -> ival

val assume_non_zero : Zarith_shim.z -> cval -> cval atruth

val rewrap_integer : Zarith_shim.z -> ikind -> cval -> cval

val forward_binop_int :
  Zarith_shim.z -> binop -> ikind -> cval -> cval -> cval

val sc_default : Zarith_shim.z

val api_iv_inject_range : Zarith_shim.z option -> Zarith_shim.z option -> ival

val api_cv_inject_ival : ival -> cval

type cval_or_uninit = { cvou_flags : v_flags; cvou_val : cval }

val flags_is_included : v_flags -> v_flags -> bool

val flags_join : v_flags -> v_flags -> v_flags

val flags_narrow : v_flags -> v_flags -> v_flags

val cvou_is_included : cval_or_uninit -> cval_or_uninit -> bool

val cvou_join :
  Zarith_shim.z -> cval_or_uninit -> cval_or_uninit -> cval_or_uninit

val cvou_narrow : cval_or_uninit -> cval_or_uninit -> cval_or_uninit

val cvou_widen :
  Zarith_shim.z -> Zarith_shim.z list -> cval_or_uninit -> cval_or_uninit ->
  cval_or_uninit

val cval_of_v_scalar : v_scalar -> cval

val cval_of_vou : v_or_uninit -> cval

type base_id0 = base_id

type origin0 = origin

type base_set0 = base_set

val am_find : Zarith_shim.z -> (Zarith_shim.z * 'a1) list -> 'a1 option

val am_add :
  Zarith_shim.z -> 'a1 -> (Zarith_shim.z * 'a1) list -> (Zarith_shim.z * 'a1)
  list

val am_remove :
  Zarith_shim.z -> (Zarith_shim.z * 'a1) list -> (Zarith_shim.z * 'a1) list

val am_filter_map :
  (Zarith_shim.z -> 'a1 -> 'a2 option) -> (Zarith_shim.z * 'a1) list ->
  (Zarith_shim.z * 'a2) list

val opt_cons :
  Zarith_shim.z -> 'a1 option -> (Zarith_shim.z * 'a1) list ->
  (Zarith_shim.z * 'a1) list

val am_merge :
  (Zarith_shim.z -> 'a1 -> 'a2 -> 'a3 option) -> (Zarith_shim.z -> 'a1 -> 'a3
  option) -> (Zarith_shim.z -> 'a2 -> 'a3 option) -> (Zarith_shim.z * 'a1)
  list -> (Zarith_shim.z * 'a2) list -> (Zarith_shim.z * 'a3) list

val am_forall2 :
  (Zarith_shim.z -> 'a1 -> 'a2 -> bool) -> (Zarith_shim.z -> 'a1 -> bool) ->
  (Zarith_shim.z -> 'a2 -> bool) -> (Zarith_shim.z * 'a1) list ->
  (Zarith_shim.z * 'a2) list -> bool

type base_kind =
| BKNull
| BKGlobal
| BKLocal
| BKFormal
| BKLogic
| BKAllocated
| BKAbsolute

type base_info = { bi_kind : base_kind; bi_validity : base_validity;
                   bi_read_only : bool }

type model_env = base_id0 -> base_info

val env_validity : model_env -> base_id0 -> base_validity

val bi_is_null : base_info -> bool

val default_value : base_kind -> v_or_uninit

val default_offsetmap : base_info -> offsetmap or_bottom1

type model =
| MBottom
| MTop
| MMap of (base_id0 * offsetmap) list

val find_or_default :
  model_env -> base_id0 -> (base_id0 * offsetmap) list -> offsetmap or_bottom1

type addr_bits =
| ABTop of base_set0 * origin0
| ABMap of (base_id0 * ival_in) list

type addr_bytes = addr_bits

type size_or_top =
| SValue of Zarith_shim.z
| STop

type location = { loc_addr : addr_bits; loc_size : size_or_top }

type access_kind =
| AKRead
| AKWrite
| AKObjectPointer
| AKAnyPointer

val ival_top : ival_in

val vou_join_list : v_or_uninit list -> v_or_uninit

val addr_top_all : addr_bits -> bool

val addr_is_map : addr_bits -> bool

val loc_keys : addr_bits -> (base_id0 * ival_in) list

val find_imprecise_base :
  model_env -> (base_id0 * offsetmap) list -> base_id0 -> v_or_uninit

val find_value_base :
  model_env -> bool -> bool -> Zarith_shim.z -> (base_id0 * offsetmap) list ->
  base_id0 -> ival_in -> v_or_uninit

val m_find_indeterminate :
  model_env -> bool -> bool -> model -> location -> v_or_uninit

val default_prec : Zarith_shim.z

val default_emax : Zarith_shim.z

val neg1 : fval -> fval

val abs0 : fprec -> fval -> fval

val add1 : fprec -> fval -> fval -> fval

val sub1 : fprec -> fval -> fval -> fval

val mul1 : fprec -> fval -> fval -> fval

val div1 : fprec -> fval -> fval -> fval

val forward_comp1 : relation0 -> fval -> fval -> truth0

val forward_cast : fprec -> fprec -> fval -> fval

val cast_int_to_float0 :
  fprec -> Zarith_shim.z option -> Zarith_shim.z option -> fval

val cast_float_to_int0 :
  fprec -> bool -> Zarith_shim.z -> fval -> (Zarith_shim.z * Zarith_shim.z)
  or_bottom0

val cc_to_crel : comparison0 -> crel

val cv_extract_f64 : cval -> fval option

val cv_extract_f32 : cval -> fval option

val cv_lift_binop_f64 : (fval -> fval -> fval) -> cval -> cval -> cval

val cv_lift_binop_f32 : (fval -> fval -> fval) -> cval -> cval -> cval

val cv_add_f64 : cval -> cval -> cval

val cv_sub_f64 : cval -> cval -> cval

val cv_mul_f64 : cval -> cval -> cval

val cv_div_f64 : cval -> cval -> cval

val cv_add_f32 : cval -> cval -> cval

val cv_sub_f32 : cval -> cval -> cval

val cv_mul_f32 : cval -> cval -> cval

val cv_div_f32 : cval -> cval -> cval

val cv_forward_comp_f64 : crel -> cval -> cval -> ctruth

val cv_forward_comp_f32 : crel -> cval -> cval -> ctruth

val tag : Zarith_shim.z list -> (Zarith_shim.z * unit) list

val ls_add : Zarith_shim.z -> Zarith_shim.z list -> Zarith_shim.z list

val ii_nonbot : ival_in -> ival_in option

val lo_join :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val hi_join :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val ii_hull : ival_in -> ival_in -> ival_in

val ii_scale8 : ival_in -> ival_in

val afm :
  (Zarith_shim.z -> 'a1 -> ival_in) -> (Zarith_shim.z * 'a1) list ->
  (Zarith_shim.z * ival_in) list

val ab_bottom : addr_bits

val ab_top : addr_bits

val ab_add : base_id0 -> ival_in -> addr_bits -> addr_bits

val ab_map_ival : (ival_in -> ival_in) -> addr_bits -> addr_bits

val ab_of_bytes : addr_bytes -> addr_bits

val is_write : access_kind -> bool

val is_anyptr : access_kind -> bool

val is_empty_access : access_kind -> Zarith_shim.z -> bool

val last_valid_offset_under :
  access_kind -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val ii_is_zero : ival_in -> bool

val bounds_ok :
  access_kind -> Zarith_shim.z -> ival_in -> Zarith_shim.z -> Zarith_shim.z ->
  bool

val offset_is_in_validity :
  access_kind -> Zarith_shim.z -> base_validity -> ival_in -> bool

val is_valid_offset :
  model_env -> access_kind -> Zarith_shim.z -> base_id0 -> ival_in -> bool

val loc_is_valid : model_env -> access_kind -> location -> bool

type alarm_kind =
| AKDivisionByZero
| AKSignedOverflow
| AKShift
| AKIndexOutOfBound
| AKMemoryAccess
| AKInitialization
| AKDangling
| AKFloatToInt
| AKIsNanOrInfinite
| AKPointerComparison

val alarm_kind_index : alarm_kind -> Zarith_shim.z

val alarm_key : alarm_kind -> Zarith_shim.z -> Zarith_shim.z

type alarm_status =
| STTrue
| STFalse
| STUnknown

type alarmset =
| ASJust of (Zarith_shim.z * alarm_status) list
| ASAllBut of (Zarith_shim.z * alarm_status) list

val as_get : alarmset -> (Zarith_shim.z * alarm_status) list

val as_default : alarmset -> alarm_status

type tval = { tv_signed : bool; tv_val : cval }

type temp_map = (Zarith_shim.z * tval) list

type abs_state =
| ASBottom
| ASState of temp_map * model * alarmset

type actx = { ax_menv : model_env; ax_vars : (Zarith_shim.z * base_id0) list;
              ax_cenv : composite_env }

val engine_sc : Zarith_shim.z

val sg_of_type : type0 -> bool

val ts_status_eqb : alarm_status -> alarm_status -> bool

val ts_status_join : alarm_status -> alarm_status -> alarm_status

val ts_as_mk : alarm_status -> (Zarith_shim.z * alarm_status) list -> alarmset

val ts_norm : alarm_status -> alarm_status -> alarm_status option

val ts_as_join : alarmset -> alarmset -> alarmset

val ts_sorted_b : Zarith_shim.z list -> bool

val ts_wf_alarmset_b : alarmset -> bool

val tv_combine :
  (cval -> cval -> cval) -> Zarith_shim.z -> tval -> tval -> tval option

val tm_combine : (cval -> cval -> cval) -> temp_map -> temp_map -> temp_map

val tv_narrow : Zarith_shim.z -> tval -> tval -> tval option

val tm_narrow : temp_map -> temp_map -> temp_map

val tm_is_included : temp_map -> temp_map -> bool

val ts_bind_temp : bool -> ident -> tval -> temp_map -> temp_map

val ts_wf_ival_in_b : ival_in -> bool

val ts_wf_fval_b : Zarith_shim.z -> Zarith_shim.z -> fval -> bool

val ts_wf_ival_b : ival -> bool

val ts_ival_non_bottom_b : ival -> bool

val ts_ival_int_only_b : ival -> bool

val ts_wf_entry_b : (Zarith_shim.z * ival) -> bool

val ts_wf_cval_b : cval -> bool

val ts_wf_temps_b : temp_map -> bool

val ts_guard_cval : cval -> cval

val ts_guard_alarms : alarmset -> alarmset

val status_eqb : alarm_status -> alarm_status -> bool

val as_status_narrow : alarm_status -> alarm_status -> alarm_status option

val as_status_narrow_total : alarm_status -> alarm_status -> alarm_status

val as_none : alarmset

val as_all : alarmset

val as_singleton : alarm_status -> Zarith_shim.z -> alarmset

val as_of_default :
  alarm_status -> (Zarith_shim.z * alarm_status) list -> alarmset

val as_norm : alarm_status -> alarm_status -> alarm_status option

val as_merge :
  bool -> (alarm_status -> alarm_status -> alarm_status) -> alarmset ->
  alarmset -> alarmset

val as_combine : alarmset -> alarmset -> alarmset

val rd32 : bool -> Int.int -> Zarith_shim.z

val rd64 : bool -> Int64.int -> Zarith_shim.z

val rr : Zarith_shim.z -> bool -> bool -> cval -> cval

val bool01 : cval

val sgb : signedness -> bool

val rng_cval : Zarith_shim.z option -> Zarith_shim.z option -> cval

val cv_bounds : cval -> (Zarith_shim.z option * Zarith_shim.z option) option

val in_rng : Zarith_shim.z option -> Zarith_shim.z option -> cval -> bool

val small_pos : cval -> bool

val cmp_of : binary_operation -> comparison0 option

val b64_to_flt : float -> flt

val b32_to_flt : float32 -> flt

val fconst64 : float -> cval

val fconst32 : float32 -> cval

val of64 : (fval -> cval) -> cval -> cval

val of32 : (fval -> cval) -> cval -> cval

val ob_ok : Zarith_shim.z option -> Zarith_shim.z option -> bool

val i2f64 : cval -> cval

val i2f32 : cval -> cval

val zrange : (Zarith_shim.z * Zarith_shim.z) or_bottom0 -> cval

val f2z64 : bool -> Zarith_shim.z -> fval -> cval

val f2z32 : bool -> Zarith_shim.z -> fval -> cval

val cast_int_abs : intsize -> signedness -> bool -> bool -> cval -> cval

val abs_cast : type0 -> type0 -> cval -> cval

val cmp_bop : comparison0 -> binop

val abs_arith :
  Zarith_shim.z -> bool -> bool -> binary_operation -> cval -> cval -> cval

val arith_ok : binary_operation -> type0 -> type0 -> bool

val is_cmp : binary_operation -> bool

val fbin64 : binary_operation -> cval -> cval -> cval option

val fbin32 : binary_operation -> cval -> cval -> cval option

val shift_core :
  Zarith_shim.z -> Zarith_shim.z -> binary_operation -> bool -> bool -> bool
  -> bool -> cval -> cval -> cval

val abs_shift :
  binary_operation -> type0 -> type0 -> bool -> cval -> cval -> cval option

val ptr_max : Zarith_shim.z

val iv_in : Zarith_shim.z -> Zarith_shim.z -> ival -> bool

val offs_ok : cval -> bool

val sharp_iv : Zarith_shim.z -> ival -> ival

val sharpen : Zarith_shim.z -> cval -> cval

val ptr_add : Zarith_shim.z -> cval -> cval -> cval

val ptr_arith : Zarith_shim.z -> bool -> cval -> cval -> cval

val abs_padd :
  composite_env -> type0 -> type0 -> bool -> cval -> cval -> cval option

val abs_psub :
  composite_env -> type0 -> type0 -> bool -> cval -> cval -> cval option

val abs_binop :
  composite_env -> binary_operation -> type0 -> type0 -> bool -> cval -> cval
  -> cval option

val notb : cval -> cval

val abs_unop : unary_operation -> type0 -> bool -> cval -> cval

val al1 : alarm_kind -> Zarith_shim.z -> alarm_status -> alarmset

val al_merge : alarmset -> alarmset -> alarmset

val st_of_atruth : cval atruth -> alarm_status

val min_s : Zarith_shim.z -> Zarith_shim.z

val max_s : Zarith_shim.z -> Zarith_shim.z

val ovf_math : binary_operation -> cval -> cval -> cval

val bounded_status : Zarith_shim.z -> Zarith_shim.z -> cval -> alarm_status

val div_ovf_status : Zarith_shim.z -> cval -> cval -> alarm_status

val ovf_status :
  Zarith_shim.z -> binary_operation -> cval -> cval -> alarm_status

val nz_status : cval -> alarm_status

val arith_alarms :
  Zarith_shim.z -> signedness -> Zarith_shim.z -> binary_operation -> cval ->
  cval -> alarmset

val unop_alarms :
  Zarith_shim.z -> unary_operation -> type0 -> cval -> alarmset

val shift_status : Zarith_shim.z -> cval -> alarm_status

val shift_alarms : Zarith_shim.z -> type0 -> type0 -> cval -> alarmset

val nonneg_status : cval -> alarm_status

val shl_neg_alarms : Zarith_shim.z -> type0 -> type0 -> cval -> alarmset

val fin64 : fval -> bool

val fin32 : fval -> bool

val fin_status : cval option -> alarm_status

val binop_alarms :
  Zarith_shim.z -> binary_operation -> type0 -> type0 -> cval -> cval ->
  alarmset

val cast_alarms : Zarith_shim.z -> type0 -> type0 -> alarmset

type res0 = (cval * bool) * alarmset

val find_temp : temp_map -> ident -> bool -> cval * bool

val lv_var : actx -> ident -> cval

val addr_fold : (Zarith_shim.z * ival) list -> addr_bits

val addr_of_cval : cval -> addr_bits

val loc_of_ptr : cval -> Zarith_shim.z -> location

val chunk_info :
  memory_chunk -> ((Zarith_shim.z * intsize) * signedness) option

val read_vou : actx -> model -> cval -> Zarith_shim.z -> v_or_uninit

val read_int :
  actx -> model -> bool -> cval -> Zarith_shim.z -> intsize -> signedness ->
  cval

val read_def : actx -> model -> cval -> Zarith_shim.z -> bool

val read_status : actx -> cval -> Zarith_shim.z -> alarm_status

val read_long : actx -> model -> bool -> cval -> cval

val read_other : actx -> model -> bool -> cval -> memory_chunk -> cval * bool

val ev_read :
  actx -> Zarith_shim.z -> model -> type0 -> cval -> alarmset -> res0

val fld_ofs : composite_env -> type0 -> ident -> Zarith_shim.z option

val fld_ptr : composite_env -> type0 -> ident -> cval -> cval option

val lv_ptr : actx -> (expr -> res0) -> expr -> cval * alarmset

val binop_val :
  composite_env -> binary_operation -> type0 -> type0 -> bool -> cval -> cval
  -> cval

val ev_i : actx -> Zarith_shim.z -> temp_map -> model -> expr -> res0

val omax :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val omin :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z option

val rng_empty : Zarith_shim.z option -> Zarith_shim.z option -> bool

val inr :
  Zarith_shim.z option -> Zarith_shim.z option -> Zarith_shim.z -> bool

val clip : Zarith_shim.z option -> Zarith_shim.z option -> cval -> cval

val ne_clip : Zarith_shim.z -> cval -> cval

val bw : crel -> cval -> cval -> cval

val upd_temp :
  temp_map -> ident -> bool -> cval -> model -> alarmset -> abs_state

val red_temp :
  temp_map -> model -> alarmset -> ident -> (bool -> cval -> cval) ->
  abs_state

val is_int32 : type0 -> bool

val is_long : type0 -> bool

val as_temp : expr -> (ident * type0) option

val red_sides :
  actx -> temp_map -> model -> alarmset -> (type0 -> bool) -> type0 -> bool ->
  comparison0 -> expr -> expr -> abs_state

val bwf64 : bool -> comparison0 -> cval -> cval -> cval

val bwf32 : bool -> comparison0 -> cval -> cval -> cval

val is_f64 : type0 -> bool

val is_f32 : type0 -> bool

val red_sides_g :
  actx -> temp_map -> model -> alarmset -> (type0 -> bool) -> type0 -> (cval
  -> cval -> cval) -> (cval -> cval -> cval) -> expr -> expr -> abs_state

val red_cmp :
  actx -> bool -> binary_operation -> expr -> expr -> temp_map -> model ->
  alarmset -> abs_state

val ev_red :
  actx -> bool -> expr -> temp_map -> model -> alarmset -> abs_state

type mini_unop =
| MUnotbool
| MUnotint
| MUneg
| MUabsfloat

val mini_unop_to_clight : mini_unop -> unary_operation

type mini_binop =
| MBadd
| MBsub
| MBmul
| MBdiv
| MBmod
| MBand
| MBor
| MBxor
| MBshl
| MBshr
| MBeq
| MBne
| MBlt
| MBgt
| MBle
| MBge

val mini_binop_to_clight : mini_binop -> binary_operation

type api_var = { av_id : Zarith_shim.z; av_base : Zarith_shim.z;
                 av_size : Zarith_shim.z; av_global : bool;
                 av_read_only : bool }

val eng_base_table : api_var list -> (Zarith_shim.z * api_var) list

val api_menv : api_var list -> model_env

val api_cv_range : Zarith_shim.z -> Zarith_shim.z -> cval

type api_vkind =
| VKBottom
| VKInt
| VKFloat
| VKPointer
| VKTop

type api_obs = { ob_kind : api_vkind; ob_lo : Zarith_shim.z option;
                 ob_hi : Zarith_shim.z option; ob_signed : bool;
                 ob_init : bool }

val eng_ival_bounds :
  ival -> (Zarith_shim.z option * Zarith_shim.z option) option

val eng_summary :
  cval -> api_vkind * (Zarith_shim.z option * Zarith_shim.z option)

val api_alarm_list : alarmset -> (Zarith_shim.z * alarm_status) list

val api_alarm_is_all_but : alarmset -> bool

val api_alarm_key_site : Zarith_shim.z -> Zarith_shim.z

val api_alarm_key_kind : Zarith_shim.z -> Zarith_shim.z

type rich_slice = { rs_ofs : Zarith_shim.z; rs_count : Zarith_shim.z;
                    rs_chunk : memory_chunk; rs_sg : bool;
                    rs_val : cval_or_uninit }

type rich_offsetmap = rich_slice list

type rich_block = { rb_size : Zarith_shim.z; rb_map : rich_offsetmap }

type rich_model =
| RMBottom
| RMTop
| RMMap of Zarith_shim.z * (Zarith_shim.z * rich_block) list
   * Zarith_shim.z list

val bl_find :
  Zarith_shim.z -> (Zarith_shim.z * rich_block) list -> rich_block option

val chunk_ok : memory_chunk -> bool

val chunk_eqb : memory_chunk -> memory_chunk -> bool

val cvou_top : cval_or_uninit

val cvou_bot : cval_or_uninit

val cvou_join0 : cval_or_uninit -> cval_or_uninit -> cval_or_uninit

val cvou_widen0 :
  Zarith_shim.z list -> cval_or_uninit -> cval_or_uninit -> cval_or_uninit

val cvou_narrow0 : cval_or_uninit -> cval_or_uninit -> cval_or_uninit

val cvou_incl : cval_or_uninit -> cval_or_uninit -> bool

val reread : memory_chunk -> bool -> bool -> cval -> cval

val cvou_reread :
  memory_chunk -> bool -> bool -> cval_or_uninit -> cval_or_uninit

type func_env = (ident * function0) list

val fe_find : ident -> func_env -> function0 option

val slice_end : rich_slice -> Zarith_shim.z

val with_val : rich_slice -> cval_or_uninit -> rich_slice

val slice_has : rich_slice -> memory_chunk -> Zarith_shim.z -> bool

val cover :
  int -> rich_offsetmap -> memory_chunk -> Zarith_shim.z -> Zarith_shim.z ->
  rich_slice list option

val fold_vals : memory_chunk -> bool -> rich_slice list -> cval_or_uninit

val rom_find :
  memory_chunk -> bool -> Zarith_shim.z -> Zarith_shim.z -> rich_offsetmap ->
  cval_or_uninit option

val rs_kill : Zarith_shim.z -> Zarith_shim.z -> rich_slice -> rich_slice list

val rom_kill :
  Zarith_shim.z -> Zarith_shim.z -> rich_offsetmap -> rich_offsetmap

val rom_update_strong :
  memory_chunk -> bool -> Zarith_shim.z -> cval_or_uninit -> rich_offsetmap ->
  rich_offsetmap

val rs_weak :
  memory_chunk -> bool -> Zarith_shim.z -> Zarith_shim.z -> cval_or_uninit ->
  rich_slice -> rich_slice list

val rom_update_weak :
  memory_chunk -> bool -> Zarith_shim.z -> Zarith_shim.z -> cval_or_uninit ->
  rich_offsetmap -> rich_offsetmap

val covered_val : rich_offsetmap -> rich_slice -> cval_or_uninit option

val geom_covers : rich_offsetmap -> rich_slice -> bool

val merge_new :
  (cval_or_uninit -> cval_or_uninit -> cval_or_uninit) -> rich_offsetmap ->
  rich_slice -> rich_slice list

val merge_old :
  (cval_or_uninit -> cval_or_uninit -> cval_or_uninit) -> rich_offsetmap ->
  rich_offsetmap -> rich_slice -> rich_slice list

val rom_merge :
  (cval_or_uninit -> cval_or_uninit -> cval_or_uninit) -> rich_offsetmap ->
  rich_offsetmap -> rich_offsetmap

val rom_join : rich_offsetmap -> rich_offsetmap -> rich_offsetmap

val rom_widen :
  Zarith_shim.z list -> rich_offsetmap -> rich_offsetmap -> rich_offsetmap

val rom_incl : rich_offsetmap -> rich_offsetmap -> bool

val rom_narrow : rich_offsetmap -> rich_offsetmap -> rich_offsetmap

val cv_may_bases : Zarith_shim.z list -> cval -> bool

val cvou_mark : Zarith_shim.z list -> cval_or_uninit -> cval_or_uninit

val rom_mark_esc : Zarith_shim.z list -> rich_offsetmap -> rich_offsetmap

val rs_copy_shift :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> rich_slice -> rich_slice
  list

val rom_copy_slice :
  Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> rich_offsetmap ->
  rich_offsetmap -> rich_offsetmap

val iv_range : ival -> (Zarith_shim.z * Zarith_shim.z) option

val one_base : (Zarith_shim.z * ival) list -> bool

val bl_map :
  (Zarith_shim.z -> rich_block -> rich_block) -> (Zarith_shim.z * rich_block)
  list -> (Zarith_shim.z * rich_block) list

val rb_clear : rich_block -> rich_block

val rm_havoc : rich_model -> rich_model

val rm_read :
  memory_chunk -> bool -> rich_model -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> cval_or_uninit

val rm_read1 :
  memory_chunk -> bool -> rich_model -> (Zarith_shim.z * ival) ->
  cval_or_uninit

val rm_load : memory_chunk -> bool -> cval -> rich_model -> cval_or_uninit

val store_block :
  memory_chunk -> bool -> (Zarith_shim.z * ival) list -> cval_or_uninit ->
  Zarith_shim.z -> rich_block -> rich_block

val rm_store :
  memory_chunk -> bool -> cval -> cval_or_uninit -> rich_model -> rich_model

val kill_block :
  (Zarith_shim.z * ival) list -> Zarith_shim.z -> Zarith_shim.z -> rich_block
  -> rich_block

val rm_kill : cval -> Zarith_shim.z -> rich_model -> rich_model

val ptr_singleton : cval -> (Zarith_shim.z * Zarith_shim.z) option

val rm_copy_slice : cval -> cval -> Zarith_shim.z -> rich_model -> rich_model

val access_ok1 :
  Zarith_shim.z -> (Zarith_shim.z * rich_block) list -> (Zarith_shim.z * ival)
  -> bool

val rm_access_ok : Zarith_shim.z -> cval -> rich_model -> bool

val rm_alloc : Zarith_shim.z -> rich_model -> rich_model

val rm_free : Zarith_shim.z list -> rich_model -> rich_model

val zl_eqb : Zarith_shim.z list -> Zarith_shim.z list -> bool

val dead_meet : Zarith_shim.z list -> Zarith_shim.z list -> Zarith_shim.z list

val bl_merge1 :
  (rich_offsetmap -> rich_offsetmap -> rich_offsetmap) ->
  (Zarith_shim.z * rich_block) list -> (Zarith_shim.z * rich_block) ->
  (Zarith_shim.z * rich_block) list

val bl_merge :
  (rich_offsetmap -> rich_offsetmap -> rich_offsetmap) ->
  (Zarith_shim.z * rich_block) list -> (Zarith_shim.z * rich_block) list ->
  (Zarith_shim.z * rich_block) list

val rm_merge :
  (rich_offsetmap -> rich_offsetmap -> rich_offsetmap) -> rich_model ->
  rich_model -> rich_model

val rm_join : rich_model -> rich_model -> rich_model

val rm_widen : Zarith_shim.z list -> rich_model -> rich_model -> rich_model

val bl_narrow1 :
  (Zarith_shim.z * rich_block) list -> (Zarith_shim.z * rich_block) ->
  Zarith_shim.z * rich_block

val bl_narrow :
  (Zarith_shim.z * rich_block) list -> (Zarith_shim.z * rich_block) list ->
  (Zarith_shim.z * rich_block) list

val rm_narrow : rich_model -> rich_model -> rich_model

val bl_incl1 :
  (Zarith_shim.z * rich_block) list -> (Zarith_shim.z * rich_block) -> bool

val rm_incl : rich_model -> rich_model -> bool

val encode_key : Zarith_shim.z -> Zarith_shim.z

val mask_prefix : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

val match_prefix : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> bool

val branch_bit : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

type 'v ptree =
| Empty0
| Leaf of Zarith_shim.z * 'v
| Branch of Zarith_shim.z * Zarith_shim.z * 'v ptree * 'v ptree

val pt_find_aux : Zarith_shim.z -> Zarith_shim.z -> 'a1 ptree -> 'a1 option

val pt_find : Zarith_shim.z -> 'a1 ptree -> 'a1 option

val pt_empty : 'a1 ptree

val pt_is_empty : 'a1 ptree -> bool

val mk_branch_hc :
  ('a1 ptree -> 'a1 ptree) -> Zarith_shim.z -> Zarith_shim.z -> 'a1 ptree ->
  'a1 ptree -> 'a1 ptree

val join_ne_hc :
  ('a1 ptree -> 'a1 ptree) -> Zarith_shim.z -> 'a1 ptree -> Zarith_shim.z ->
  'a1 ptree -> 'a1 ptree

val join_opt_hc :
  ('a1 ptree -> 'a1 ptree) -> Zarith_shim.z -> 'a1 ptree -> Zarith_shim.z ->
  'a1 ptree -> 'a1 ptree

val pt_add_aux :
  ('a1 ptree -> 'a1 ptree) -> Zarith_shim.z -> Zarith_shim.z -> 'a1 -> 'a1
  ptree -> 'a1 ptree

val pt_add_hc :
  ('a1 ptree -> 'a1 ptree) -> Zarith_shim.z -> 'a1 -> 'a1 ptree -> 'a1 ptree

val pt_remove_aux :
  ('a1 ptree -> 'a1 ptree) -> Zarith_shim.z -> Zarith_shim.z -> 'a1 ptree ->
  'a1 ptree

val pt_remove_hc :
  ('a1 ptree -> 'a1 ptree) -> Zarith_shim.z -> 'a1 ptree -> 'a1 ptree

val pt_replace_aux :
  ('a1 ptree -> 'a1 ptree) -> ('a1 option -> 'a1 option) -> Zarith_shim.z ->
  Zarith_shim.z -> 'a1 ptree -> 'a1 ptree

val pt_replace_hc :
  ('a1 ptree -> 'a1 ptree) -> ('a1 option -> 'a1 option) -> Zarith_shim.z ->
  'a1 ptree -> 'a1 ptree

val pt_filter_map_hc :
  ('a2 ptree -> 'a2 ptree) -> (Zarith_shim.z -> 'a1 -> 'a2 option) -> 'a1
  ptree -> 'a2 ptree

val pt_mapi_hc :
  ('a2 ptree -> 'a2 ptree) -> (Zarith_shim.z -> 'a1 -> 'a2) -> 'a1 ptree ->
  'a2 ptree

val pt_map_hc :
  ('a2 ptree -> 'a2 ptree) -> ('a1 -> 'a2) -> 'a1 ptree -> 'a2 ptree

val pt_fold : (Zarith_shim.z -> 'a1 -> 'a2 -> 'a2) -> 'a1 ptree -> 'a2 -> 'a2

val pt_to_list_acc :
  'a1 ptree -> (Zarith_shim.z * 'a1) list -> (Zarith_shim.z * 'a1) list

val pt_to_list : 'a1 ptree -> (Zarith_shim.z * 'a1) list

val pt_generic_merge_hc :
  ('a3 ptree -> 'a3 ptree) -> ('a1 ptree -> 'a2 ptree -> 'a3 ptree option) ->
  ('a1 ptree -> 'a3 ptree) -> ('a2 ptree -> 'a3 ptree) -> (Zarith_shim.z ->
  'a1 -> 'a2 -> 'a3 option) -> 'a1 ptree -> 'a2 ptree -> 'a3 ptree

val pt_join_hc :
  ('a1 ptree -> 'a1 ptree) -> ('a1 ptree -> 'a1 ptree -> bool) -> ('a1 -> 'a1
  -> bool) -> (Zarith_shim.z -> 'a1 -> 'a1 -> 'a1) -> 'a1 ptree -> 'a1 ptree
  -> 'a1 ptree

val pt_inter_hc :
  ('a1 ptree -> 'a1 ptree) -> ('a1 ptree -> 'a1 ptree -> bool) -> ('a1 -> 'a1
  -> bool) -> (Zarith_shim.z -> 'a1 -> 'a1 -> 'a1 option) -> 'a1 ptree -> 'a1
  ptree -> 'a1 ptree

val pt_widen_hc :
  ('a1 ptree -> 'a1 ptree) -> ('a1 ptree -> 'a1 ptree -> bool) -> ('a1 -> 'a1
  -> bool) -> (Zarith_shim.z -> 'a1 -> 'a1 -> 'a1) -> 'a1 ptree -> 'a1 ptree
  -> 'a1 ptree

type pred_mode =
| Pred_Universal
| Pred_Existential

type fast_decision =
| FD_True
| FD_False
| FD_Unknown

val combine_mode : pred_mode -> bool -> bool -> bool

val pt_binary_predicate :
  pred_mode -> ('a1 ptree -> 'a2 ptree -> fast_decision) -> (Zarith_shim.z ->
  'a1 -> 'a2 -> bool) -> ('a1 ptree -> bool) -> ('a2 ptree -> bool) -> 'a1
  ptree -> 'a2 ptree -> bool

val decide_fast_inclusion :
  ('a1 ptree -> 'a1 ptree -> bool) -> 'a1 ptree -> 'a1 ptree -> fast_decision

val pt_is_included :
  ('a1 ptree -> 'a1 ptree -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 ->
  bool) -> 'a1 ptree -> 'a1 ptree -> bool

val pt_equal :
  ('a1 ptree -> 'a1 ptree -> bool) -> ('a1 -> 'a1 -> bool) -> ('a1 -> 'a1 ->
  bool) -> 'a1 ptree -> 'a1 ptree -> bool

type pset = unit ptree

val ps_empty : pset

val ps_is_empty : pset -> bool

val ps_add_hc : (pset -> pset) -> Zarith_shim.z -> pset -> pset

val ps_remove_hc : (pset -> pset) -> Zarith_shim.z -> pset -> pset

val ps_union_hc :
  (pset -> pset) -> (pset -> pset -> bool) -> pset -> pset -> pset

val ps_fold : (Zarith_shim.z -> 'a1 -> 'a1) -> pset -> 'a1 -> 'a1

val ps_elements : pset -> Zarith_shim.z list

type var_id = Zarith_shim.z

val prec64 : Zarith_shim.z

val emax64 : Zarith_shim.z

type fval64 = fval

type var_kind =
| VKInt0
| VKFloat0

val var_kind_eqb : var_kind -> var_kind -> bool

type operation =
| OpAdd
| OpSub

type oct_rel_op =
| RLt
| RLe
| RGt
| RGe
| REq
| RNe

val invert_rel_op : oct_rel_op -> oct_rel_op

type 'a oct_result =
| OBot
| OVal of 'a

type var_pair = { vp_fst : var_id; vp_snd : var_id }

val make_pair : var_id -> var_id -> (var_pair * bool) option

type oct_val =
| OVInt of itv
| OVFloat of fval64

val ov_kind : oct_val -> var_kind

val itv_is_top : itv -> bool

val fval_is_top : fval64 -> bool

val ov_top : var_kind -> oct_val

val ov_is_top : oct_val -> bool

type diamond = { d_add : oct_val; d_sub : oct_val }

val diamond_kind : diamond -> var_kind

val opt_Z_eqb : Zarith_shim.z option -> Zarith_shim.z option -> bool

val itv_eqb0 : itv -> itv -> bool

val fval_eqb : fval64 -> fval64 -> bool

val ov_eqb : oct_val -> oct_val -> bool

val diamond_eqb : diamond -> diamond -> bool

type bit_ranges = (Zarith_shim.z * Zarith_shim.z) list option

type omz_map = bit_ranges ptree

type oct_mzone =
| OMZTop
| OMZMap of omz_map

type oct_vdep = { vd_var : var_id; vd_data : oct_mzone;
                  vd_indirect : oct_mzone }

type oct_row = diamond ptree

type oct_map = oct_row ptree

type itv_map = oct_val ptree

type rel_map = pset ptree

type dep_map = pset ptree

type vdep_map = oct_vdep ptree

type oct_entry = { oe_pair : var_pair; oe_diamond : diamond }

type itv_entry = { ie_var : var_id; ie_val : oct_val }

type oct_state = { os_octs : oct_map; os_itvs : itv_map; os_rels : rel_map;
                   os_deps : dep_map }

type oct_hc_hooks = { hc_intern_row : (oct_row -> oct_row);
                      hc_fast_eq_row : (oct_row -> oct_row -> bool);
                      hc_val_eq_diam : (diamond -> diamond -> bool);
                      hc_intern_oct : (oct_map -> oct_map);
                      hc_fast_eq_oct : (oct_map -> oct_map -> bool);
                      hc_intern_itv : (itv_map -> itv_map);
                      hc_fast_eq_itv : (itv_map -> itv_map -> bool);
                      hc_val_eq_ov : (oct_val -> oct_val -> bool);
                      hc_intern_pset : (pset -> pset);
                      hc_fast_eq_pset : (pset -> pset -> bool);
                      hc_intern_pmap : (pset ptree -> pset ptree);
                      hc_fast_eq_pmap : (pset ptree -> pset ptree -> bool);
                      hc_intern_omz : (omz_map -> omz_map);
                      hc_fast_eq_omz : (omz_map -> omz_map -> bool);
                      hc_val_eq_br : (bit_ranges -> bit_ranges -> bool);
                      hc_intern_vdep : (vdep_map -> vdep_map);
                      hc_fast_eq_vdep : (vdep_map -> vdep_map -> bool);
                      hc_val_eq_vdep : (oct_vdep -> oct_vdep -> bool) }

val oct_hc_default : oct_hc_hooks

val oct_find : var_pair -> oct_state -> diamond option

val itv_find : var_id -> oct_state -> oct_val option

val rel_find_set : var_id -> oct_state -> pset

val rel_find : var_id -> oct_state -> var_id list

val oct_entries : oct_state -> oct_entry list

val itv_entries : oct_state -> itv_entry list

val ov_is_included : oct_val -> oct_val -> bool

val ov_join : oct_val -> oct_val -> oct_val

val fval_narrow_real : fval64 -> fval64 -> fval64 oct_result

val ov_narrow : oct_val -> oct_val -> oct_val oct_result

val ov_widen : Zarith_shim.z list -> oct_val -> oct_val -> oct_val

val ov_neg : oct_val -> oct_val

val fval_add_real : fval64 -> fval64 -> fval64

val fval_sub_real : fval64 -> fval64 -> fval64

val ov_add : oct_val -> oct_val -> oct_val

val ov_sub : oct_val -> oct_val -> oct_val

val ov_singleton_int : Zarith_shim.z -> oct_val

val ov_range_int : Zarith_shim.z option -> Zarith_shim.z option -> oct_val

val diamond_top : var_kind -> diamond

val diamond_is_top : diamond -> bool

val diamond_make : operation -> oct_val -> diamond

val diamond_swap : bool -> diamond -> diamond

val diamond_is_included : diamond -> diamond -> bool

val diamond_join : diamond -> diamond -> diamond

val diamond_narrow : diamond -> diamond -> diamond oct_result

val diamond_widen : Zarith_shim.z list -> diamond -> diamond -> diamond

val diamond_from_intervals : oct_val -> oct_val -> diamond

val diamond_transitive : diamond -> diamond -> diamond oct_result

val pt_narrow_hc :
  ('a1 ptree -> 'a1 ptree) -> ('a1 ptree -> 'a1 ptree -> bool) -> ('a1 -> 'a1
  -> bool) -> (Zarith_shim.z -> 'a1 -> 'a1 -> 'a1 oct_result) -> 'a1 ptree ->
  'a1 ptree -> 'a1 ptree oct_result

val rel_add_edge_hc : oct_hc_hooks -> var_id -> var_id -> rel_map -> rel_map

val rel_remove_edge_hc :
  oct_hc_hooks -> var_id -> var_id -> rel_map -> rel_map

val oct_insert_hc : oct_hc_hooks -> var_pair -> diamond -> oct_map -> oct_map

val oct_remove_entry_hc :
  oct_hc_hooks -> var_id -> var_id -> oct_map -> oct_map

val rels_from_octs_hc : oct_hc_hooks -> oct_map -> rel_map

val oct_top : oct_state

val oct_set_interval_hc :
  oct_hc_hooks -> var_id -> oct_val -> oct_state -> oct_state

val oct_narrow_interval_hc :
  oct_hc_hooks -> var_id -> oct_val -> oct_state -> oct_state oct_result

val oct_narrow_interval :
  var_id -> oct_val -> oct_state -> oct_state oct_result

val oct_add_diamond_nosat_hc :
  oct_hc_hooks -> var_pair -> diamond -> oct_state -> oct_state oct_result

val oct_related_diamonds_aux :
  var_id -> var_id list -> oct_state -> (var_id * diamond) list

val oct_related_diamonds : var_id -> oct_state -> (var_id * diamond) list

val oct_saturate_list_hc :
  oct_hc_hooks -> var_id -> diamond -> (var_id * diamond) list -> oct_state ->
  oct_state oct_result

val oct_add_diamond_hc :
  oct_hc_hooks -> bool -> var_id -> var_id -> diamond -> oct_state ->
  oct_state oct_result

val oct_add_hc :
  oct_hc_hooks -> bool -> var_id -> var_id -> operation -> oct_val ->
  oct_state -> oct_state oct_result

val diamond_le_refl : diamond -> diamond -> bool

val ov_le_refl : oct_val -> oct_val -> bool

val oct_row_included_hc : oct_hc_hooks -> oct_row -> oct_row -> bool

val oct_is_included_hc : oct_hc_hooks -> oct_state -> oct_state -> bool

val oct_is_included : oct_state -> oct_state -> bool

val infer_row_with_other_hc :
  oct_hc_hooks -> (diamond -> diamond -> diamond) -> bool -> oct_state ->
  var_id -> oct_row -> oct_row

val infer_octs_with_other_hc :
  oct_hc_hooks -> (diamond -> diamond -> diamond) -> bool -> oct_state ->
  oct_map -> oct_map

val oct_diamond_comb_opt :
  oct_hc_hooks -> (diamond -> diamond -> diamond) -> diamond -> diamond ->
  diamond option

val merge_row_join_like_hc :
  oct_hc_hooks -> (diamond -> diamond -> diamond) -> bool -> oct_state ->
  oct_state -> var_id -> oct_row -> oct_row -> oct_row option

val merge_octs_join_like_hc :
  oct_hc_hooks -> (diamond -> diamond -> diamond) -> bool -> oct_state ->
  oct_state -> oct_map

val oct_ov_comb_opt :
  oct_hc_hooks -> (oct_val -> oct_val -> oct_val) -> oct_val -> oct_val ->
  oct_val option

val merge_itvs_join_like_hc :
  oct_hc_hooks -> (oct_val -> oct_val -> oct_val) -> itv_map -> itv_map ->
  itv_map

val dep_union_hc : oct_hc_hooks -> dep_map -> dep_map -> dep_map

val oct_join_hc : oct_hc_hooks -> bool -> oct_state -> oct_state -> oct_state

val oct_join : bool -> oct_state -> oct_state -> oct_state

val oct_widen_hc :
  oct_hc_hooks -> bool -> Zarith_shim.z list -> oct_state -> oct_state ->
  oct_state

val oct_widen :
  bool -> Zarith_shim.z list -> oct_state -> oct_state -> oct_state

val merge_octs_narrow_hc :
  oct_hc_hooks -> oct_map -> oct_map -> oct_map oct_result

val merge_itvs_narrow_hc :
  oct_hc_hooks -> itv_map -> itv_map -> itv_map oct_result

val oct_narrow_hc :
  oct_hc_hooks -> oct_state -> oct_state -> oct_state oct_result

val oct_narrow : oct_state -> oct_state -> oct_state oct_result

val oct_forget_var_hc : oct_hc_hooks -> var_id -> oct_state -> oct_state

val comparison_range : oct_rel_op -> Zarith_shim.z -> itv

val eval_rel_op_Z_bool : oct_rel_op -> Zarith_shim.z -> Zarith_shim.z -> bool

val ov_narrow_or_left : oct_val -> oct_val -> oct_val

val oct_eval_add : var_id -> var_id -> var_kind -> oct_state -> oct_val

val oct_eval_sub : var_id -> var_id -> var_kind -> oct_state -> oct_val

val oct_infer_var_aux :
  var_kind -> oct_val -> (var_id * diamond) list -> oct_state -> oct_val

val oct_infer_var_interval : var_id -> var_kind -> oct_state -> oct_val

val oct_assume_double_hc :
  oct_hc_hooks -> var_id -> oct_rel_op -> Zarith_shim.z -> oct_state ->
  oct_state oct_result

val oct_assume_rel_hc :
  oct_hc_hooks -> bool -> var_id -> var_id -> operation -> oct_rel_op ->
  Zarith_shim.z -> oct_state -> oct_state oct_result

val oct_assume_cmp_hc :
  oct_hc_hooks -> bool -> var_id -> var_id -> oct_rel_op -> oct_state ->
  oct_state oct_result

val oct_assume_cmp :
  bool -> var_id -> var_id -> oct_rel_op -> oct_state -> oct_state oct_result

val oct_assign_unknown_hc : oct_hc_hooks -> var_id -> oct_state -> oct_state

val oct_assign_unknown : var_id -> oct_state -> oct_state

val oct_assign_const_hc :
  oct_hc_hooks -> var_id -> oct_val -> oct_state -> oct_state

val oct_assign_const : var_id -> oct_val -> oct_state -> oct_state

val diamond_self_shift : bool -> bool -> oct_val -> diamond -> diamond

val oct_self_shift_col_hc :
  oct_hc_hooks -> var_id -> bool -> oct_val -> var_id -> oct_map -> oct_map

val oct_self_shift_octs_hc :
  oct_hc_hooks -> var_id -> bool -> oct_val -> oct_state -> oct_map

val oct_assign_self_shift_hc :
  oct_hc_hooks -> var_id -> bool -> oct_val -> oct_state -> oct_state

val oct_assign_copy_offset_hc :
  oct_hc_hooks -> bool -> var_id -> var_id -> bool -> oct_val -> oct_state ->
  oct_state oct_result

val oct_assign_copy_offset :
  bool -> var_id -> var_id -> bool -> oct_val -> oct_state -> oct_state
  oct_result

val int_min_bound : Zarith_shim.z -> bool -> Zarith_shim.z

val int_max_bound : Zarith_shim.z -> bool -> Zarith_shim.z

val itv_fits_bounds : Zarith_shim.z -> bool -> itv -> bool

val oct_assign_int_checked_hc :
  oct_hc_hooks -> bool -> Zarith_shim.z -> bool -> var_id -> var_id -> bool ->
  Zarith_shim.z -> oct_state -> oct_state oct_result

val oct_assign_int_checked :
  bool -> Zarith_shim.z -> bool -> var_id -> var_id -> bool -> Zarith_shim.z
  -> oct_state -> oct_state oct_result

val kind_int : var_kind -> bool

val int_only_b : oct_state -> bool

val op_forget : ident -> oct_state -> oct_state

val op_const : ident -> Zarith_shim.z -> oct_state -> oct_state

val op_copy : ident -> ident -> oct_state -> oct_state

val op_lin : ident -> ident -> Zarith_shim.z -> oct_state -> oct_state

type lin =
| LNone
| LConst of Zarith_shim.z
| LCopy of ident
| LLin of ident * Zarith_shim.z

val is_si : type0 -> bool

val lin_of : expr -> lin

val op_assign : ident -> expr -> oct_state -> oct_state

val rel_of : binary_operation -> (oct_rel_op * comparison0) option

val op_guard : bool -> expr -> oct_state -> oct_state option

val int1 : cval -> bool

val ord_ok : Zarith_shim.z option -> Zarith_shim.z option -> bool

val op_push : ident -> temp_map -> oct_state -> oct_state

val op_pull : ident -> oct_state -> temp_map -> temp_map

val itv_to_si_cval : itv -> cval option

val op_eval_add : ident -> ident -> oct_state -> cval option

val op_eval_sub : ident -> ident -> oct_state -> cval option

val op_join : oct_state -> oct_state -> oct_state

val op_widen : Zarith_shim.z list -> oct_state -> oct_state -> oct_state

val op_narrow : oct_state -> oct_state -> oct_state option

val op_incl : oct_state -> oct_state -> bool

type rstate =
| RBot
| RSt of temp_map * rich_model * oct_state

val p62 : Zarith_shim.z

val psub_pp : Zarith_shim.z -> bool -> cval -> cval -> cval option

val no_null : (Zarith_shim.z * ival) list -> bool

val keys_disjoint :
  (Zarith_shim.z * ival) list -> (Zarith_shim.z * ival) list -> bool

val is_null : (Zarith_shim.z * ival) list -> bool

val ucmp_itv :
  comparison0 -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z ->
  Zarith_shim.z -> bool option

val diff_blocks_res : comparison0 -> bool option

val ptr_cmp : comparison0 -> cval -> cval -> bool option

val rbinop :
  composite_env -> binary_operation -> type0 -> type0 -> bool -> cval -> cval
  -> cval

val rbinop_oct :
  oct_state -> binary_operation -> expr -> expr -> bool -> cval -> cval

val rread : Zarith_shim.z -> rich_model -> type0 -> cval -> alarmset -> res0

val rev :
  actx -> Zarith_shim.z -> temp_map -> rich_model -> oct_state -> expr -> res0

val rev_expr :
  actx -> Zarith_shim.z -> temp_map -> rich_model -> oct_state -> expr -> res0

val rev_lval :
  actx -> Zarith_shim.z -> temp_map -> rich_model -> oct_state -> expr ->
  cval * alarmset

val lv_full : actx -> expr -> bool

val top_st : rstate

val rst_join : rstate -> rstate -> rstate

val rst_widen : Zarith_shim.z list -> rstate -> rstate -> rstate

val rst_incl : rstate -> rstate -> bool

val rstate_narrow : rstate -> rstate -> rstate

type rout = { ro_norm : rstate; ro_brk : rstate; ro_cont : rstate;
              ro_ret : rstate; ro_rv : cval; ro_rdef : bool; ro_al : 
              alarmset }

val out_norm : rstate -> alarmset -> rout

val out_top : rout

val out_join : rout -> rout -> rout

val out_seq : rout -> rout -> rout

val rt_set :
  actx -> Zarith_shim.z -> ident -> expr -> rstate -> rstate * alarmset

val store_val :
  actx -> type0 -> bool -> cval -> bool -> cval -> rich_model -> rich_model

val rt_assign :
  actx -> Zarith_shim.z -> expr -> expr -> rstate -> rstate * alarmset

val cond_dead : bool -> type0 -> cval -> bool

val red_tm : actx -> bool -> expr -> temp_map -> temp_map option

val push_e : expr -> temp_map -> oct_state -> oct_state

val guard_push : expr -> temp_map -> oct_state -> oct_state

val pull_list : temp_map -> oct_state -> temp_map -> temp_map

val rt_guard : actx -> Zarith_shim.z -> bool -> expr -> rstate -> rstate

type rcfg = { cf_cenv : composite_env;
              cf_gvars : (Zarith_shim.z * base_id0) list; cf_funcs : 
              func_env; cf_hints : Zarith_shim.z list; cf_iter : int;
              cf_delay : int }

type rctx = { rc_cfg : rcfg; rc_ax : actx; rc_ret : type0 }

type chandler =
  function0 -> (cval * bool) list -> rich_model ->
  (rich_model * (cval * bool)) * alarmset

val call_target : func_env -> expr -> function0 option

val rev_args :
  actx -> Zarith_shim.z -> temp_map -> rich_model -> oct_state -> expr list ->
  type0 list -> (cval * bool) list

val args_al :
  actx -> Zarith_shim.z -> temp_map -> rich_model -> oct_state -> expr list ->
  alarmset

val call_res :
  func_env -> chandler -> actx -> Zarith_shim.z -> temp_map -> rich_model ->
  oct_state -> expr -> expr list -> (rich_model * (cval * bool)) * alarmset

val call_sg : func_env -> expr -> bool

val call_bind :
  ident option -> bool -> (rich_model * (cval * bool)) -> temp_map ->
  oct_state -> rstate

val call_fin :
  ident option -> bool -> temp_map -> oct_state -> alarmset ->
  ((rich_model * (cval * bool)) * alarmset) -> rstate * alarmset

val rt_call :
  rctx -> chandler -> Zarith_shim.z -> ident option -> expr -> expr list ->
  rstate -> rstate * alarmset

val out_al : alarmset -> rout -> rout

val st_al : actx -> Zarith_shim.z -> expr -> rstate -> alarmset

val rt_return : actx -> Zarith_shim.z -> type0 -> expr -> rstate -> rout

val loop_search :
  (rstate -> rstate) -> Zarith_shim.z list -> int -> int -> rstate -> rstate

val drop_oct : rstate -> rstate

val loop_narrow : (rstate -> rstate) -> rstate -> int -> rstate -> rstate

val loop_inv :
  (rstate -> rstate) -> Zarith_shim.z list -> int -> int -> rstate -> rstate

val lc : rout -> rstate

val loop_out : rout -> rout -> rout

val loop_k :
  (rstate -> rout) -> (rstate -> rout) -> Zarith_shim.z list -> int -> int ->
  rstate -> rout

val seq_k : rout -> (rstate -> rout) -> rout

val ls_has_default : labeled_statements -> bool

val zrange0 : Zarith_shim.z -> int -> Zarith_shim.z list

val sw_covered : Zarith_shim.z -> Zarith_shim.z -> labeled_statements -> bool

val sw_range :
  actx -> Zarith_shim.z -> expr -> rstate -> (Zarith_shim.z * Zarith_shim.z)
  option

val sw_entry :
  rstate -> (Zarith_shim.z * Zarith_shim.z) option -> labeled_statements ->
  Zarith_shim.z option -> rstate

val sw_out : rout -> rstate -> rout

val rt_stmt : rctx -> chandler -> Zarith_shim.z -> statement -> rstate -> rout

val rt_ls :
  rctx -> chandler -> Zarith_shim.z -> (Zarith_shim.z option -> rstate) ->
  labeled_statements -> rstate -> rout

val rich_menv : model_env

val wf_vars_b : (Zarith_shim.z * base_id0) list -> bool

val alloc_vars :
  composite_env -> (ident * type0) list -> rich_model ->
  (Zarith_shim.z * base_id0) list -> Zarith_shim.z list ->
  rich_model * ((Zarith_shim.z * base_id0) list * Zarith_shim.z list)

val fn_ok : func_env -> function0 -> bool

val bind_params :
  (ident * type0) list -> (cval * bool) list -> temp_map -> temp_map

val fun_fallback : (rich_model * (cval * bool)) * alarmset

val is_bot : rstate -> bool

val fun_exit :
  Zarith_shim.z list -> rout -> (rich_model * (cval * bool)) * alarmset

val fun_run :
  rcfg -> chandler -> function0 -> (cval * bool) list ->
  (rich_model * ((Zarith_shim.z * base_id0) list * Zarith_shim.z list)) ->
  (rich_model * (cval * bool)) * alarmset

val rt_fun_body : rcfg -> chandler -> chandler

val rt_fun : rcfg -> int -> chandler

type rtype =
| RTvoid
| RTi8
| RTu8
| RTi16
| RTu16
| RTi32
| RTu32
| RTi64
| RTu64
| RTf32
| RTf64
| RTptr of rtype
| RTarray of rtype * Zarith_shim.z
| RTstruct of Zarith_shim.z
| RTunion of Zarith_shim.z

val rtype_to_clight : rtype -> type0

type rexpr =
| REint of Zarith_shim.z * rtype
| REfloat of Zarith_shim.z * rtype
| REtemp of Zarith_shim.z * rtype
| REvar of Zarith_shim.z * rtype
| REderef of rexpr * rtype
| REaddrof of rexpr * rtype
| REfield of rexpr * Zarith_shim.z * rtype
| REunop of mini_unop * rexpr * rtype
| REbinop of mini_binop * rexpr * rexpr * rtype
| REcast of rexpr * rtype
| REindex of rexpr * rexpr * rtype

val rconst_int : Zarith_shim.z -> rtype -> expr

val rconst_float : Zarith_shim.z -> rtype -> expr

val rexpr_to_clight : rexpr -> expr

type rstmt =
| RSskip
| RSassign of rexpr * rexpr
| RSset of Zarith_shim.z * rexpr
| RScall of Zarith_shim.z option * Zarith_shim.z * rexpr list
| RSseq of rstmt * rstmt
| RSif of rexpr * rstmt * rstmt
| RSloop of rstmt * rstmt
| RSwhile of rexpr * rstmt
| RSdowhile of rexpr * rstmt
| RSfor of rstmt * rexpr * rstmt * rstmt
| RSbreak
| RScontinue
| RSreturn of rexpr option
| RSswitch of rexpr * rcases
and rcases =
| RCnil
| RCcons of Zarith_shim.z option * rstmt * rcases

val sig_find : ident -> (ident * type0) list -> type0 option

val rcallee : (ident * type0) list -> Zarith_shim.z -> expr

val rstmt_to_clight : (ident * type0) list -> rstmt -> statement

val rcases_to_clight : (ident * type0) list -> rcases -> labeled_statements

type rich_comp = { cd_id : Zarith_shim.z; cd_union : bool;
                   cd_members : (Zarith_shim.z * rtype) list }

type rich_fun = { rf_id : Zarith_shim.z; rf_ret : rtype;
                  rf_params : (Zarith_shim.z * rtype) list;
                  rf_vars : (Zarith_shim.z * rtype) list;
                  rf_temps : (Zarith_shim.z * rtype) list; rf_body : 
                  rstmt }

type rich_prog = { rp_comps : rich_comp list; rp_funs : rich_fun list;
                   rp_main : Zarith_shim.z }

val rdecls : (Zarith_shim.z * rtype) list -> (ident * type0) list

val rich_sig : rich_fun -> ident * type0

val rich_sigs : rich_prog -> (ident * type0) list

val rich_function : (ident * type0) list -> rich_fun -> function0

val rich_funcs : rich_prog -> func_env

val rich_types : rich_prog -> composite_definition list

val rich_cenv : rich_prog -> composite_env option

type rich_params = { rq_hints : Zarith_shim.z list; rq_iter : Zarith_shim.z;
                     rq_delay : Zarith_shim.z; rq_depth : Zarith_shim.z }

val rich_cfg : rich_params -> composite_env -> func_env -> rcfg

val norepet_b : ident list -> bool

val rich_next : func_env -> Zarith_shim.z

val rich_args : (Zarith_shim.z * Zarith_shim.z) list -> (cval * bool) list

type rich_res = (rich_model * (cval * bool)) * alarmset

val rich_analyze :
  rich_params -> rich_prog -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z)
  list -> rich_res

val rich_main : rich_params -> rich_prog -> rich_res

val rich_ret_cval : rich_res -> cval

val rich_ret_defined : rich_res -> bool

val rich_no_return : rich_res -> bool

val rich_mem_top : rich_res -> bool

val rich_ret_obs : bool -> rich_res -> api_obs

val rich_ret_signed : rich_prog -> Zarith_shim.z -> bool

val rich_alarms : rich_res -> (Zarith_shim.z * alarm_status) list

val rich_alarms_all_but : rich_res -> bool

val rich_alarm_key_site : Zarith_shim.z -> Zarith_shim.z

val rich_alarm_key_kind : Zarith_shim.z -> Zarith_shim.z

val rich_alarm_kinds : rich_res -> Zarith_shim.z list

val rich_exported_ops : Zarith_shim.z
