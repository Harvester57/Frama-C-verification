
val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list



val eqb : bool -> bool -> bool

module Nat :
 sig
  val leb : int -> int -> bool

  val ltb : int -> int -> bool

  val max : int -> int -> int
 end

module Pos :
 sig
 end

module N :
 sig
 end

module Z :
 sig
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

type int_intervals =
| IItvBot
| IItvTop
| IItvList of (Zarith_shim.z * Zarith_shim.z) list

val itv_is_bottom : int_intervals -> bool

val insert_itv :
  Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) list ->
  (Zarith_shim.z * Zarith_shim.z) list

val itv_of_list : (Zarith_shim.z * Zarith_shim.z) list -> int_intervals

val itv_contained_in_list :
  Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) list ->
  bool

val itv_list_included :
  (Zarith_shim.z * Zarith_shim.z) list -> (Zarith_shim.z * Zarith_shim.z) list
  -> bool

val itv_is_included : int_intervals -> int_intervals -> bool

val itv_list_intersects :
  (Zarith_shim.z * Zarith_shim.z) list -> (Zarith_shim.z * Zarith_shim.z) list
  -> bool

val itv_intersects : int_intervals -> int_intervals -> bool

val itv_list_union :
  (Zarith_shim.z * Zarith_shim.z) list -> (Zarith_shim.z * Zarith_shim.z) list
  -> (Zarith_shim.z * Zarith_shim.z) list

val itv_join : int_intervals -> int_intervals -> int_intervals

val intersect_one :
  Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) list ->
  (Zarith_shim.z * Zarith_shim.z) list

val itv_list_inter :
  (Zarith_shim.z * Zarith_shim.z) list -> (Zarith_shim.z * Zarith_shim.z) list
  -> (Zarith_shim.z * Zarith_shim.z) list

val itv_narrow : int_intervals -> int_intervals -> int_intervals

val diff_one :
  Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) list ->
  (Zarith_shim.z * Zarith_shim.z) list

val itv_list_diff :
  (Zarith_shim.z * Zarith_shim.z) list -> (Zarith_shim.z * Zarith_shim.z) list
  -> (Zarith_shim.z * Zarith_shim.z) list

val itv_diff : int_intervals -> int_intervals -> int_intervals

type base_id = Zarith_shim.z

type base_set =
| BSTop
| BSFin of base_id list

type origin = Zarith_shim.z

type base_id0 = base_id

type origin0 = origin

type base_set0 = base_set

val bs_memb : base_id0 -> base_set0 -> bool

val am_find : Zarith_shim.z -> (Zarith_shim.z * 'a1) list -> 'a1 option

val am_filter_map :
  (Zarith_shim.z -> 'a1 -> 'a2 option) -> (Zarith_shim.z * 'a1) list ->
  (Zarith_shim.z * 'a2) list

val am_filter :
  (Zarith_shim.z -> 'a1 -> bool) -> (Zarith_shim.z * 'a1) list ->
  (Zarith_shim.z * 'a1) list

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

type zone =
| ZTop of base_set0 * origin0
| ZMap of (base_id0 * int_intervals) list

val tag : Zarith_shim.z list -> (Zarith_shim.z * unit) list

val ls_union : Zarith_shim.z list -> Zarith_shim.z list -> Zarith_shim.z list

val ls_inter : Zarith_shim.z list -> Zarith_shim.z list -> Zarith_shim.z list

val bs_union : base_set0 -> base_set0 -> base_set0

val bs_inter : base_set0 -> base_set0 -> base_set0

val bs_included : base_set0 -> base_set0 -> bool

val bs_intersects : base_set0 -> base_set0 -> bool

val itv_nonbot : int_intervals -> int_intervals option

val z_bottom : zone

val z_top : zone

val z_inject : base_id0 -> int_intervals -> zone

val z_find : base_id0 -> zone -> int_intervals

val z_is_included : zone -> zone -> bool

val z_join_map :
  (base_id0 * int_intervals) list -> (base_id0 * int_intervals) list ->
  (base_id0 * int_intervals) list

val z_join : zone -> zone -> zone

val z_narrow_map :
  (base_id0 * int_intervals) list -> (base_id0 * int_intervals) list ->
  (base_id0 * int_intervals) list

val z_narrow : zone -> zone -> zone

val z_diff_map :
  (base_id0 * int_intervals) list -> (base_id0 * int_intervals) list ->
  (base_id0 * int_intervals) list

val z_diff : zone -> zone -> zone

val zmap_intersects :
  (base_id0 * int_intervals) list -> (base_id0 * int_intervals) list -> bool

val z_intersects : zone -> zone -> bool

type scalar_ty =
| TyInt of Zarith_shim.z * bool
| TyFloat of bool
| TyPtr

type unop =
| UNeg
| UBitNot
| ULNot

type binop =
| BAdd
| BSub
| BMul
| BDiv
| BMod
| BBitAnd
| BBitOr
| BBitXor
| BShl
| BShr
| BEq
| BNe
| BLt
| BLe
| BGt
| BGe

type sym_expr =
| EConstInt of Zarith_shim.z * Zarith_shim.z * bool
| EConstFloat of Zarith_shim.z * bool
| ELVar of Zarith_shim.z * scalar_ty * bool
| ELMem of sym_expr * scalar_ty * bool
| EAddrOf of sym_expr
| EUnOp of unop * sym_expr * scalar_ty
| EBinOp of binop * sym_expr * sym_expr * scalar_ty
| ECast of scalar_ty * sym_expr

type kill_type =
| KModified
| KDeleted

type call_init_mode =
| CallISCaller
| CallISFormals
| CallISEmpty

type 'a trivial =
| Trivial
| NonTrivial of 'a

val is_lval : sym_expr -> bool

val expr_ty : sym_expr -> scalar_ty

val expr_height : sym_expr -> int

val expr_is_volatile : sym_expr -> bool

val bool_cmp : bool -> bool -> int

val lex_cmp : int -> int -> int

val scalar_ty_cmp : scalar_ty -> scalar_ty -> int

val scalar_ty_eqb : scalar_ty -> scalar_ty -> bool

val unop_tag : unop -> Zarith_shim.z

val unop_cmp : unop -> unop -> int

val binop_tag : binop -> Zarith_shim.z

val binop_cmp : binop -> binop -> int

val expr_ctor_tag : sym_expr -> Zarith_shim.z

val sym_expr_cmp : sym_expr -> sym_expr -> int

val sym_expr_eqb : sym_expr -> sym_expr -> bool

type cval =
| CVInt of Zarith_shim.z * Zarith_shim.z * bool
| CVFloat of Zarith_shim.z * bool
| CVPtr of Zarith_shim.z * Zarith_shim.z

val ieee_neg_zero : bool -> Zarith_shim.z

val ieee_is_nan : Zarith_shim.z -> bool -> bool

val ieee_is_zero : Zarith_shim.z -> bool -> bool

val cval_c99_eq : cval -> cval -> bool option

type dep_map = (sym_expr * zone) list

val dep_find : sym_expr -> dep_map -> zone option

val dep_add : sym_expr -> zone -> dep_map -> dep_map

val dep_remove : sym_expr -> dep_map -> dep_map

val expr_deps : dep_map -> sym_expr -> zone

type eq_class = sym_expr list

type eq_set = eq_class list

type eq_domain_state = { eds_eqs : eq_set; eds_deps : dep_map;
                         eds_modified : zone }

val to_trivial_class : sym_expr list -> eq_class trivial

val eq_pair : sym_expr -> sym_expr -> eq_class trivial

val eq_mem : sym_expr -> eq_class -> bool

val eq_add : sym_expr -> eq_class -> eq_class

val eq_remove_raw : sym_expr -> eq_class -> sym_expr list

val eq_remove : sym_expr -> eq_class -> eq_class trivial

val eq_union : eq_class -> eq_class -> eq_class

val eq_inter_raw : eq_class -> eq_class -> sym_expr list

val eq_inter : eq_class -> eq_class -> eq_class trivial

val eq_intersects : eq_class -> eq_class -> bool

val eq_subset : eq_class -> eq_class -> bool

val eq_equal : eq_class -> eq_class -> bool

val eq_filter : (sym_expr -> bool) -> eq_class -> eq_class trivial

val eq_choose : eq_class -> sym_expr option

val eq_cardinal : eq_class -> int

val eqs_insert_disjoint : eq_class -> eq_set -> eq_set

val eqs_add_class : eq_class -> eq_set -> eq_set

val eqs_empty : eq_set

val eqs_is_empty : eq_set -> bool

val eqs_find : sym_expr -> eq_set -> eq_class option

val eqs_contains : sym_expr -> eq_set -> bool

val eqs_mem : eq_class -> eq_set -> bool

val eqs_unite : sym_expr -> sym_expr -> eq_set -> eq_set

val eqs_union : eq_set -> eq_set -> eq_set

val eqs_inter_class : eq_class -> eq_set -> eq_set -> eq_set

val eqs_inter_aux : eq_set -> eq_set -> eq_set -> eq_set

val eqs_inter : eq_set -> eq_set -> eq_set

val eqs_subset : eq_set -> eq_set -> bool

val eqs_equal : eq_set -> eq_set -> bool

val eqs_remove_expr : sym_expr -> eq_set -> eq_set

val eqs_filter_exprs : (sym_expr -> bool) -> eq_set -> eq_set

val eqs_kill_zone : dep_map -> zone -> eq_set -> eq_set

val eqs_cardinal : eq_set -> int

val dep_join_aux : dep_map -> dep_map -> dep_map -> dep_map -> dep_map

val dep_join : dep_map -> dep_map -> dep_map

val eqd_empty : eq_domain_state

val eqd_top : eq_domain_state

val eqd_is_included : eq_domain_state -> eq_domain_state -> bool

val eqd_join : eq_domain_state -> eq_domain_state -> eq_domain_state

val eqd_widen : eq_domain_state -> eq_domain_state -> eq_domain_state

val eqd_narrow : eq_domain_state -> eq_domain_state -> eq_domain_state

val eqd_concat : eq_domain_state -> eq_domain_state -> eq_domain_state

val eqd_kill_zone : kill_type -> zone -> eq_domain_state -> eq_domain_state

val lval_indirect_deps : dep_map -> sym_expr -> zone

val eqd_assign :
  sym_expr -> sym_expr -> zone -> eq_domain_state -> eq_domain_state

val is_float_ty : scalar_ty -> bool

val eqd_assume_eq :
  sym_expr -> sym_expr -> bool -> eq_domain_state -> eq_domain_state

val eqd_find_equivalents : sym_expr -> eq_domain_state -> sym_expr list

val min_height_expr : sym_expr -> sym_expr list -> sym_expr

val eqd_substitute : sym_expr -> eq_domain_state -> sym_expr

val eqs_choose : eq_domain_state -> eq_class option

val eqd_enter_scope : zone -> eq_domain_state -> eq_domain_state

val eqd_leave_scope : zone -> eq_domain_state -> eq_domain_state

val eqd_bind_formals :
  ((sym_expr * sym_expr) * zone) list -> eq_domain_state -> eq_domain_state

val eqd_start_call :
  call_init_mode -> ((sym_expr * sym_expr) * zone) list -> eq_domain_state ->
  eq_domain_state

val eqd_finalize_call :
  call_init_mode -> eq_domain_state -> eq_domain_state -> eq_domain_state

val z_add_all_bits : base_id0 list -> zone -> zone

val z_revert_subst : (base_id0 * base_id0) list -> zone -> zone

val eqd_start_recursive_call :
  call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
  eq_domain_state -> eq_domain_state

val eqd_finalize_recursive_call :
  call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
  eq_domain_state -> eq_domain_state -> eq_domain_state

val eqd_relate : eq_domain_state -> base_set0

val is_addr_of : sym_expr -> bool

val eqd_kill_zone_upstream :
  kill_type -> zone -> eq_domain_state -> eq_domain_state

val eqd_leave_scope_upstream : zone -> eq_domain_state -> eq_domain_state

val eqd_finalize_call_upstream :
  call_init_mode -> eq_domain_state -> eq_domain_state -> eq_domain_state

val eqs_add_class_upstream : eq_class -> eq_set -> eq_set

val eqs_union_upstream : eq_set -> eq_set -> eq_set

val eqs_choose_upstream : eq_domain_state -> eq_class option

val eqd_finalize_recursive_call_upstream :
  call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
  eq_domain_state -> eq_domain_state -> eq_domain_state

val api_ty_int : Zarith_shim.z -> bool -> scalar_ty

val api_ty_float : bool -> scalar_ty

val api_ty_ptr : scalar_ty

val api_econst_int : Zarith_shim.z -> Zarith_shim.z -> bool -> sym_expr

val api_econst_float : Zarith_shim.z -> bool -> sym_expr

val api_elvar : Zarith_shim.z -> scalar_ty -> bool -> sym_expr

val api_elmem : sym_expr -> scalar_ty -> bool -> sym_expr

val api_eaddrof : sym_expr -> sym_expr

val api_eunop : unop -> sym_expr -> scalar_ty -> sym_expr

val api_ebinop : binop -> sym_expr -> sym_expr -> scalar_ty -> sym_expr

val api_ecast : scalar_ty -> sym_expr -> sym_expr

val api_is_lval : sym_expr -> bool

val api_expr_ty : sym_expr -> scalar_ty

val api_expr_height : sym_expr -> int

val api_expr_is_volatile : sym_expr -> bool

val api_scalar_ty_cmp : scalar_ty -> scalar_ty -> int

val api_scalar_ty_eqb : scalar_ty -> scalar_ty -> bool

val api_sym_expr_cmp : sym_expr -> sym_expr -> int

val api_sym_expr_eqb : sym_expr -> sym_expr -> bool

val api_ieee_neg_zero : bool -> Zarith_shim.z

val api_ieee_is_nan : Zarith_shim.z -> bool -> bool

val api_ieee_is_zero : Zarith_shim.z -> bool -> bool

val api_cval_c99_eq : cval -> cval -> bool option

val api_dep_find : sym_expr -> dep_map -> zone option

val api_dep_add : sym_expr -> zone -> dep_map -> dep_map

val api_dep_remove : sym_expr -> dep_map -> dep_map

val api_dep_join : dep_map -> dep_map -> dep_map

val api_expr_deps : dep_map -> sym_expr -> zone

val api_eq_pair : sym_expr -> sym_expr -> eq_class trivial

val api_eq_mem : sym_expr -> eq_class -> bool

val api_eq_add : sym_expr -> eq_class -> eq_class

val api_eq_remove : sym_expr -> eq_class -> eq_class trivial

val api_eq_union : eq_class -> eq_class -> eq_class

val api_eq_inter : eq_class -> eq_class -> eq_class trivial

val api_eq_intersects : eq_class -> eq_class -> bool

val api_eq_subset : eq_class -> eq_class -> bool

val api_eq_equal : eq_class -> eq_class -> bool

val api_eq_filter : (sym_expr -> bool) -> eq_class -> eq_class trivial

val api_eq_choose : eq_class -> sym_expr option

val api_eq_cardinal : eq_class -> int

val api_eqs_empty : eq_set

val api_eqs_is_empty : eq_set -> bool

val api_eqs_find : sym_expr -> eq_set -> eq_class option

val api_eqs_contains : sym_expr -> eq_set -> bool

val api_eqs_mem : eq_class -> eq_set -> bool

val api_eqs_unite : sym_expr -> sym_expr -> eq_set -> eq_set

val api_eqs_union : eq_set -> eq_set -> eq_set

val api_eqs_inter : eq_set -> eq_set -> eq_set

val api_eqs_subset : eq_set -> eq_set -> bool

val api_eqs_equal : eq_set -> eq_set -> bool

val api_eqs_remove_expr : sym_expr -> eq_set -> eq_set

val api_eqs_filter_exprs : (sym_expr -> bool) -> eq_set -> eq_set

val api_eqs_kill_zone : dep_map -> zone -> eq_set -> eq_set

val api_eqs_cardinal : eq_set -> int

val api_eqs_choose : eq_domain_state -> eq_class option

val api_state_make : eq_set -> dep_map -> zone -> eq_domain_state

val api_state_eqs : eq_domain_state -> eq_set

val api_state_deps : eq_domain_state -> dep_map

val api_state_modified : eq_domain_state -> zone

val api_eqd_empty : eq_domain_state

val api_eqd_top : eq_domain_state

val api_eqd_is_included : eq_domain_state -> eq_domain_state -> bool

val api_eqd_join : eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqd_widen : eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqd_narrow : eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqd_concat : eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqd_kill_zone :
  kill_type -> zone -> eq_domain_state -> eq_domain_state

val api_eqd_assign :
  sym_expr -> sym_expr -> zone -> eq_domain_state -> eq_domain_state

val api_eqd_assume_eq :
  sym_expr -> sym_expr -> bool -> eq_domain_state -> eq_domain_state

val api_eqd_find_equivalents : sym_expr -> eq_domain_state -> sym_expr list

val api_eqd_substitute : sym_expr -> eq_domain_state -> sym_expr

val api_eqd_enter_scope : zone -> eq_domain_state -> eq_domain_state

val api_eqd_leave_scope : zone -> eq_domain_state -> eq_domain_state

val api_eqd_start_call :
  call_init_mode -> ((sym_expr * sym_expr) * zone) list -> eq_domain_state ->
  eq_domain_state

val api_eqd_finalize_call :
  call_init_mode -> eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqd_start_recursive_call :
  call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
  eq_domain_state -> eq_domain_state

val api_eqd_finalize_recursive_call :
  call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
  eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqd_relate : eq_domain_state -> base_set0

val api_eqd_kill_zone_upstream :
  kill_type -> zone -> eq_domain_state -> eq_domain_state

val api_eqd_leave_scope_upstream : zone -> eq_domain_state -> eq_domain_state

val api_eqd_finalize_call_upstream :
  call_init_mode -> eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqd_finalize_recursive_call_upstream :
  call_init_mode -> (base_id0 * base_id0) list -> base_id0 list ->
  eq_domain_state -> eq_domain_state -> eq_domain_state

val api_eqs_union_upstream : eq_set -> eq_set -> eq_set

val api_eqs_choose_upstream : eq_domain_state -> eq_class option
