
type __ = Obj.t

val negb : bool -> bool

val fst : __ -> __ -> ('a1 * 'a2) -> 'a1

val snd : __ -> __ -> ('a1 * 'a2) -> 'a2



val eqb : bool -> bool -> bool

module Pos :
 sig
  val add_carry : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

  val pred_double : Zarith_shim.z -> Zarith_shim.z

  type mask =
  | IsNul
  | IsPos of Zarith_shim.z
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : Zarith_shim.z -> mask

  val sub_mask : Zarith_shim.z -> Zarith_shim.z -> mask

  val sub_mask_carry : Zarith_shim.z -> Zarith_shim.z -> mask

  val iter : __ -> ('a1 -> 'a1) -> 'a1 -> Zarith_shim.z -> 'a1

  val div2 : Zarith_shim.z -> Zarith_shim.z

  val div2_up : Zarith_shim.z -> Zarith_shim.z

  val compare_cont : int -> Zarith_shim.z -> Zarith_shim.z -> int
 end

module N :
 sig
  val succ_double : Zarith_shim.z -> Zarith_shim.z

  val double : Zarith_shim.z -> Zarith_shim.z

  val sub : Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z

  val compare : Zarith_shim.z -> Zarith_shim.z -> int

  val leb : Zarith_shim.z -> Zarith_shim.z -> bool

  val pos_div_eucl :
    Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z * Zarith_shim.z
 end

module Z :
 sig
 end

val map : __ -> __ -> ('a1 -> 'a2) -> 'a1 list -> 'a2 list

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

val vbind :
  __ -> __ -> 'a1 validation_result -> ('a1 -> 'a2 validation_result) -> 'a2
  validation_result

val bridge_error_code : bridge_error -> Zarith_shim.z

val bridge_error_detail : bridge_error -> Zarith_shim.z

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

val bsignedness_eqb : bsignedness -> bsignedness -> bool

val bintsize_eqb : bintsize -> bintsize -> bool

val bfloatsize_eqb : bfloatsize -> bfloatsize -> bool

val btype_volatile : btype -> bool

val btype_strip_volatile : btype -> btype

val btype_eqb : btype -> btype -> bool

type cil_machdep =
| Mk_cil_machdep of Zarith_shim.z * bool * bool * Zarith_shim.z
   * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
   * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
   * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z

val md_ptr_size : cil_machdep -> Zarith_shim.z

val md_big_endian : cil_machdep -> bool

val md_char_signed : cil_machdep -> bool

val md_sizeof_short : cil_machdep -> Zarith_shim.z

val md_sizeof_int : cil_machdep -> Zarith_shim.z

val md_sizeof_long : cil_machdep -> Zarith_shim.z

val md_sizeof_longlong : cil_machdep -> Zarith_shim.z

val md_sizeof_float : cil_machdep -> Zarith_shim.z

val md_sizeof_double : cil_machdep -> Zarith_shim.z

val md_alignof_short : cil_machdep -> Zarith_shim.z

val md_alignof_int : cil_machdep -> Zarith_shim.z

val md_alignof_long : cil_machdep -> Zarith_shim.z

val md_alignof_longlong : cil_machdep -> Zarith_shim.z

val md_alignof_float : cil_machdep -> Zarith_shim.z

val md_alignof_double : cil_machdep -> Zarith_shim.z

val md_alignof_ptr : cil_machdep -> Zarith_shim.z

type compcert_target_cfg =
| Mk_compcert_target_cfg of bool * bool * bool * Zarith_shim.z * Zarith_shim.z

val cc_ptr64 : compcert_target_cfg -> bool

val cc_big_endian : compcert_target_cfg -> bool

val cc_char_signed : compcert_target_cfg -> bool

val cc_align_int64 : compcert_target_cfg -> Zarith_shim.z

val cc_align_float64 : compcert_target_cfg -> Zarith_shim.z

type field_desc =
| Mk_field_desc of Zarith_shim.z * btype * Zarith_shim.z * bool

val fd_id : field_desc -> Zarith_shim.z

val fd_type : field_desc -> btype

val fd_offset : field_desc -> Zarith_shim.z

val fd_is_bitfield : field_desc -> bool

type comp_desc =
| Mk_comp_desc of Zarith_shim.z * bool * bool * Zarith_shim.z * Zarith_shim.z
   * field_desc list

val cd_id : comp_desc -> Zarith_shim.z

val cd_is_struct : comp_desc -> bool

val cd_packed : comp_desc -> bool

val cd_sizeof : comp_desc -> Zarith_shim.z

val cd_alignof : comp_desc -> Zarith_shim.z

val cd_fields : comp_desc -> field_desc list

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

val bunop_eqb : bunop -> bunop -> bool

val bbinop_eqb : bbinop -> bbinop -> bool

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

val cil_lval_typeof : cil_lval -> btype

val cil_lval_to_expr : cil_lval -> cil_expr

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

val clight_typeof : clight_expr -> btype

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

val init_datum_eqb : init_datum -> init_datum -> bool

val init_list_eqb : init_datum list -> init_datum list -> bool

type global_var_desc =
| Mk_global_var_desc of Zarith_shim.z * btype * bool * bool * init_datum list

val gv_id : global_var_desc -> Zarith_shim.z

val gv_type : global_var_desc -> btype

val gv_readonly : global_var_desc -> bool

val gv_volatile : global_var_desc -> bool

val gv_init : global_var_desc -> init_datum list

type cil_function =
| Mk_cil_function of Zarith_shim.z * btype * (Zarith_shim.z * btype) list
   * (Zarith_shim.z * btype) list * cil_stmt

val cf_id : cil_function -> Zarith_shim.z

val cf_return : cil_function -> btype

val cf_params : cil_function -> (Zarith_shim.z * btype) list

val cf_vars : cil_function -> (Zarith_shim.z * btype) list

val cf_body : cil_function -> cil_stmt

type clight_function =
| Mk_clight_function of Zarith_shim.z * btype * (Zarith_shim.z * btype) list
   * (Zarith_shim.z * btype) list * (Zarith_shim.z * btype) list * clight_stmt

val kf_id : clight_function -> Zarith_shim.z

val kf_return : clight_function -> btype

val kf_params : clight_function -> (Zarith_shim.z * btype) list

val kf_vars : clight_function -> (Zarith_shim.z * btype) list

val kf_body : clight_function -> clight_stmt

type cil_program =
| Mk_cil_program of cil_machdep * comp_desc list * global_var_desc list
   * cil_function list * Zarith_shim.z

val cp_machdep : cil_program -> cil_machdep

val cp_composites : cil_program -> comp_desc list

val cp_globals : cil_program -> global_var_desc list

val cp_functions : cil_program -> cil_function list

val cp_main : cil_program -> Zarith_shim.z

type clight_program =
| Mk_clight_program of compcert_target_cfg * comp_desc list
   * global_var_desc list * clight_function list * Zarith_shim.z

val kp_target : clight_program -> compcert_target_cfg

val kp_composites : clight_program -> comp_desc list

val kp_globals : clight_program -> global_var_desc list

val kp_functions : clight_program -> clight_function list

val kp_main : clight_program -> Zarith_shim.z

val ptr64 : bool

val big_endian : bool

val align_int64 : Zarith_shim.z

val align_float64 : Zarith_shim.z

val x86_64_linux_compcert_cfg : compcert_target_cfg

val x86_64_linux_cil_machdep : cil_machdep

val expected_ptr_size : compcert_target_cfg -> Zarith_shim.z

val check_machdep :
  cil_machdep -> compcert_target_cfg -> unit validation_result

val lookup_comp : comp_desc list -> Zarith_shim.z -> comp_desc option

val cil_sizeof_type : cil_machdep -> comp_desc list -> btype -> Zarith_shim.z

val cil_alignof_type : cil_machdep -> comp_desc list -> btype -> Zarith_shim.z

val check_fields_pair :
  field_desc list -> field_desc list -> unit validation_result

val check_composite_pair : comp_desc -> comp_desc -> unit validation_result

val check_composite_env_list :
  comp_desc list -> comp_desc list -> unit validation_result

type temp_map = (Zarith_shim.z * Zarith_shim.z) list

val tm_lookup_cil : temp_map -> Zarith_shim.z -> Zarith_shim.z option

val tm_lookup_clight : temp_map -> Zarith_shim.z -> Zarith_shim.z option

val tm_match : temp_map -> Zarith_shim.z -> Zarith_shim.z -> bool

val tm_clight_free : temp_map -> Zarith_shim.z -> bool

val tm_bind :
  temp_map -> Zarith_shim.z -> Zarith_shim.z -> temp_map validation_result

val expr_has_clight_temp : Zarith_shim.z -> clight_expr -> bool

val inline_clight_temp :
  Zarith_shim.z -> clight_expr -> clight_expr -> clight_expr

val validate_type : btype -> btype -> unit validation_result

val validate_cast_type : btype -> btype -> unit validation_result

val validate_expr :
  temp_map -> cil_expr -> clight_expr -> unit validation_result

val validate_expr_list :
  temp_map -> cil_expr list -> clight_expr list -> unit validation_result

val validate_lval :
  temp_map -> cil_lval -> clight_expr -> unit validation_result

val norm_cil_stmt : cil_stmt -> cil_stmt

val norm_clight_stmt : clight_stmt -> clight_stmt

val validate_stmt_core :
  temp_map -> cil_stmt -> clight_stmt -> temp_map validation_result

val validate_stmt :
  temp_map -> cil_stmt -> clight_stmt -> temp_map validation_result

val validate_var_list :
  (Zarith_shim.z * btype) list -> (Zarith_shim.z * btype) list -> unit
  validation_result

val validate_global :
  global_var_desc -> global_var_desc -> unit validation_result

val validate_globals :
  global_var_desc list -> global_var_desc list -> unit validation_result

val validate_function :
  cil_function -> clight_function -> unit validation_result

val validate_functions :
  cil_function list -> clight_function list -> unit validation_result

val validate_program : cil_program -> clight_program -> unit validation_result

val i32_min : Zarith_shim.z

val i32_max : Zarith_shim.z

type abs_val =
| AVBot
| AVInt of Zarith_shim.z * Zarith_shim.z
| AVPtr of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| AVTop

type abs_env = (Zarith_shim.z * abs_val) list

val ae_get : abs_env -> Zarith_shim.z -> abs_val

val ae_set : abs_env -> Zarith_shim.z -> abs_val -> abs_env

val av_le : abs_val -> abs_val -> bool

val ae_le : abs_env -> abs_env -> bool

val av_is_i32_safe : abs_val -> bool

val abs_eval_binop_itv :
  bbinop -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z -> Zarith_shim.z
  -> abs_val

val abs_eval_binop : bbinop -> abs_val -> abs_val -> abs_val

val abs_eval_expr : abs_env -> clight_expr -> abs_val

val abs_binop_ub_free : bbinop -> abs_val -> abs_val -> bool

val abs_ptr_deref_safe : abs_val -> Zarith_shim.z -> bool

val abs_expr_ub_free : abs_env -> clight_expr -> bool

type cfg_instr =
| CISkip of Zarith_shim.z
| CISet of Zarith_shim.z * clight_expr * Zarith_shim.z
| CIBranchLt of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| CIBoundsCheck of Zarith_shim.z * Zarith_shim.z * Zarith_shim.z
| CIReturn of clight_expr

type cfg_node =
| Mk_cfg_node of Zarith_shim.z * cfg_instr

val cn_pc : cfg_node -> Zarith_shim.z

val cn_instr : cfg_node -> cfg_instr

type cfg_func =
| Mk_cfg_func of Zarith_shim.z * abs_env * cfg_node list

val cg_entry : cfg_func -> Zarith_shim.z

val cg_entry_env : cfg_func -> abs_env

val cg_nodes : cfg_func -> cfg_node list

type inv_map = (Zarith_shim.z * abs_env) list

val inv_lookup : inv_map -> Zarith_shim.z -> abs_env option

val refine_lt_true : abs_val -> Zarith_shim.z -> abs_val

val refine_lt_false : abs_val -> Zarith_shim.z -> abs_val

val check_edge : inv_map -> abs_env -> Zarith_shim.z -> unit validation_result

val check_cfg_node : inv_map -> cfg_node -> unit validation_result

val check_cfg_nodes : inv_map -> cfg_node list -> unit validation_result

val check_cfg_fixpoint : cfg_func -> inv_map -> unit validation_result

val api_x86_64_cil_machdep : cil_machdep

val api_x86_64_compcert_cfg : compcert_target_cfg

val api_error_code : bridge_error -> Zarith_shim.z

val api_error_detail : bridge_error -> Zarith_shim.z

val api_check_machdep :
  cil_machdep -> compcert_target_cfg -> unit validation_result

val api_check_composite_env :
  comp_desc list -> comp_desc list -> unit validation_result

val api_cil_sizeof : cil_machdep -> comp_desc list -> btype -> Zarith_shim.z

val api_cil_alignof : cil_machdep -> comp_desc list -> btype -> Zarith_shim.z

val api_validate_type : btype -> btype -> unit validation_result

val api_validate_lval :
  temp_map -> cil_lval -> clight_expr -> unit validation_result

val api_validate_expr :
  temp_map -> cil_expr -> clight_expr -> unit validation_result

val api_validate_stmt :
  temp_map -> cil_stmt -> clight_stmt -> temp_map validation_result

val api_validate_global :
  global_var_desc -> global_var_desc -> unit validation_result

val api_validate_function :
  cil_function -> clight_function -> unit validation_result

val api_validate_program :
  cil_program -> clight_program -> unit validation_result

val api_abs_eval_expr : abs_env -> clight_expr -> abs_val

val api_abs_expr_ub_free : abs_env -> clight_expr -> bool

val api_check_cfg_fixpoint : cfg_func -> inv_map -> unit validation_result
