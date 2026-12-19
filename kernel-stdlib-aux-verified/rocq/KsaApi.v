(* KsaApi.v -- Stage 47 (KernelStdlibAux_core).

   Unified flat extraction interface KERNEL_STDLIB_AUX_CORE: verified
   operations and, with the suffix [_upstream], faithful models of the
   defective upstream Frama-C 35.0~~dev (Bromine) functions across all 6
   verification pillars (Variadic, Shared Analyses, C/ACSL Printers,
   Libc Core, Libc Math/Fenv/Stdatomic, and Libc POSIX).

   Every [api_*] definition is purely computable over Z, bool, nat, list,
   option, and algebraic inductives (zero Reals, zero Classical, zero Prop).
   Every [api_*_spec] theorem is strictly Closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Integers.
From KernelStdlibAuxVerified Require Import KsaBase.
From KernelStdlibAuxVerified Require
  KsaVariadic KsaAnalysisCore KsaAnalysis KsaPrintingCore KsaPrinting
  KsaLibcCore KsaLibcMath KsaLibcPosix KsaLibcSoundnessV18.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 0. Shared Base & First-Order Lookup Helpers                               *)
(* ========================================================================= *)

Fixpoint assoc_z_lookup (k : Z) (xs : list (Z * Z)) : Z :=
  match xs with
  | [] => 0
  | (id, v) :: tl => if Z.eqb k id then v else assoc_z_lookup k tl
  end.

Fixpoint assoc_ltype_lookup (k : Z) (xs : list (Z * KsaPrintingCore.ltype))
  : KsaPrintingCore.ltype :=
  match xs with
  | [] => KsaPrintingCore.LTInt
  | (id, ty) :: tl => if Z.eqb k id then ty else assoc_ltype_lookup k tl
  end.

Fixpoint assoc_sg_lookup (k : node_id) (xs : list (node_id * KsaAnalysis.sg_status))
  : KsaAnalysis.sg_status :=
  match xs with
  | [] => KsaAnalysis.mk_sg_status false k
  | (id, st) :: tl => if Z.eqb k id then st else assoc_sg_lookup k tl
  end.

Definition api_zone_mem (b off : Z) (z : zone) : bool :=
  zone_mem b off z.

Definition api_c_int_in_range (k : c_int_kind) (v : Z) : bool :=
  c_int_in_range k v.

(* ========================================================================= *)
(* 1. Pillar 1: Variadic AST Translator (KSA-VAR-01..06)                     *)
(* ========================================================================= *)

Definition api_var_scanf_arg_dir (s : KsaVariadic.scanf_spec) : KsaVariadic.arg_dir :=
  KsaVariadic.scanf_arg_dir s.

Definition api_var_scanf_arg_dir_upstream (s : KsaVariadic.scanf_spec) : KsaVariadic.arg_dir :=
  KsaVariadic.scanf_arg_dir_upstream s.

Definition api_var_type_scanf_format (specs : list KsaVariadic.scanf_spec)
  : list (KsaVariadic.scanf_spec * KsaVariadic.arg_dir) :=
  KsaVariadic.type_scanf_format specs.

Definition api_var_infer_scanf_spec (arg_ty : KsaVariadic.var_ctype)
  : ksa_res (KsaVariadic.var_ctype * KsaVariadic.arg_dir) :=
  KsaVariadic.infer_scanf_spec_from_arg arg_ty.

Definition api_var_infer_scanf_spec_upstream (arg_ty : KsaVariadic.var_ctype)
  : ksa_res (KsaVariadic.var_ctype * KsaVariadic.arg_dir) :=
  KsaVariadic.infer_scanf_spec_from_arg_upstream arg_ty.

Definition api_var_static_string (g : KsaVariadic.global_format_var) : option bstring :=
  KsaVariadic.static_string g.

Definition api_var_static_string_upstream (g : KsaVariadic.global_format_var) : option bstring :=
  KsaVariadic.static_string_upstream g.

Definition api_var_printf_s_precond (b : KsaVariadic.c_str_buf) (prec : option Z) : bool :=
  KsaVariadic.printf_s_precond b prec.

Definition api_var_printf_s_precond_upstream (b : KsaVariadic.c_str_buf) (prec : option Z) : bool :=
  KsaVariadic.printf_s_precond_upstream b prec.

Definition api_var_printf_s_precond_plan (prec : KsaVariadic.precision_spec)
  : KsaVariadic.var_acsl_plan :=
  KsaVariadic.printf_s_precond_plan prec.

Definition api_var_parse_precision_literal (n : Z) : ksa_res KsaVariadic.precision_spec :=
  KsaVariadic.parse_precision_literal n.

Definition api_var_parse_precision_literal_upstream (n : Z) : ksa_res KsaVariadic.precision_spec :=
  KsaVariadic.parse_precision_literal_upstream n.

Definition api_var_scanf_ensures_init (idx ret_val : Z) (is_init : bool) : bool :=
  KsaVariadic.scanf_ensures_init_b idx ret_val is_init.

Definition api_var_scanf_ensures_init_upstream (is_init : bool) : bool :=
  KsaVariadic.scanf_ensures_init_upstream_b is_init.

Definition api_var_scanf_init_plan (is_scanf ret_is_void is_n : bool) (out_idx : Z)
  : option KsaVariadic.var_acsl_plan * Z :=
  KsaVariadic.scanf_init_plan is_scanf ret_is_void is_n out_idx.

Definition api_var_buffer_get (ws : bstring) (i : nat) : Z * nat :=
  KsaVariadic.buffer_get ws i.

Definition api_var_buffer_get_upstream (ws : bstring) (i : nat) : Z * nat :=
  KsaVariadic.buffer_get_upstream ws i.

Definition api_var_parse_scanset (ws : bstring) (i : nat) : ksa_res (bstring * nat) :=
  KsaVariadic.parse_scanset ws i.

Definition api_var_parse_scanset_upstream (ws : bstring) (i : nat) : ksa_res (bstring * nat) :=
  KsaVariadic.parse_scanset_upstream ws i.

Definition api_var_parse_scanf_spec (xs : bstring) : ksa_res (KsaVariadic.scanf_spec * bstring) :=
  KsaVariadic.parse_scanf_spec xs.

Definition api_var_format_of_ikind (k : c_int_kind)
  : ksa_res (KsaVariadic.length_modifier * KsaVariadic.printf_conv) :=
  KsaVariadic.format_of_ikind k.

Definition api_var_format_of_ikind_upstream (k : c_int_kind)
  : ksa_res (KsaVariadic.length_modifier * KsaVariadic.printf_conv) :=
  KsaVariadic.format_of_ikind_upstream k.

Definition api_var_va_start_find_vpar (fs : list KsaVariadic.va_formal)
  : ksa_res KsaVariadic.va_formal :=
  KsaVariadic.va_start_find_vpar fs.

Definition api_var_va_start_find_vpar_upstream (fs : list KsaVariadic.va_formal)
  : ksa_res KsaVariadic.va_formal :=
  KsaVariadic.va_start_find_vpar_upstream fs.

Definition api_var_type_int_lm (lm : KsaVariadic.length_modifier) (c : KsaVariadic.scanf_conv)
  : option c_int_kind :=
  KsaVariadic.type_int_lm lm c.

Definition api_var_type_int_lm_upstream (lm : KsaVariadic.length_modifier) (c : KsaVariadic.scanf_conv)
  : option c_int_kind :=
  KsaVariadic.type_int_lm_upstream lm c.

Definition api_var_funptr_compat
  (cls : KsaVariadic.vf_class) (fixed : list KsaVariadic.var_ctype) (ret : KsaVariadic.var_ctype)
  : ksa_res (KsaVariadic.var_fun_sig * KsaVariadic.var_fun_sig) :=
  KsaVariadic.funptr_compat cls fixed ret.

Definition api_var_funptr_compat_upstream
  (cls : KsaVariadic.vf_class) (fixed : list KsaVariadic.var_ctype) (ret : KsaVariadic.var_ctype)
  : ksa_res (KsaVariadic.var_fun_sig * KsaVariadic.var_fun_sig) :=
  KsaVariadic.funptr_compat_upstream cls fixed ret.

Definition api_var_default_arg_promote (t : KsaVariadic.var_ctype) : KsaVariadic.var_ctype :=
  KsaVariadic.default_arg_promote t.

Definition api_var_dispatch_overload (fn : KsaVariadic.overload_fun) (args : list KsaVariadic.var_ctype)
  : ksa_res KsaVariadic.overload_variant :=
  KsaVariadic.dispatch_overload fn args.

(* ========================================================================= *)
(* 2. Pillar 2: Shared Kernel Analyses (KSA-ANA-01..06)                      *)
(* ========================================================================= *)

Definition api_ana_expand_destructors
  (p : KsaAnalysisCore.prog_stmts) (cases : list KsaAnalysisCore.stmt_id)
  (target_sid destr_sid vla_id : KsaAnalysisCore.stmt_id)
  : KsaAnalysisCore.prog_stmts * list KsaAnalysisCore.stmt_id :=
  KsaAnalysisCore.expand_destructors_verified p cases target_sid destr_sid vla_id.

Definition api_ana_expand_destructors_upstream
  (p : KsaAnalysisCore.prog_stmts) (cases : list KsaAnalysisCore.stmt_id)
  (target_sid destr_sid vla_id : KsaAnalysisCore.stmt_id)
  : KsaAnalysisCore.prog_stmts * list KsaAnalysisCore.stmt_id :=
  KsaAnalysisCore.expand_destructors_upstream p cases target_sid destr_sid vla_id.

Definition api_ana_switch_dispatch
  (p : KsaAnalysisCore.prog_stmts) (cases : list KsaAnalysisCore.stmt_id)
  (fallthrough : KsaAnalysisCore.stmt_id) (scrutinee : Z) : KsaAnalysisCore.stmt_id :=
  KsaAnalysisCore.switch_dispatch p cases fallthrough scrutinee.

Definition api_ana_may_overlap_lval (lv1 lv2 : KsaAnalysisCore.lval) : bool :=
  KsaAnalysisCore.may_overlap_lval_verified lv1 lv2.

Definition api_ana_may_overlap_lval_upstream (lv1 lv2 : KsaAnalysisCore.lval) : bool :=
  KsaAnalysisCore.may_overlap_lval_upstream lv1 lv2.

Definition api_ana_has_unseq_conflict (a1 a2 : KsaAnalysisCore.mem_access) : bool :=
  KsaAnalysisCore.has_unseq_conflict_verified a1 a2.

Definition api_ana_has_unseq_conflict_upstream (a1 a2 : KsaAnalysisCore.mem_access) : bool :=
  KsaAnalysisCore.has_unseq_conflict_upstream a1 a2.

Definition api_ana_find_offset (fields : list KsaAnalysisCore.bit_field_desc) (offset req_size : Z)
  : option KsaAnalysisCore.matched_offset :=
  KsaAnalysisCore.find_offset_verified fields offset req_size.

Definition api_ana_find_offset_upstream (fields : list KsaAnalysisCore.bit_field_desc) (offset req_size : Z)
  : option KsaAnalysisCore.matched_offset :=
  KsaAnalysisCore.find_offset_upstream fields offset req_size.

Definition api_ana_struct_size_aligned (fields : list (Z * Z)) : Z * Z :=
  KsaAnalysisCore.struct_size_aligned fields.

Definition api_ana_service_graph_compute
  (edges : list cfg_edge) (order : list node_id)
  (init_list : list (node_id * KsaAnalysis.sg_status)) (query : node_id)
  : KsaAnalysis.sg_status :=
  KsaAnalysis.service_graph_compute_verified edges order
    (fun v => assoc_sg_lookup v init_list) query.

Definition api_ana_service_graph_compute_upstream
  (edges : list cfg_edge) (order : list node_id)
  (init_list : list (node_id * KsaAnalysis.sg_status)) (query : node_id)
  : KsaAnalysis.sg_status :=
  KsaAnalysis.service_graph_compute_upstream edges order
    (fun v => assoc_sg_lookup v init_list) query.

Definition api_ana_exn_dispatch
  (stack : KsaAnalysis.handler_stack) (active_ty : KsaAnalysis.exn_ty) (th : KsaAnalysis.throw_stmt)
  : KsaAnalysis.handler_lbl :=
  KsaAnalysis.exn_dispatch_verified stack active_ty th.

Definition api_ana_exn_dispatch_upstream
  (stack : KsaAnalysis.handler_stack) (active_ty : KsaAnalysis.exn_ty) (th : KsaAnalysis.throw_stmt)
  : KsaAnalysis.handler_lbl :=
  KsaAnalysis.exn_dispatch_upstream stack active_ty th.

Definition api_ana_logic_deps_pred (p : KsaAnalysis.acsl_pred) : KsaAnalysis.dep_summary :=
  KsaAnalysis.logic_deps_pred_verified p.

Definition api_ana_logic_deps_pred_upstream (p : KsaAnalysis.acsl_pred) : KsaAnalysis.dep_summary :=
  KsaAnalysis.logic_deps_pred_upstream p.

Definition api_ana_loop_annot_target (loop_sid : Z) (body : list Z) : ksa_res Z :=
  KsaAnalysis.loop_annot_target_verified loop_sid body.

Definition api_ana_loop_annot_target_upstream (loop_sid : Z) (body : list Z) : ksa_res Z :=
  KsaAnalysis.loop_annot_target_upstream loop_sid body.

Definition api_ana_resolve_contract_label (in_ensures : bool) (lbl : KsaAnalysis.logic_label)
  : ksa_res KsaAnalysis.logic_label :=
  KsaAnalysis.resolve_contract_label_verified in_ensures lbl.

Definition api_ana_resolve_contract_label_upstream (in_ensures : bool) (lbl : KsaAnalysis.logic_label)
  : ksa_res KsaAnalysis.logic_label :=
  KsaAnalysis.resolve_contract_label_upstream in_ensures lbl.

Definition api_ana_filecheck_expr (env : KsaAnalysis.fc_env) (e : KsaAnalysis.fc_expr)
  : option KsaAnalysis.fc_typ :=
  KsaAnalysis.filecheck_expr env e.

Definition api_ana_filecheck_stmt
  (env : KsaAnalysis.fc_env) (ret_ty : KsaAnalysis.fc_typ) (s : KsaAnalysis.fc_stmt) : bool :=
  KsaAnalysis.filecheck_stmt env ret_ty s.

(* ========================================================================= *)
(* 3. Pillar 3: C & ACSL AST Printers (KSA-PRINT-01..06)                     *)
(* ========================================================================= *)

Definition api_print_c_stmt (s : KsaPrintingCore.c_stmt) : list KsaPrintingCore.c_tok :=
  KsaPrintingCore.print_c_stmt s.

Definition api_print_c_stmt_upstream (s : KsaPrintingCore.c_stmt) : list KsaPrintingCore.c_tok :=
  KsaPrintingCore.print_c_stmt_upstream s.

Definition api_parse_c_stmt (ts : list KsaPrintingCore.c_tok) : ksa_res KsaPrintingCore.c_stmt :=
  KsaPrintingCore.parse_c_stmt ts.

Definition api_print_lterm (dbg : bool) (t : KsaPrintingCore.lterm) : list KsaPrintingCore.lt_tok :=
  KsaPrintingCore.print_lterm_raw dbg t.

Definition api_print_lterm_upstream (dbg : bool) (t : KsaPrintingCore.lterm)
  : list KsaPrintingCore.lt_tok :=
  KsaPrintingCore.print_lterm_upstream_raw dbg t.

Definition api_parse_lterm
  (ty_list : list (Z * KsaPrintingCore.ltype)) (ts : list KsaPrintingCore.lt_tok)
  : ksa_res KsaPrintingCore.lterm :=
  KsaPrintingCore.parse_lterm (fun id => assoc_ltype_lookup id ty_list) ts.

Definition api_eval_lterm (env_list : list (Z * Z)) (t : KsaPrintingCore.lterm) : Z * Z :=
  KsaPrintingCore.eval_lterm (fun id => assoc_z_lookup id env_list) t.

Definition api_elide_if_goto (next_id : Z) (print_as_is : bool) (s : KsaPrintingCore.annot_stmt)
  : KsaPrintingCore.annot_stmt :=
  KsaPrintingCore.elide_if_goto next_id print_as_is s.

Definition api_elide_if_goto_upstream (next_id : Z) (print_as_is : bool) (s : KsaPrintingCore.annot_stmt)
  : KsaPrintingCore.annot_stmt :=
  KsaPrintingCore.elide_if_goto_upstream next_id print_as_is s.

Definition api_encode_c_string (bs : bstring) : bstring :=
  KsaPrinting.encode_c_string bs.

Definition api_encode_asm_string_upstream (bs : bstring) : bstring :=
  KsaPrinting.encode_asm_string_upstream bs.

Definition api_decode_c_string (cs : bstring) : ksa_res bstring :=
  KsaPrinting.decode_c_string cs.

Definition api_unspec_seq_open (req_braces in_ghost keep_comments : bool) : bstring :=
  KsaPrinting.unspec_seq_open req_braces in_ghost keep_comments.

Definition api_unspec_seq_open_upstream (req_braces in_ghost keep_comments : bool) : bstring :=
  KsaPrinting.unspec_seq_open_upstream req_braces in_ghost keep_comments.

Definition api_scan_ghost_comment (s : bstring) : ksa_res (bstring * bstring) :=
  KsaPrinting.scan_ghost_comment s.

Definition api_needs_lexpr_inner_parens (p : Z) : bool :=
  KsaPrinting.needs_lexpr_inner_parens p.

Definition api_needs_lexpr_inner_parens_upstream (k : KsaPrinting.acsl_compound_kind) (p : Z) : bool :=
  KsaPrinting.needs_lexpr_inner_parens_upstream k p.

Definition api_print_acsl_label (s : bstring) : bstring :=
  KsaPrinting.print_acsl_label s.

Definition api_print_acsl_label_upstream (s : bstring) : bstring :=
  KsaPrinting.print_acsl_label_upstream s.

Definition api_parse_acsl_label (s : bstring) : ksa_res bstring :=
  KsaPrinting.parse_acsl_label s.

Definition api_fold_pand_chain (p : KsaPrinting.named_pred) : KsaPrinting.named_pred :=
  KsaPrinting.fold_pand_chain p.

Definition api_fold_pand_chain_upstream (p : KsaPrinting.named_pred) : KsaPrinting.named_pred :=
  KsaPrinting.fold_pand_chain_upstream p.

Definition api_print_attrparam (a : KsaPrinting.attrparam) : list KsaPrinting.ap_tok :=
  KsaPrinting.print_attrparam a.

Definition api_print_attrparam_upstream (a : KsaPrinting.attrparam) : list KsaPrinting.ap_tok :=
  KsaPrinting.print_attrparam_upstream a.

Definition api_parse_attrparam (ts : list KsaPrinting.ap_tok) : ksa_res KsaPrinting.attrparam :=
  KsaPrinting.parse_attrparam ts.

Definition api_print_c_expr (e : KsaPrinting.c_expr) : list KsaPrinting.ce_tok :=
  KsaPrinting.print_c_expr e.

Definition api_parse_c_expr (ts : list KsaPrinting.ce_tok) : ksa_res KsaPrinting.c_expr :=
  KsaPrinting.parse_c_expr ts.

Definition api_print_acsl_pred (p : KsaPrinting.acsl_pred) : list KsaPrinting.apred_tok :=
  KsaPrinting.print_acsl_pred p.

Definition api_parse_acsl_pred (ts : list KsaPrinting.apred_tok) : ksa_res KsaPrinting.acsl_pred :=
  KsaPrinting.parse_acsl_pred ts.

(* ========================================================================= *)
(* 4. Pillar 4: Libc Core (KSA-LIBC-CORE-01..08)                             *)
(* ========================================================================= *)

Definition api_libc_memset (n : nat) (c : Z) : list Z :=
  KsaLibcCore.memset_verified n c.

Definition api_libc_memset_post (buf : list Z) (c : Z) : bool :=
  KsaLibcCore.memset_post_verified buf c.

Definition api_libc_memset_post_upstream (buf : list Z) (c : Z) : bool :=
  KsaLibcCore.memset_post_upstream buf c.

Definition api_libc_memchr_idx (buf : list Z) (c : Z) : option nat :=
  KsaLibcCore.memchr_idx_verified buf c.

Definition api_libc_memchr_idx_upstream (buf : list Z) (c : Z) : option nat :=
  KsaLibcCore.memchr_idx_upstream buf c.

Definition api_libc_ftell_post (errno_pre res errno_post : Z) : bool :=
  KsaLibcCore.ftell_post_verified errno_pre res errno_post.

Definition api_libc_ftell_post_upstream (errno_pre res errno_post : Z) : bool :=
  KsaLibcCore.ftell_post_upstream errno_pre res errno_post.

Definition api_libc_ungetc_post (c res : Z) : bool :=
  KsaLibcCore.ungetc_post_verified c res.

Definition api_libc_ungetc_post_upstream (c res : Z) : bool :=
  KsaLibcCore.ungetc_post_upstream c res.

Definition api_libc_fgetpos_post (res : Z) (pos_init : bool) : bool :=
  KsaLibcCore.fgetpos_post_verified res pos_init.

Definition api_libc_fgetpos_post_upstream (res : Z) (pos_init : bool) : bool :=
  KsaLibcCore.fgetpos_post_upstream res pos_init.

Definition api_libc_strnlen (acsl_sl n : Z) : Z :=
  KsaLibcCore.strnlen_verified acsl_sl n.

Definition api_libc_strnlen_upstream (acsl_sl n : Z) : Z :=
  KsaLibcCore.strnlen_upstream acsl_sl n.

Definition api_libc_strncat_len (dst_len acsl_sl n : Z) : Z :=
  KsaLibcCore.strncat_len_verified dst_len acsl_sl n.

Definition api_libc_strncat_len_upstream (dst_len acsl_sl n : Z) : Z :=
  KsaLibcCore.strncat_len_upstream dst_len acsl_sl n.

Definition api_libc_strtod_assigns (has_endptr : bool) : zone :=
  KsaLibcCore.strtod_assigns_verified has_endptr.

Definition api_libc_strtod_assigns_upstream (has_endptr : bool) : zone :=
  KsaLibcCore.strtod_assigns_upstream has_endptr.

Definition api_libc_strtol_cannot_convert_post
  (errno_pre res errno_post : Z) (has_endptr : bool) (endptr_post nptr : Z) : bool :=
  KsaLibcCore.strtol_cannot_convert_post_verified errno_pre res errno_post has_endptr endptr_post nptr.

Definition api_libc_strtol_cannot_convert_post_upstream (errno_pre res errno_post : Z) : bool :=
  KsaLibcCore.strtol_cannot_convert_post_upstream errno_pre res errno_post.

Definition api_libc5_assigns (f : KsaLibcCore.libc5_fn) (n : Z) : zone :=
  KsaLibcCore.libc5_assigns_verified f n.

Definition api_libc5_assigns_upstream (f : KsaLibcCore.libc5_fn) (n : Z) : zone :=
  KsaLibcCore.libc5_assigns_upstream f n.

Definition api_libc6_assigns (f : KsaLibcCore.libc6_fn) (n : Z) : zone :=
  KsaLibcCore.libc6_assigns_verified f n.

Definition api_libc6_assigns_upstream (f : KsaLibcCore.libc6_fn) (n : Z) : zone :=
  KsaLibcCore.libc6_assigns_upstream f n.

Definition api_libc_strcasecmp (s1 s2 : bstring) : Z :=
  KsaLibcCore.strcasecmp_verified s1 s2.

Definition api_libc_strcasecmp_upstream (s1 s2 : bstring) : Z :=
  KsaLibcCore.strcasecmp_upstream s1 s2.

Definition api_libc_isblank (c : Z) : Z :=
  KsaLibcCore.isblank_verified c.

Definition api_libc_isblank_upstream (c : Z) : Z :=
  KsaLibcCore.isblank_upstream c.

Definition api_libc_scanf_exec
  (fmt : list KsaLibcCore.scanf_spec) (args : list KsaLibcCore.scanf_arg_type) (max_ok : nat)
  : KsaLibcCore.scanf_outcome :=
  KsaLibcCore.scanf_exec_verified fmt args max_ok.

Definition api_libc_scanf_exec_upstream
  (fmt : list KsaLibcCore.scanf_spec) (args : list KsaLibcCore.scanf_arg_type) (max_ok : nat)
  : KsaLibcCore.scanf_outcome :=
  KsaLibcCore.scanf_exec_upstream fmt args max_ok.

Definition api_libc_imaxdiv_pre (numer denom : Z) : bool :=
  KsaLibcCore.imaxdiv_pre_verified numer denom.

Definition api_libc_imaxdiv_pre_upstream (numer denom : Z) : bool :=
  KsaLibcCore.imaxdiv_pre_upstream numer denom.

Definition api_libc_imaxdiv_exec (numer denom : Z) : ksa_res (Z * Z) :=
  KsaLibcCore.imaxdiv_exec_verified numer denom.

Definition api_libc_renameat_pre (oldfd newfd : Z) : bool :=
  KsaLibcCore.renameat_pre_verified oldfd newfd.

Definition api_libc_renameat_pre_upstream (oldfd newfd : Z) : bool :=
  KsaLibcCore.renameat_pre_upstream oldfd newfd.

Definition api_libc_perror_pre (s : option bstring) : bool :=
  KsaLibcCore.perror_pre_verified s.

Definition api_libc_perror_pre_upstream (s : option bstring) : bool :=
  KsaLibcCore.perror_pre_upstream s.

(* ========================================================================= *)
(* 5. Pillar 5: Libc Math / Fenv / Stdatomic (KSA-MATH/FENV/ATOMIC)          *)
(* ========================================================================= *)

Definition api_math_f64_classify (bits : Z) : KsaLibcMath.fp_class :=
  KsaLibcMath.f64_classify bits.

Definition api_math_f32_classify (bits : Z) : KsaLibcMath.fp_class :=
  KsaLibcMath.f32_classify bits.

Definition api_math_frexp_check_post (x_bits r_bits : Z) : bool :=
  KsaLibcMath.frexp_check_post_verified x_bits r_bits.

Definition api_math_frexp_check_post_upstream (x_bits r_bits : Z) : bool :=
  KsaLibcMath.frexp_check_post_upstream x_bits r_bits.

Definition api_math_frexp_b64_normal_bits (x_bits : Z) : Z * Z :=
  KsaLibcMath.frexp_b64_normal_bits x_bits.

Definition api_math_fmod_behaviors (cx cy : KsaLibcMath.fp_class)
  : list KsaLibcMath.fmod_behavior :=
  KsaLibcMath.fmod_behaviors_verified cx cy.

Definition api_math_fmod_behaviors_upstream (cx cy : KsaLibcMath.fp_class)
  : list KsaLibcMath.fmod_behavior :=
  KsaLibcMath.fmod_behaviors_upstream cx cy.

Definition api_math_sqrt_rounded_post (x_num x_den r_num r_den : Z) : bool :=
  KsaLibcMath.sqrt_rounded_post_verified x_num x_den r_num r_den.

Definition api_math_sqrt_exact_eq_upstream (x_num x_den r_num r_den : Z) : bool :=
  KsaLibcMath.sqrt_exact_eq_upstream x_num x_den r_num r_den.

Definition api_math_atan2_assigns : zone :=
  KsaLibcMath.atan2_assigns_verified.

Definition api_math_atan2_assigns_upstream : zone :=
  KsaLibcMath.atan2_assigns_upstream.

Definition api_math_expf_no_error_guard (x_bits : Z) : bool :=
  KsaLibcMath.expf_no_error_guard_verified x_bits.

Definition api_math_expf_no_error_guard_upstream (x_bits : Z) : bool :=
  KsaLibcMath.expf_no_error_guard_upstream x_bits.

Definition api_math_powf_finite_guard (mag_exp : Z) : bool :=
  KsaLibcMath.powf_finite_guard_verified mag_exp.

Definition api_math_powf_finite_guard_upstream (mag_exp : Z) : bool :=
  KsaLibcMath.powf_finite_guard_upstream mag_exp.

Definition api_math_finite_double (bits : Z) : bool :=
  KsaLibcMath.finite_double_verified bits.

Definition api_math_finite_double_upstream (bits : Z) : bool :=
  KsaLibcMath.finite_double_upstream bits.

Definition api_math_float_macro_kind (m : KsaLibcMath.float_macro_id) : c_float_kind :=
  KsaLibcMath.float_macro_kind_verified m.

Definition api_math_float_macro_kind_upstream (m : KsaLibcMath.float_macro_id) : c_float_kind :=
  KsaLibcMath.float_macro_kind_upstream m.

Definition api_fenv_fesetenv (p : KsaLibcMath.fenv_ptr) : ksa_res Z :=
  KsaLibcMath.fesetenv_verified p.

Definition api_fenv_fesetenv_upstream (p : KsaLibcMath.fenv_ptr) : ksa_res Z :=
  KsaLibcMath.fesetenv_upstream p.

Definition api_fenv_feupdateenv (cur : Z) (p : KsaLibcMath.fenv_ptr) : ksa_res Z :=
  KsaLibcMath.feupdateenv_verified cur p.

Definition api_fenv_feupdateenv_upstream (cur : Z) (p : KsaLibcMath.fenv_ptr) : ksa_res Z :=
  KsaLibcMath.feupdateenv_upstream cur p.

Definition api_fenv_fetestexcept (hw_state excepts : Z) : Z :=
  KsaLibcMath.fetestexcept_verified hw_state excepts.

Definition api_fenv_fetestexcept_upstream (hw_state excepts : Z) : Z :=
  KsaLibcMath.fetestexcept_upstream hw_state excepts.

Definition api_atomic_load (k : c_int_kind) (raw_bits : Z) : Z :=
  KsaLibcMath.atomic_load_verified k raw_bits.

Definition api_atomic_load_upstream (k : c_int_kind) (raw_bits : Z) : Z :=
  KsaLibcMath.atomic_load_upstream k raw_bits.

Definition api_atomic_store_size (ptr_sz obj_sz : Z) : Z :=
  KsaLibcMath.atomic_store_size_verified ptr_sz obj_sz.

Definition api_atomic_store_size_upstream (ptr_sz obj_sz : Z) : Z :=
  KsaLibcMath.atomic_store_size_upstream ptr_sz obj_sz.

Definition api_atomic_store_postinc (idx : Z) : Z * Z :=
  KsaLibcMath.atomic_store_postinc_verified idx.

Definition api_atomic_store_postinc_upstream (idx : Z) : Z * Z :=
  KsaLibcMath.atomic_store_postinc_upstream idx.

Definition api_atomic_be_cas_bytes (desired : Z) (obj_sz : nat) : list Z :=
  KsaLibcMath.be_cas_desired_bytes_verified desired obj_sz.

Definition api_atomic_be_cas_bytes_upstream (desired : Z) (obj_sz : nat) : list Z :=
  KsaLibcMath.be_cas_desired_bytes_upstream desired obj_sz.

Definition api_atomic_be_bytes_to_z (bs : list Z) : Z :=
  KsaLibcMath.be_bytes_to_z bs.

Definition api_atomic_resolve_gcc_sym (sym : bstring) : bool :=
  KsaLibcMath.resolve_gcc_atomic_symbol_verified sym.

Definition api_atomic_resolve_gcc_sym_upstream (sym : bstring) : bool :=
  KsaLibcMath.resolve_gcc_atomic_symbol_upstream sym.

(* ========================================================================= *)
(* 6. Pillar 6: Libc POSIX (KSA-POSIX-01..05)                                *)
(* ========================================================================= *)

Definition api_posix_strftime_post (max res : Z) : bool :=
  KsaLibcPosix.strftime_post_verified max res.

Definition api_posix_strftime_post_upstream (max res : Z) : bool :=
  KsaLibcPosix.strftime_post_upstream max res.

Definition api_posix_clock_gettime_post (clk res err : Z) : bool :=
  KsaLibcPosix.clock_gettime_post_verified clk res err.

Definition api_posix_clock_gettime_post_upstream (clk res : Z) : bool :=
  KsaLibcPosix.clock_gettime_post_upstream clk res.

Definition api_posix_timegm_post (res : Z) : bool :=
  KsaLibcPosix.timegm_post_verified res.

Definition api_posix_timegm_post_upstream (res : Z) : bool :=
  KsaLibcPosix.timegm_post_upstream res.

Definition api_posix_ctime_r_assigns (buf : loc_id) : zone :=
  KsaLibcPosix.ctime_r_assigns_verified buf.

Definition api_posix_ctime_r_assigns_upstream (buf : loc_id) : zone :=
  KsaLibcPosix.ctime_r_assigns_upstream buf.

Definition api_posix_setitimer_post (old_is_null old_init : bool) : bool :=
  KsaLibcPosix.setitimer_post_verified old_is_null old_init.

Definition api_posix_setitimer_post_upstream (old_is_null old_init : bool) : bool :=
  KsaLibcPosix.setitimer_post_upstream old_is_null old_init.

Definition api_posix_recvmsg_post (iovlens : list Z) (msg_trunc : bool) (res : Z) : bool :=
  KsaLibcPosix.recvmsg_post_verified iovlens msg_trunc res.

Definition api_posix_recvmsg_post_upstream (iovlens : list Z) (res : Z) : bool :=
  KsaLibcPosix.recvmsg_post_upstream iovlens res.

Definition api_posix_accept_assigns
  (sock_loc addr_loc addrlen_loc : loc_id) (addr_len : Z) (addr_is_null : bool) : zone :=
  KsaLibcPosix.accept_assigns_verified sock_loc addr_loc addrlen_loc addr_len addr_is_null.

Definition api_posix_accept_assigns_upstream (sock_loc addr_loc : loc_id) (addr_len : Z) : zone :=
  KsaLibcPosix.accept_assigns_upstream sock_loc addr_loc addr_len.

Definition api_posix_getsockname_post (old_len new_len written_bytes : Z) : bool :=
  KsaLibcPosix.getsockname_post_verified old_len new_len written_bytes.

Definition api_posix_getsockname_post_upstream (old_len new_len : Z) : bool :=
  KsaLibcPosix.getsockname_post_upstream old_len new_len.

Definition api_posix_recv_post (len flags res init_bytes : Z) : bool :=
  KsaLibcPosix.recv_post_verified len flags res init_bytes.

Definition api_posix_recv_post_upstream (len flags res init_bytes : Z) : bool :=
  KsaLibcPosix.recv_post_upstream len flags res init_bytes.

Definition api_posix_getaddrinfo_post (res : Z) : bool :=
  KsaLibcPosix.getaddrinfo_post_verified res.

Definition api_posix_getaddrinfo_post_upstream (res : Z) : bool :=
  KsaLibcPosix.getaddrinfo_post_upstream res.

Definition api_posix_dup_post (res : Z) : bool :=
  KsaLibcPosix.dup_post_verified res.

Definition api_posix_dup_post_upstream (fildes res : Z) : bool :=
  KsaLibcPosix.dup_post_upstream fildes res.

Definition api_posix_getgroups_assigns (grouplist_loc : loc_id) (gidsetsize : Z) : zone :=
  KsaLibcPosix.getgroups_assigns_verified grouplist_loc gidsetsize.

Definition api_posix_getgroups_assigns_upstream : zone :=
  KsaLibcPosix.getgroups_assigns_upstream.

Definition api_posix_getopt_assigns : zone :=
  KsaLibcPosix.getopt_assigns_verified.

Definition api_posix_getopt_assigns_upstream : zone :=
  KsaLibcPosix.getopt_assigns_upstream.

Definition api_posix_getopt_long_pre (q : c_qual) (readable : bool) : bool :=
  KsaLibcPosix.getopt_long_longopts_pre_verified q readable.

Definition api_posix_getopt_long_pre_upstream (q : c_qual) (readable : bool) : bool :=
  KsaLibcPosix.getopt_long_longopts_pre_upstream q readable.

Definition api_posix_pthread_cond_wait_post (res : Z) : bool :=
  KsaLibcPosix.pthread_cond_wait_post_verified res.

Definition api_posix_pthread_cond_wait_post_upstream (res : Z) : bool :=
  KsaLibcPosix.pthread_cond_wait_post_upstream res.

Definition api_posix_pthread_mutex_lock_post (res : Z) : bool :=
  KsaLibcPosix.pthread_mutex_lock_post_verified res.

Definition api_posix_pthread_mutex_lock_post_upstream (res : Z) : bool :=
  KsaLibcPosix.pthread_mutex_lock_post_upstream res.

Definition api_posix_pthread_once_assigns (once_loc : loc_id) (cb_footprint : zone) : zone :=
  KsaLibcPosix.pthread_once_assigns_verified once_loc cb_footprint.

Definition api_posix_pthread_once_assigns_upstream (once_loc : loc_id) : zone :=
  KsaLibcPosix.pthread_once_assigns_upstream once_loc.

Definition api_posix_pthread_sigmask_post (res : Z) : bool :=
  KsaLibcPosix.pthread_sigmask_post_verified res.

Definition api_posix_pthread_sigmask_post_upstream (res : Z) : bool :=
  KsaLibcPosix.pthread_sigmask_post_upstream res.

Definition api_posix_msgrcv_assigns (msgp_loc : loc_id) (msgsz : Z) : zone :=
  KsaLibcPosix.msgrcv_assigns_verified msgp_loc msgsz.

Definition api_posix_msgrcv_assigns_upstream (msgp_loc : loc_id) (msgsz : Z) : zone :=
  KsaLibcPosix.msgrcv_assigns_upstream msgp_loc msgsz.

Definition api_posix_utimensat_assigns (fs_loc : loc_id) : zone :=
  KsaLibcPosix.utimensat_assigns_verified fs_loc.

Definition api_posix_utimensat_assigns_upstream (fs_loc : loc_id) : zone :=
  KsaLibcPosix.utimensat_assigns_upstream fs_loc.

Definition api_posix_waitpid_post (res : Z) (stat_is_null stat_init : bool) : bool :=
  KsaLibcPosix.waitpid_post_verified res stat_is_null stat_init.

Definition api_posix_waitpid_post_upstream (res : Z) (stat_is_null stat_init : bool) : bool :=
  KsaLibcPosix.waitpid_post_upstream res stat_is_null stat_init.

Definition api_posix_sendfile_post (off_is_null off_init : bool) : bool :=
  KsaLibcPosix.sendfile_post_verified off_is_null off_init.

Definition api_posix_sendfile_post_upstream (off_is_null off_init : bool) : bool :=
  KsaLibcPosix.sendfile_post_upstream off_is_null off_init.

Definition api_posix_pselect_const_pre
  (timeout_q sigmask_q : c_qual) (timeout_readable sigmask_readable : bool) : bool :=
  KsaLibcPosix.pselect_const_pre_verified timeout_q sigmask_q timeout_readable sigmask_readable.

Definition api_posix_pselect_const_pre_upstream
  (timeout_q sigmask_q : c_qual) (timeout_readable sigmask_readable : bool) : bool :=
  KsaLibcPosix.pselect_const_pre_upstream timeout_q sigmask_q timeout_readable sigmask_readable.

Definition api_posix_setrlimit_assigns (rlim_state_loc : loc_id) : zone :=
  KsaLibcPosix.setrlimit_assigns_verified rlim_state_loc.

Definition api_posix_setrlimit_assigns_upstream (rlim_state_loc rlp_loc : loc_id) : zone :=
  KsaLibcPosix.setrlimit_assigns_upstream rlim_state_loc rlp_loc.

(* ========================================================================= *)
(* 6b. Wave 1D share/libc Soundness Models (#44, #72, #93, #96, #97, #101, #102) *)
(* ========================================================================= *)

Definition api_libc_strlcat_post (d0 s0 n d_post res : Z) : bool :=
  KsaLibcSoundnessV18.strlcat_post_verified d0 s0 n d_post res.

Definition api_libc_strlcat_post_upstream (d0 s0 n d_post res : Z) : bool :=
  KsaLibcSoundnessV18.strlcat_post_upstream d0 s0 n d_post res.

Definition api_libc_pclose_assigns : zone :=
  KsaLibcSoundnessV18.pclose_assigns_verified.

Definition api_libc_pclose_assigns_upstream : zone :=
  KsaLibcSoundnessV18.pclose_assigns_upstream.

Definition api_libc_realpath_disjoint_ok (file_nonnull res_nonnull allocable : bool) : bool :=
  KsaLibcSoundnessV18.realpath_disjoint_ok_verified file_nonnull res_nonnull allocable.

Definition api_libc_realpath_disjoint_ok_upstream (file_nonnull res_nonnull allocable : bool) : bool :=
  KsaLibcSoundnessV18.realpath_disjoint_ok_upstream file_nonnull res_nonnull allocable.

Definition api_libc_freopen_post (stream_loc res_loc : loc_id) : bool :=
  KsaLibcSoundnessV18.freopen_post_verified stream_loc res_loc.

Definition api_libc_freopen_post_upstream (stream_loc res_loc : loc_id) : bool :=
  KsaLibcSoundnessV18.freopen_post_upstream stream_loc res_loc.

Definition api_libc_iconv_assigns (outlen : Z) : zone :=
  KsaLibcSoundnessV18.iconv_assigns_verified outlen.

Definition api_libc_iconv_assigns_upstream (outlen : Z) : zone :=
  KsaLibcSoundnessV18.iconv_assigns_upstream outlen.

Definition api_libc_format_length_reads (fmt : loc_id) (len : Z) : zone :=
  KsaLibcSoundnessV18.format_length_reads_verified fmt len.

Definition api_libc_format_length_reads_upstream (fmt : loc_id) (len : Z) : zone :=
  KsaLibcSoundnessV18.format_length_reads_upstream fmt len.

Definition api_libc_wformat_length_reads (fmt : loc_id) (wlen : Z) : zone :=
  KsaLibcSoundnessV18.wformat_length_reads_verified fmt wlen.

Definition api_libc_wformat_length_reads_upstream (fmt : loc_id) (wlen : Z) : zone :=
  KsaLibcSoundnessV18.wformat_length_reads_upstream fmt wlen.

(* ========================================================================= *)
(* 7. Interface Specification Theorems (100% Closed under global context)    *)
(* ========================================================================= *)

Theorem api_var_scanf_arg_dir_spec : forall s base buf_len elem_sz,
  1 <= buf_len -> 1 <= elem_sz ->
  zone_sub (KsaVariadic.scanf_actual_write_zone base buf_len elem_sz s)
           (KsaVariadic.scanf_param_assigns base buf_len elem_sz (api_var_scanf_arg_dir s)).
Proof.
  exact KsaVariadic.scanf_arg_dir_covers_c99_writes.
Qed.

Theorem api_var_static_string_spec : forall g s,
  api_var_static_string g = Some s <->
  KsaVariadic.global_fmt_immutable g /\ KsaVariadic.gfv_init g = Some s.
Proof.
  exact KsaVariadic.static_string_iff_immutable.
Qed.

Theorem api_var_printf_s_precond_spec : forall b prec,
  api_var_printf_s_precond b prec = KsaVariadic.c99_printf_s_safe b prec.
Proof.
  exact KsaVariadic.printf_s_precond_sound.
Qed.

Theorem api_var_buffer_get_spec : forall ws i c i',
  (i < length ws)%nat -> api_var_buffer_get ws i = (c, i') -> i' = S i.
Proof.
  exact KsaVariadic.buffer_get_strict_progress.
Qed.

Theorem api_var_va_start_find_vpar_spec : forall fs,
  KsaVariadic.has_vpar fs = false ->
  api_var_va_start_find_vpar (KsaVariadic.add_vpar fs) = KOk KsaVariadic.make_vpar.
Proof.
  exact KsaVariadic.va_start_find_vpar_after_add_vpar.
Qed.

Theorem api_var_type_int_lm_spec : forall lm c k sgn,
  KsaVariadic.int_conv_signedness c = Some sgn ->
  api_var_type_int_lm lm c = Some k ->
  c_int_signed k = match sgn with
                   | KsaVariadic.CSigned => true
                   | KsaVariadic.CUnsigned => false
                   end.
Proof.
  exact KsaVariadic.type_int_lm_preserves_signedness.
Qed.

Theorem api_var_printf_s_precond_plan_spec : forall b dyn_prec prec,
  KsaVariadic.eval_printf_s_plan b dyn_prec (api_var_printf_s_precond_plan prec) =
  api_var_printf_s_precond b
    (match prec with
     | KsaVariadic.PNone => None
     | KsaVariadic.PInt n => Some n
     | KsaVariadic.PStar => Some dyn_prec
     end).
Proof.
  exact KsaVariadic.printf_s_precond_plan_sound.
Qed.

Theorem api_var_scanf_init_plan_spec : forall out_idx ret_val is_init,
  exists plan,
    api_var_scanf_init_plan true false false out_idx = (Some plan, out_idx + 1) /\
    KsaVariadic.eval_scanf_init_plan ret_val is_init plan =
    api_var_scanf_ensures_init out_idx ret_val is_init.
Proof.
  exact KsaVariadic.scanf_init_plan_sound.
Qed.

Theorem api_ana_expand_destructors_spec :
  forall p cases target_sid destr_sid vla_id fallthrough,
    ~ In destr_sid (map KsaAnalysisCore.st_id p) ->
    fallthrough <> target_sid ->
    KsaAnalysisCore.switch_well_formed p cases ->
    let '(p', cases') := api_ana_expand_destructors p cases target_sid destr_sid vla_id in
    KsaAnalysisCore.switch_well_formed p' cases' /\
    (forall scrutinee,
       api_ana_switch_dispatch p' cases' fallthrough scrutinee =
       KsaAnalysisCore.remap_sid target_sid destr_sid
         (api_ana_switch_dispatch p cases fallthrough scrutinee)).
Proof.
  exact KsaAnalysisCore.fixed_destructor_switch_label_move_satisfies_spec.
Qed.

Theorem api_ana_may_overlap_lval_spec : forall addr lv1 lv2,
  KsaAnalysisCore.valid_addr_env addr ->
  addr lv1 = addr lv2 ->
  api_ana_may_overlap_lval lv1 lv2 = true.
Proof.
  exact KsaAnalysisCore.fixed_undef_seq_field_addrof_satisfies_spec.
Qed.

Theorem api_ana_find_offset_spec : forall fields offset req_size res,
  KsaAnalysisCore.fields_disjoint fields ->
  0 < req_size ->
  api_ana_find_offset fields offset req_size = Some res ->
  KsaAnalysisCore.matched_volatile res = false ->
  ~ KsaAnalysisCore.range_overlaps_volatile fields offset req_size.
Proof.
  exact KsaAnalysisCore.fixed_find_offset_bitfield_width_satisfies_spec.
Qed.

Theorem api_ana_service_graph_compute_spec : forall edges order init_list,
  (forall u v, In (u, v) edges -> In v order) ->
  KsaAnalysis.sg_edge_invariant edges (api_ana_service_graph_compute edges order init_list).
Proof.
  intros edges order init_list Hcov.
  exact (KsaAnalysis.fixed_service_graph_fixpoint_satisfies_spec
           edges order (fun v => assoc_sg_lookup v init_list) Hcov).
Qed.

Theorem api_ana_exn_dispatch_spec : forall stack active_ty th,
  KsaAnalysis.cpp_exn_spec stack (KsaAnalysis.effective_exn_ty active_ty th)
    (api_ana_exn_dispatch stack active_ty th).
Proof.
  intros stack active_ty th.
  exact (proj1 (KsaAnalysis.fixed_exn_flow_dispatch_satisfies_spec stack active_ty th)).
Qed.

Theorem api_ana_logic_deps_pred_spec :
  forall pure_fn mem_fn
    (Hext : forall s1 s2 vs,
       (forall b off, KsaAnalysis.ls_mem s1 b off = KsaAnalysis.ls_mem s2 b off) ->
       (forall b, KsaAnalysis.ls_alloc s1 b = KsaAnalysis.ls_alloc s2 b) ->
       mem_fn s1 vs = mem_fn s2 vs)
    p s1 s2,
    KsaAnalysis.states_agree_on (api_ana_logic_deps_pred p) s1 s2 ->
    KsaAnalysis.eval_acsl_pred pure_fn mem_fn s1 p =
    KsaAnalysis.eval_acsl_pred pure_fn mem_fn s2 p.
Proof.
  exact KsaAnalysis.fixed_logic_deps_tapp_and_valid_satisfies_spec.
Qed.

Theorem api_print_c_stmt_spec : forall s,
  KsaPrintingCore.wf_c_stmt s ->
  api_parse_c_stmt (api_print_c_stmt s) = KOk s.
Proof.
  exact KsaPrintingCore.c_stmt_dangling_else_roundtrip.
Qed.

Theorem api_print_lterm_spec : forall ty_list env_list dbg t,
  KsaPrintingCore.lterm_well_typed t = true ->
  KsaPrintingCore.lterm_vars_match (fun id => assoc_ltype_lookup id ty_list) t ->
  exists t',
    api_parse_lterm ty_list (api_print_lterm dbg t) = KOk t' /\
    KsaPrintingCore.lterm_type t' = KsaPrintingCore.lterm_type t /\
    api_eval_lterm env_list t' = api_eval_lterm env_list t.
Proof.
  intros ty_list env_list dbg t Hwt Hvm.
  exact (KsaPrintingCore.lterm_print_parse_preserves_type_and_eval
           (fun id => assoc_ltype_lookup id ty_list)
           (fun id => assoc_z_lookup id env_list) dbg t Hwt Hvm).
Qed.

Theorem api_elide_if_goto_spec : forall next_id print_as_is s,
  KsaPrintingCore.count_spec_stmts (api_elide_if_goto next_id print_as_is s) =
  KsaPrintingCore.count_spec_stmts s.
Proof.
  exact KsaPrintingCore.if_goto_elide_preserves_contracts.
Qed.

Theorem api_encode_c_string_spec : forall bs,
  Forall (fun b => 0 <= b < 256) bs ->
  api_decode_c_string (api_encode_c_string bs) = KOk bs.
Proof.
  exact KsaPrinting.encode_c_string_roundtrip.
Qed.

Theorem api_print_acsl_label_spec : forall s,
  Forall (fun b => 0 <= b < 256) s ->
  api_parse_acsl_label (api_print_acsl_label s) = KOk s.
Proof.
  exact KsaPrinting.acsl_label_print_parse_roundtrip.
Qed.

Theorem api_print_c_expr_and_pred_spec :
  (forall e, api_parse_c_expr (api_print_c_expr e) = KOk e) /\
  (forall p, api_parse_acsl_pred (api_print_acsl_pred p) = KOk p).
Proof.
  split.
  - exact KsaPrinting.c_expr_print_parse_roundtrip.
  - exact KsaPrinting.acsl_pred_print_parse_roundtrip.
Qed.

Theorem api_libc_memset_memchr_spec : forall n c,
  api_libc_memset_post (api_libc_memset n c) c = true /\
  ((0 < n)%nat -> api_libc_memchr_idx (api_libc_memset n c) c = Some 0%nat).
Proof.
  pose proof KsaLibcCore.fixed_memset_memchr_satisfies_spec as [H1 [H2 _]].
  intros n c. split; [exact (proj1 (H1 n c)) | exact (H2 n c)].
Qed.

Theorem api_libc_strnlen_spec : forall sl n,
  0 <= n -> 0 <= api_libc_strnlen sl n <= n.
Proof.
  exact (proj1 KsaLibcCore.fixed_strnlen_nstring_satisfies_spec).
Qed.

Theorem api_libc_imaxdiv_spec : forall n d,
  Integers.Int64.min_signed <= n <= Integers.Int64.max_signed ->
  Integers.Int64.min_signed <= d <= Integers.Int64.max_signed ->
  api_libc_imaxdiv_pre n d = true ->
  exists q r,
    api_libc_imaxdiv_exec n d = KOk (q, r) /\
    Integers.Int64.min_signed <= q <= Integers.Int64.max_signed /\
    Integers.Int64.min_signed <= r <= Integers.Int64.max_signed /\
    n = d * q + r.
Proof.
  exact (proj1 KsaLibcCore.fixed_imaxdiv_renameat_perror_satisfies_spec).
Qed.

Theorem api_math_frexp_and_fmod_spec :
  (forall x_bits,
     0 <= x_bits < Z.pow 2 64 ->
     api_math_f64_classify x_bits = KsaLibcMath.FPNormal ->
     api_math_frexp_check_post x_bits (fst (api_math_frexp_b64_normal_bits x_bits)) = true) /\
  (forall cx cy, length (api_math_fmod_behaviors cx cy) = 1%nat).
Proof.
  split.
  - exact KsaLibcMath.frexp_b64_normal_bits_sound.
  - exact KsaLibcMath.fmod_behaviors_verified_complete_disjoint.
Qed.

Theorem api_fenv_and_atomic_spec :
  (forall hw_state excepts,
     Z.land (api_fenv_fetestexcept hw_state excepts) excepts =
     api_fenv_fetestexcept hw_state excepts) /\
  (forall k raw_bits, api_c_int_in_range k (api_atomic_load k raw_bits) = true) /\
  (forall v, 0 <= v < Z.pow 2 32 ->
     api_atomic_be_bytes_to_z (api_atomic_be_cas_bytes v 4%nat) = v).
Proof.
  split; [exact KsaLibcMath.fetestexcept_verified_masked |
  split; [exact KsaLibcMath.atomic_load_verified_in_range |
          exact KsaLibcMath.be_cas_verified_u32_exact]].
Qed.

Theorem api_posix_contracts_spec :
  (forall clk res err,
     KsaLibcPosix.posix_clock_gettime_step clk res err ->
     api_posix_clock_gettime_post clk res err = true /\ res <> KsaLibcPosix.EINVAL) /\
  (forall iovlens msg_trunc res,
     KsaLibcPosix.posix_recvmsg_step iovlens msg_trunc res ->
     api_posix_recvmsg_post iovlens msg_trunc res = true) /\
  (forall res, KsaLibcPosix.posix_dup_step res -> api_posix_dup_post res = true) /\
  (forall res, In res KsaLibcPosix.pthread_sigmask_errors_verified ->
     api_posix_pthread_sigmask_post res = true) /\
  (forall msgp_loc msgsz off,
     0 <= msgsz -> 0 <= off < c_int_size CIKLong + msgsz ->
     api_zone_mem msgp_loc off (api_posix_msgrcv_assigns msgp_loc msgsz) = true).
Proof.
  split; [exact KsaLibcPosix.clock_gettime_verified_sound |
  split; [exact KsaLibcPosix.recvmsg_verified_sound |
  split; [exact KsaLibcPosix.dup_verified_sound |
  split; [exact KsaLibcPosix.pthread_sigmask_verified_sound |
          exact KsaLibcPosix.msgrcv_verified_covers_mtype_and_mtext]]]].
Qed.

Theorem api_libc_v18_soundness_spec :
  (forall d0 s0 n,
     0 <= d0 -> 0 <= s0 -> 0 <= n ->
     let '(d_post, res) := KsaLibcSoundnessV18.strlcat_step_c99 d0 s0 n in
     api_libc_strlcat_post d0 s0 n d_post res = true) /\
  (forall s,
     KsaLibcSoundnessV18.is_open_pipe_c99 s = true ->
     frame_sound api_libc_pclose_assigns s (KsaLibcSoundnessV18.pclose_step_c99 s)) /\
  (forall f r a, api_libc_realpath_disjoint_ok f r a = true) /\
  (forall stream_loc,
     api_libc_freopen_post stream_loc 0 = true /\
     api_libc_freopen_post stream_loc stream_loc = true) /\
  (forall outlen,
     0 < outlen ->
     zone_sub (KsaLibcSoundnessV18.iconv_written_c99 outlen) (api_libc_iconv_assigns outlen)) /\
  (forall fmt len off,
     0 <= len -> 0 <= off <= len ->
     api_zone_mem fmt off (api_libc_format_length_reads fmt len) = true) /\
  (forall fmt wlen idx,
     0 <= wlen -> 0 <= idx <= wlen ->
     api_zone_mem fmt (4 * idx) (api_libc_wformat_length_reads fmt wlen) = true).
Proof.
  pose proof KsaLibcSoundnessV18.fixed_libc_44_strlcat_satisfies_spec as [H44 _].
  pose proof KsaLibcSoundnessV18.fixed_libc_72_pclose_satisfies_spec as [_ [H72 _]].
  pose proof KsaLibcSoundnessV18.fixed_libc_96_freopen_satisfies_spec as [H96 _].
  pose proof KsaLibcSoundnessV18.fixed_libc_97_iconv_satisfies_spec as [_ [_ [H97 _]]].
  pose proof KsaLibcSoundnessV18.fixed_libc_101_format_length_satisfies_spec as [H101 _].
  pose proof KsaLibcSoundnessV18.fixed_libc_102_wformat_length_satisfies_spec as [H102 _].
  split; [exact H44 |
  split; [intros s Hs; exact (proj2 (H72 s Hs)) |
  split; [exact KsaLibcSoundnessV18.realpath_disjoint_ok_verified_all |
  split; [exact H96 |
  split; [exact H97 |
  split; [exact H101 | exact H102]]]]]].
Qed.
