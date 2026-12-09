(* NegativeWitnesses.v -- Stage 47 (KernelStdlibAux_core).

   Refutations of all 38 confirmed live Frama-C 35.0~~dev (Bromine) defects
   (#378-#415) spanning the kernel variadic translator, shared kernel
   analyses, C/ACSL AST printers, and share/libc ACSL contracts.

   For every defect, this file proves paired specification theorems:
   - [refute_buggy_<stem>]: the faithful [_upstream] model violates the
     universally quantified specification (stated as a negation [~ ...]);
   - [fixed_<stem>_satisfies_spec]: the verified model satisfies the exact
     same universally quantified specification.

   Catalogue (one line per defect; 38 confirmed live defects):

   WITNESS stem=ksa_var_01_scanf_assigns class=bug lines=src/kernel/services/ast_transformations/variadic/format_typer.ml:84-86,121-135,standard.ml:644-664,711-727 diff=KSA_VAR_01
   WITNESS stem=ksa_var_02_static_string class=bug lines=src/kernel/services/ast_transformations/variadic/standard.ml:388-396 diff=KSA_VAR_02
   WITNESS stem=ksa_var_03_neg_prec_scanf_init class=bug lines=src/kernel/services/ast_transformations/variadic/standard.ml:527-540,format_parser.ml:215 diff=KSA_VAR_03
   WITNESS stem=ksa_var_04_buffer_scanset_int128 class=bug lines=src/kernel/services/ast_transformations/variadic/format_parser.ml:134-160,232-242,standard.ml:642 diff=KSA_VAR_04
   WITNESS stem=ksa_var_05_va_start_ghost class=bug lines=src/kernel/services/ast_transformations/variadic/generic.ml:42-52,63-73 diff=KSA_VAR_05
   WITNESS stem=ksa_var_06_lm_sign_funptr class=bug lines=src/kernel/services/ast_transformations/variadic/format_typer.ml:38-96,translate.ml:97-116 diff=KSA_VAR_06
   WITNESS stem=ksa_ana_01_destructor_switch class=bug lines=src/kernel/services/analysis/destructors.ml:111-113,156-171 diff=KSA_ANA_01
   WITNESS stem=ksa_ana_02_undef_seq_faddrof class=bug lines=src/kernel/services/analysis/undefined_sequence.ml:41-49 diff=KSA_ANA_02
   WITNESS stem=ksa_ana_03_bit_utils_offset class=bug lines=src/kernel/services/analysis/bit_utils.ml:478-482,549-572 diff=KSA_ANA_03
   WITNESS stem=ksa_ana_04_service_graph_fixpoint class=bug lines=src/kernel/services/analysis/service_graph.ml:208-232,272-281 diff=KSA_ANA_04
   WITNESS stem=ksa_ana_05_exn_flow_dispatch class=bug lines=src/kernel/services/analysis/exn_flow.ml:535-541,774-781 diff=KSA_ANA_05
   WITNESS stem=ksa_ana_06_logic_deps_tapp_valid class=bug lines=src/kernel/services/analysis/logic_deps.ml:280-570 diff=KSA_ANA_06
   WITNESS stem=ksa_print_01_dangling_else_loop class=bug lines=src/kernel/services/ast_printing/cil_printer.ml:1337,1356-1365,1625-1655 diff=KSA_PRINT_01
   WITNESS stem=ksa_print_02_tcast_coercion_prec class=bug lines=src/kernel/services/ast_printing/cil_printer.ml:353,2687-2692 diff=KSA_PRINT_02
   WITNESS stem=ksa_print_03_if_goto_contract class=bug lines=src/kernel/services/ast_printing/cil_printer.ml:1547-1570 diff=KSA_PRINT_03
   WITNESS stem=ksa_print_04_asm_c_escape class=bug lines=src/kernel/services/ast_printing/cil_printer.ml:1160-1197 diff=KSA_PRINT_04
   WITNESS stem=ksa_print_05_ghost_unspec_comment class=bug lines=src/kernel/services/ast_printing/cil_printer.ml:1488-1495 diff=KSA_PRINT_05
   WITNESS stem=ksa_print_06_acsl_parens_labels_attrs class=bug lines=src/kernel/services/ast_printing/cil_printer.ml:102-104,2314-2818 diff=KSA_PRINT_06
   WITNESS stem=ksa_libc_core_01_memset_memchr class=bug lines=share/libc/__fc_string_axiomatic.h:43-57,string.h:78-84,164-170 diff=KSA_LIBC_CORE_01
   WITNESS stem=ksa_libc_core_02_stdio_ftell_ungetc class=bug lines=share/libc/stdio.h:371-377,402-462 diff=KSA_LIBC_CORE_02
   WITNESS stem=ksa_libc_core_03_strnlen_nstring class=bug lines=share/libc/__fc_string_axiomatic.h:70-73,284-305,string.h:446-645 diff=KSA_LIBC_CORE_03
   WITNESS stem=ksa_libc_core_04_strto_errno_endptr class=bug lines=share/libc/stdlib.h:83-422,wchar.h:305-778,inttypes.h:271-520 diff=KSA_LIBC_CORE_04
   WITNESS stem=ksa_libc_core_05_stdlib_string_assigns class=bug lines=share/libc/stdlib.h:487-1083,string.h:405-666,stdio.h:697-712 diff=KSA_LIBC_CORE_05
   WITNESS stem=ksa_libc_core_06_wchar_argz_assigns class=bug lines=share/libc/wchar.h:602-796,argz.h:26-109 diff=KSA_LIBC_CORE_06
   WITNESS stem=ksa_libc_core_07_libc_c_stubs class=bug lines=share/libc/string.c:164-170,ctype.c:62-64,stdio.c:238-462,wchar.c:108-332 diff=KSA_LIBC_CORE_07
   WITNESS stem=ksa_libc_core_08_imaxdiv_renameat_perror class=bug lines=share/libc/inttypes.h:250-257,stdio.h:87-118,512-516 diff=KSA_LIBC_CORE_08
   WITNESS stem=ksa_math_01_frexp_abs class=bug lines=share/libc/math.h:895,922,949 diff=KSA_MATH_01
   WITNESS stem=ksa_math_02_fmod_behaviors class=bug lines=share/libc/math.h:1950-1981 diff=KSA_MATH_02
   WITNESS stem=ksa_math_03_sqrt_exact_eq class=bug lines=share/libc/math.h:1510,1539 diff=KSA_MATH_03
   WITNESS stem=ksa_math_04_atan2_expf_powf class=bug lines=share/libc/math.h:392-418,820-824,1485-1489 diff=KSA_MATH_04
   WITNESS stem=ksa_math_05_finite_double_float_h class=bug lines=share/libc/math.c:44-55,float.h:26,58-85 diff=KSA_MATH_05
   WITNESS stem=ksa_fenv_01_fenv_dfl_except class=bug lines=share/libc/fenv.h:78-145,fenv.c:20-56 diff=KSA_FENV_01
   WITNESS stem=ksa_atomic_01_stdatomic_builtins class=bug lines=share/libc/stdatomic.h:111-359,stdatomic.c:32-108,__fc_gcc_builtins.h:718 diff=KSA_ATOMIC_01
   WITNESS stem=ksa_posix_01_time_itimer class=bug lines=share/libc/time.h:168-360,sys/time.h:60-120 diff=KSA_POSIX_01
   WITNESS stem=ksa_posix_02_socket_netdb class=bug lines=share/libc/sys/socket.h:210-320,netdb.h:130-190,netdb.c:20-90 diff=KSA_POSIX_02
   WITNESS stem=ksa_posix_03_unistd_getopt class=bug lines=share/libc/unistd.h:140-410,unistd.c:40-120,getopt.h:50-140 diff=KSA_POSIX_03
   WITNESS stem=ksa_posix_04_pthread_signal class=bug lines=share/libc/pthread.h:220-390,signal.h:284 diff=KSA_POSIX_04
   WITNESS stem=ksa_posix_05_msg_stat_wait_select class=bug lines=share/libc/sys/msg.h:40-90,sys/stat.h:120-190,sys/wait.h:50-100,sys/sendfile.h:25-60,sys/resource.h:60-110,__fc_select.h:40-100 diff=KSA_POSIX_05

   Zero custom axioms, zero admitted proofs. Every Theorem is strictly
   Closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Integers.
From KernelStdlibAuxVerified Require Import KsaBase.
From KernelStdlibAuxVerified Require
  KsaVariadic KsaAnalysisCore KsaAnalysis KsaPrintingCore KsaPrinting
  KsaLibcCore KsaLibcMath KsaLibcPosix.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Pillar 1: Variadic AST Translator (KSA-VAR-01..06, #410-#415)             *)
(* ========================================================================= *)

(* KSA-VAR-01 (#410) *)

Definition var_01_scanf_spec
  (dir_fn : KsaVariadic.scanf_spec -> KsaVariadic.arg_dir)
  (inf_fn : KsaVariadic.var_ctype -> ksa_res (KsaVariadic.var_ctype * KsaVariadic.arg_dir))
  : Prop :=
  (forall s base buf_len elem_sz,
     1 <= buf_len -> 1 <= elem_sz ->
     zone_sub (KsaVariadic.scanf_actual_write_zone base buf_len elem_sz s)
              (KsaVariadic.scanf_param_assigns base buf_len elem_sz (dir_fn s))) /\
  (forall pointed param_ty dir,
     inf_fn (KsaVariadic.VTPtr pointed) = KOk (param_ty, dir) ->
     param_ty = KsaVariadic.VTPtr pointed) /\
  (forall k,
     (k = CIKChar \/ k = CIKSChar \/ k = CIKUChar) ->
     inf_fn (KsaVariadic.VTPtr (KsaVariadic.VTInt k)) =
       KOk (KsaVariadic.VTPtr (KsaVariadic.VTInt k), KsaVariadic.ArgOutArray)).

Theorem refute_buggy_ksa_var_01_scanf_assigns :
  ~ var_01_scanf_spec
      KsaVariadic.scanf_arg_dir_upstream
      KsaVariadic.infer_scanf_spec_from_arg_upstream.
Proof.
  intros [Hdir _].
  pose proof (KsaVariadic.scanf_arg_dir_upstream_unsound_brackets 1) as [Hmem Hnot].
  specialize (Hdir (KsaVariadic.mk_scanf_spec false None KsaVariadic.LMNone
                      (KsaVariadic.SC_brackets [97; 45; 122]))
                   1 8 1 ltac:(lia) ltac:(lia) 1 1 Hmem).
  congruence.
Qed.

Theorem fixed_ksa_var_01_scanf_assigns_satisfies_spec :
  var_01_scanf_spec
    KsaVariadic.scanf_arg_dir
    KsaVariadic.infer_scanf_spec_from_arg.
Proof.
  repeat split.
  - exact KsaVariadic.scanf_arg_dir_covers_c99_writes.
  - exact KsaVariadic.infer_scanf_spec_preserves_pointee_type.
  - exact KsaVariadic.infer_scanf_spec_char_ptr_array.
Qed.

(* KSA-VAR-02 (#411) *)

Theorem refute_buggy_ksa_var_02_static_string :
  ~ KsaVariadic.static_string_sound KsaVariadic.static_string_upstream.
Proof.
  exact KsaVariadic.static_string_upstream_unsound_mutable.
Qed.

Theorem fixed_ksa_var_02_static_string_satisfies_spec :
  KsaVariadic.static_string_sound KsaVariadic.static_string.
Proof.
  exact KsaVariadic.static_string_sound_theorem.
Qed.

(* KSA-VAR-03 (#412) *)

Definition var_03_prec_init_spec
  (pre_fn : KsaVariadic.c_str_buf -> option Z -> bool)
  (pl_fn : Z -> ksa_res KsaVariadic.precision_spec)
  (init_fn : Z -> KsaVariadic.scanf_post_state -> Prop) : Prop :=
  (forall b prec, pre_fn b prec = KsaVariadic.c99_printf_s_safe b prec) /\
  (forall n p, pl_fn n = KOk p -> 0 <= n) /\
  (forall n_assigns idx st,
     0 <= idx -> KsaVariadic.scanf_c99_post n_assigns st -> init_fn idx st).

Theorem refute_buggy_ksa_var_03_neg_prec_scanf_init :
  ~ var_03_prec_init_spec
      KsaVariadic.printf_s_precond_upstream
      KsaVariadic.parse_precision_literal_upstream
      KsaVariadic.scanf_ensures_init_upstream.
Proof.
  intros [Hpre _].
  pose proof KsaVariadic.printf_s_precond_upstream_unsound_null as [Hup Hc99].
  specialize (Hpre (KsaVariadic.mk_c_str_buf false 0 None) (Some (-1))).
  congruence.
Qed.

Theorem fixed_ksa_var_03_neg_prec_scanf_init_satisfies_spec :
  var_03_prec_init_spec
    KsaVariadic.printf_s_precond
    KsaVariadic.parse_precision_literal
    KsaVariadic.scanf_ensures_init.
Proof.
  repeat split.
  - exact KsaVariadic.printf_s_precond_sound.
  - exact KsaVariadic.parse_precision_literal_nonneg.
  - exact KsaVariadic.scanf_ensures_init_sound.
Qed.

(* KSA-VAR-04 (#413) *)

Definition var_04_parser_totality_spec
  (bget : bstring -> nat -> Z * nat)
  (pscan : bstring -> nat -> ksa_res (bstring * nat))
  (fmt_ik : c_int_kind -> ksa_res (KsaVariadic.length_modifier * KsaVariadic.printf_conv))
  : Prop :=
  (forall ws i c i', (i < length ws)%nat -> bget ws i = (c, i') -> i' = S i) /\
  (forall ws i, ~ In KsaVariadic.CHAR_RBRACKET (skipn i ws) ->
                pscan ws i = KErr KErrInvalidFormat) /\
  (forall k, fmt_ik k <> KErr KErrCrash).

Theorem refute_buggy_ksa_var_04_buffer_scanset_int128 :
  ~ var_04_parser_totality_spec
      KsaVariadic.buffer_get_upstream
      KsaVariadic.parse_scanset_upstream
      KsaVariadic.format_of_ikind_upstream.
Proof.
  intros [Hget _].
  pose proof KsaVariadic.buffer_get_upstream_stalls_non_ascii as [Hstall _].
  specialize (Hget [256] 0%nat KsaVariadic.CHAR_SUB 0%nat ltac:(simpl; lia) Hstall).
  discriminate.
Qed.

Theorem fixed_ksa_var_04_buffer_scanset_int128_satisfies_spec :
  var_04_parser_totality_spec
    KsaVariadic.buffer_get
    KsaVariadic.parse_scanset
    KsaVariadic.format_of_ikind.
Proof.
  repeat split.
  - exact KsaVariadic.buffer_get_strict_progress.
  - exact KsaVariadic.parse_scanset_unterminated_errors.
  - exact KsaVariadic.format_of_ikind_never_crashes.
Qed.

(* KSA-VAR-05 (#414) *)

Definition var_05_va_start_spec
  (find_fn : list KsaVariadic.va_formal -> ksa_res KsaVariadic.va_formal) : Prop :=
  (forall fs, KsaVariadic.has_vpar fs = false ->
              find_fn (KsaVariadic.add_vpar fs) = KOk KsaVariadic.make_vpar) /\
  (forall fs, KsaVariadic.has_vpar fs = false ->
              find_fn fs = KErr KErrMissingVar).

Theorem refute_buggy_ksa_var_05_va_start_ghost :
  ~ var_05_va_start_spec KsaVariadic.va_start_find_vpar_upstream.
Proof.
  intros [Hfind _].
  pose proof KsaVariadic.va_start_find_vpar_upstream_unsound_ghost as [Hup _].
  specialize (Hfind [KsaVariadic.mk_va_formal 1 false (KsaVariadic.VTInt CIKInt);
                     KsaVariadic.mk_va_formal 2 true KsaVariadic.VPAR_TYPE] eq_refl).
  rewrite Hup in Hfind. discriminate.
Qed.

Theorem fixed_ksa_var_05_va_start_ghost_satisfies_spec :
  var_05_va_start_spec KsaVariadic.va_start_find_vpar.
Proof.
  split.
  - exact KsaVariadic.va_start_find_vpar_after_add_vpar.
  - exact KsaVariadic.va_start_find_vpar_rejects_non_variadic.
Qed.

(* KSA-VAR-06 (#415) *)

Definition var_06_lm_funptr_spec
  (lm_fn : KsaVariadic.length_modifier -> KsaVariadic.scanf_conv -> option c_int_kind)
  (fp_fn : KsaVariadic.vf_class -> list KsaVariadic.var_ctype -> KsaVariadic.var_ctype ->
           ksa_res (KsaVariadic.var_fun_sig * KsaVariadic.var_fun_sig)) : Prop :=
  (forall lm c k sgn,
     KsaVariadic.int_conv_signedness c = Some sgn ->
     lm_fn lm c = Some k ->
     c_int_signed k = match sgn with
                      | KsaVariadic.CSigned => true
                      | KsaVariadic.CUnsigned => false
                      end) /\
  (forall cls fixed ret fp_sig decl_sig,
     fp_fn cls fixed ret = KOk (fp_sig, decl_sig) -> fp_sig = decl_sig).

Theorem refute_buggy_ksa_var_06_lm_sign_funptr :
  ~ var_06_lm_funptr_spec
      KsaVariadic.type_int_lm_upstream
      KsaVariadic.funptr_compat_upstream.
Proof.
  intros [Hlm _].
  pose proof KsaVariadic.type_int_lm_upstream_unsound_zd as [Hzd _].
  specialize (Hlm KsaVariadic.LMz KsaVariadic.SC_d CIKULong KsaVariadic.CSigned eq_refl Hzd).
  discriminate.
Qed.

Theorem fixed_ksa_var_06_lm_sign_funptr_satisfies_spec :
  var_06_lm_funptr_spec
    KsaVariadic.type_int_lm
    KsaVariadic.funptr_compat.
Proof.
  split.
  - exact KsaVariadic.type_int_lm_preserves_signedness.
  - exact KsaVariadic.funptr_compat_type_equal.
Qed.

(* ========================================================================= *)
(* Pillar 2: Shared Kernel Analyses (KSA-ANA-01..06, #390-#395)              *)
(* ========================================================================= *)

(* KSA-ANA-01 (#390) *)

Definition ana_01_destructor_switch_spec
  (exp_fn : KsaAnalysisCore.prog_stmts -> list KsaAnalysisCore.stmt_id ->
            KsaAnalysisCore.stmt_id -> KsaAnalysisCore.stmt_id -> KsaAnalysisCore.stmt_id ->
            KsaAnalysisCore.prog_stmts * list KsaAnalysisCore.stmt_id) : Prop :=
  forall p cases target_sid destr_sid vla_id fallthrough,
    ~ In destr_sid (map KsaAnalysisCore.st_id p) ->
    fallthrough <> target_sid ->
    KsaAnalysisCore.switch_well_formed p cases ->
    let '(p', cases') := exp_fn p cases target_sid destr_sid vla_id in
    KsaAnalysisCore.switch_well_formed p' cases' /\
    (forall scrutinee,
       KsaAnalysisCore.switch_dispatch p' cases' fallthrough scrutinee =
       KsaAnalysisCore.remap_sid target_sid destr_sid
         (KsaAnalysisCore.switch_dispatch p cases fallthrough scrutinee)).

Theorem refute_buggy_ksa_ana_01_destructor_switch :
  ~ ana_01_destructor_switch_spec KsaAnalysisCore.expand_destructors_upstream.
Proof.
  intro H.
  pose proof KsaAnalysisCore.refute_buggy_destructor_switch_label_move as Href.
  destruct (KsaAnalysisCore.expand_destructors_upstream
              KsaAnalysisCore.destr_witness_prog
              KsaAnalysisCore.destr_witness_cases 2 10 100) as [p' cases'] eqn:Heq.
  destruct Href as [Hwf [_ [Hnotwf _]]].
  specialize (H KsaAnalysisCore.destr_witness_prog
                KsaAnalysisCore.destr_witness_cases 2 10 100 3).
  rewrite Heq in H.
  destruct H as [Hwf' _].
  - simpl. intros [H1 | [H2 | [H3 | []]]]; lia.
  - lia.
  - exact Hwf.
  - exact (Hnotwf Hwf').
Qed.

Theorem fixed_ksa_ana_01_destructor_switch_satisfies_spec :
  ana_01_destructor_switch_spec KsaAnalysisCore.expand_destructors_verified.
Proof.
  exact KsaAnalysisCore.fixed_destructor_switch_label_move_satisfies_spec.
Qed.

(* KSA-ANA-02 (#391) *)

Definition ana_02_undef_seq_spec
  (ov_fn : KsaAnalysisCore.lval -> KsaAnalysisCore.lval -> bool) : Prop :=
  (forall v va o p po,
     (va = true \/ KsaAnalysisCore.offset_addr_taken o = true) ->
     ov_fn (KsaAnalysisCore.LVar v va o) (KsaAnalysisCore.LMem p po) = true /\
     ov_fn (KsaAnalysisCore.LMem p po) (KsaAnalysisCore.LVar v va o) = true) /\
  (forall addr lv1 lv2,
     KsaAnalysisCore.valid_addr_env addr ->
     addr lv1 = addr lv2 ->
     ov_fn lv1 lv2 = true).

Theorem refute_buggy_ksa_ana_02_undef_seq_faddrof :
  ~ ana_02_undef_seq_spec KsaAnalysisCore.may_overlap_lval_upstream.
Proof.
  intros [Hmem _].
  specialize (Hmem 1 false
                (KsaAnalysisCore.OField 1 true true false KsaAnalysisCore.ONoOffset)
                10 KsaAnalysisCore.ONoOffset (or_intror eq_refl)).
  destruct Hmem as [H1 _]. vm_compute in H1. discriminate.
Qed.

Theorem fixed_ksa_ana_02_undef_seq_faddrof_satisfies_spec :
  ana_02_undef_seq_spec KsaAnalysisCore.may_overlap_lval_verified.
Proof.
  split.
  - intros v va o p po [Hva | Ho];
      unfold KsaAnalysisCore.may_overlap_lval_verified;
      rewrite ?Hva, ?Ho, ?orb_true_r; split; reflexivity.
  - exact KsaAnalysisCore.fixed_undef_seq_field_addrof_satisfies_spec.
Qed.

(* KSA-ANA-03 (#392) *)

Definition ana_03_bit_utils_spec
  (find_fn : list KsaAnalysisCore.bit_field_desc -> Z -> Z ->
             option KsaAnalysisCore.matched_offset) : Prop :=
  (forall fields offset req_size res,
     KsaAnalysisCore.fields_disjoint fields ->
     0 < req_size ->
     find_fn fields offset req_size = Some res ->
     KsaAnalysisCore.matched_volatile res = false ->
     ~ KsaAnalysisCore.range_overlaps_volatile fields offset req_size) /\
  (forall fields offset req_size fid idx vol,
     find_fn fields offset req_size = Some (KsaAnalysisCore.MFieldIndex fid idx vol) ->
     0 <= idx /\
     exists f,
       In f fields /\
       KsaAnalysisCore.bf_id f = fid /\
       KsaAnalysisCore.bf_off f <= offset /\
       offset + req_size <= KsaAnalysisCore.bf_off f + KsaAnalysisCore.bf_width f /\
       idx < KsaAnalysisCore.bf_array_len f).

Theorem refute_buggy_ksa_ana_03_bit_utils_offset :
  ~ ana_03_bit_utils_spec KsaAnalysisCore.find_offset_upstream.
Proof.
  intros [_ Hpad].
  pose proof KsaAnalysisCore.refute_buggy_find_offset_struct_padding as [Hup _].
  specialize (Hpad KsaAnalysisCore.bitutils_pad_fields 8 8 2 (-3) false Hup).
  destruct Hpad as [Hge _]. lia.
Qed.

Theorem fixed_ksa_ana_03_bit_utils_offset_satisfies_spec :
  ana_03_bit_utils_spec KsaAnalysisCore.find_offset_verified.
Proof.
  split.
  - exact KsaAnalysisCore.fixed_find_offset_bitfield_width_satisfies_spec.
  - exact KsaAnalysisCore.fixed_find_offset_struct_padding_satisfies_spec.
Qed.

(* KSA-ANA-04 (#393) *)

Definition ana_04_service_graph_spec
  (sg_fn : list cfg_edge -> list node_id -> KsaAnalysis.sg_state -> KsaAnalysis.sg_state)
  : Prop :=
  forall edges order init,
    (forall u v, In (u, v) edges -> In v order) ->
    KsaAnalysis.sg_edge_invariant edges (sg_fn edges order init).

Theorem refute_buggy_ksa_ana_04_service_graph_fixpoint :
  ~ ana_04_service_graph_spec KsaAnalysis.service_graph_compute_upstream.
Proof.
  intro H.
  pose proof KsaAnalysis.refute_buggy_service_graph_single_pass as [Hnot _].
  apply Hnot.
  apply H.
  intros u v Hin.
  simpl in Hin.
  repeat (destruct Hin as [Heq | Hin]; [inversion Heq; subst; simpl; tauto |]).
  contradiction.
Qed.

Theorem fixed_ksa_ana_04_service_graph_fixpoint_satisfies_spec :
  ana_04_service_graph_spec KsaAnalysis.service_graph_compute_verified.
Proof.
  exact KsaAnalysis.fixed_service_graph_fixpoint_satisfies_spec.
Qed.

(* KSA-ANA-05 (#394) *)

Definition ana_05_exn_flow_spec
  (disp_fn : KsaAnalysis.handler_stack -> KsaAnalysis.exn_ty -> KsaAnalysis.throw_stmt ->
             KsaAnalysis.handler_lbl) : Prop :=
  forall stack active_ty th,
    KsaAnalysis.cpp_exn_spec stack (KsaAnalysis.effective_exn_ty active_ty th)
      (disp_fn stack active_ty th) /\
    (forall lbl,
       KsaAnalysis.cpp_exn_spec stack (KsaAnalysis.effective_exn_ty active_ty th) lbl ->
       lbl = disp_fn stack active_ty th).

Theorem refute_buggy_ksa_ana_05_exn_flow_dispatch :
  ~ ana_05_exn_flow_spec KsaAnalysis.exn_dispatch_upstream.
Proof.
  intro H.
  pose proof KsaAnalysis.refute_buggy_exn_flow_rethrow_and_catch_all as [_ [_ [Hnot _]]].
  specialize (H [KsaAnalysis.exn_inner_frame; KsaAnalysis.exn_outer_frame]
                KsaAnalysis.TY_INT (KsaAnalysis.ThrowVal KsaAnalysis.TY_INT)).
  destruct H as [Hspec _]. exact (Hnot Hspec).
Qed.

Theorem fixed_ksa_ana_05_exn_flow_dispatch_satisfies_spec :
  ana_05_exn_flow_spec KsaAnalysis.exn_dispatch_verified.
Proof.
  exact KsaAnalysis.fixed_exn_flow_dispatch_satisfies_spec.
Qed.

(* KSA-ANA-06 (#395) *)

Definition ana_06_logic_deps_spec
  (pred_fn : KsaAnalysis.acsl_pred -> KsaAnalysis.dep_summary)
  (loop_fn : Z -> list Z -> ksa_res Z)
  (lbl_fn : bool -> KsaAnalysis.logic_label -> ksa_res KsaAnalysis.logic_label) : Prop :=
  (forall pure_fn mem_fn
     (Hext : forall s1 s2 vs,
        (forall b off, KsaAnalysis.ls_mem s1 b off = KsaAnalysis.ls_mem s2 b off) ->
        (forall b, KsaAnalysis.ls_alloc s1 b = KsaAnalysis.ls_alloc s2 b) ->
        mem_fn s1 vs = mem_fn s2 vs)
     p s1 s2,
     KsaAnalysis.states_agree_on (pred_fn p) s1 s2 ->
     KsaAnalysis.eval_acsl_pred pure_fn mem_fn s1 p =
     KsaAnalysis.eval_acsl_pred pure_fn mem_fn s2 p) /\
  (forall loop_sid body, ksa_is_ok (loop_fn loop_sid body) = true) /\
  (forall in_ensures lbl, ksa_is_ok (lbl_fn in_ensures lbl) = true).

Theorem refute_buggy_ksa_ana_06_logic_deps_tapp_valid :
  ~ ana_06_logic_deps_spec
      KsaAnalysis.logic_deps_pred_upstream
      KsaAnalysis.loop_annot_target_upstream
      KsaAnalysis.resolve_contract_label_upstream.
Proof.
  intros [_ [Hloop _]].
  pose proof KsaAnalysis.refute_buggy_logic_deps_empty_loop_and_labels as [Hcrash _].
  specialize (Hloop 5 []). rewrite Hcrash in Hloop. discriminate.
Qed.

Theorem fixed_ksa_ana_06_logic_deps_tapp_valid_satisfies_spec :
  ana_06_logic_deps_spec
    KsaAnalysis.logic_deps_pred_verified
    KsaAnalysis.loop_annot_target_verified
    KsaAnalysis.resolve_contract_label_verified.
Proof.
  pose proof KsaAnalysis.fixed_logic_deps_empty_loop_and_labels_satisfies_spec as [Hl Hlbl].
  repeat split.
  - exact KsaAnalysis.fixed_logic_deps_tapp_and_valid_satisfies_spec.
  - exact Hl.
  - exact Hlbl.
Qed.

(* ========================================================================= *)
(* Pillar 3: C & ACSL AST Printers (KSA-PRINT-01..06, #400..#409)            *)
(* ========================================================================= *)

(* KSA-PRINT-01 (#400) *)

Definition print_01_dangling_else_spec
  (pr_fn : KsaPrintingCore.c_stmt -> list KsaPrintingCore.c_tok) : Prop :=
  forall s,
    KsaPrintingCore.wf_c_stmt s ->
    KsaPrintingCore.parse_c_stmt (pr_fn s) = KOk s.

Theorem refute_buggy_ksa_print_01_dangling_else_loop :
  ~ print_01_dangling_else_spec KsaPrintingCore.print_c_stmt_upstream.
Proof.
  intro H.
  pose proof KsaPrintingCore.ksa_print_01_upstream_misbinds_else_in_while as [_ Hneq].
  apply Hneq. apply H. simpl. repeat split; discriminate.
Qed.

Theorem fixed_ksa_print_01_dangling_else_loop_satisfies_spec :
  print_01_dangling_else_spec KsaPrintingCore.print_c_stmt.
Proof.
  exact KsaPrintingCore.c_stmt_dangling_else_roundtrip.
Qed.

(* KSA-PRINT-02 (#402) *)

Definition print_02_tcast_spec
  (pr_fn : bool -> KsaPrintingCore.lterm -> list KsaPrintingCore.lt_tok) : Prop :=
  forall ty_env env dbg t,
    KsaPrintingCore.lterm_well_typed t = true ->
    KsaPrintingCore.lterm_vars_match ty_env t ->
    exists t',
      KsaPrintingCore.parse_lterm ty_env (pr_fn dbg t) = KOk t' /\
      KsaPrintingCore.lterm_type t' = KsaPrintingCore.lterm_type t /\
      KsaPrintingCore.eval_lterm env t' = KsaPrintingCore.eval_lterm env t.

Theorem refute_buggy_ksa_print_02_tcast_coercion_prec :
  ~ print_02_tcast_spec KsaPrintingCore.print_lterm_upstream_raw.
Proof.
  intro H.
  pose proof KsaPrintingCore.ksa_print_02_upstream_flips_div_semantics as [Hev Hparse].
  specialize (H KsaPrintingCore.tcast_ty_env KsaPrintingCore.tcast_val_env
                false KsaPrintingCore.witness_tcast_div eq_refl).
  destruct H as [t' [Hok [_ Heq]]].
  - simpl. auto.
  - rewrite Hok in Hparse. rewrite Heq, Hev in Hparse. discriminate.
Qed.

Theorem fixed_ksa_print_02_tcast_coercion_prec_satisfies_spec :
  print_02_tcast_spec KsaPrintingCore.print_lterm_raw.
Proof.
  exact KsaPrintingCore.lterm_print_parse_preserves_type_and_eval.
Qed.

(* KSA-PRINT-03 (#404) *)

Definition print_03_if_goto_spec
  (el_fn : Z -> bool -> KsaPrintingCore.annot_stmt -> KsaPrintingCore.annot_stmt) : Prop :=
  forall next_id print_as_is s,
    KsaPrintingCore.count_spec_stmts (el_fn next_id print_as_is s) =
    KsaPrintingCore.count_spec_stmts s.

Theorem refute_buggy_ksa_print_03_if_goto_contract :
  ~ print_03_if_goto_spec KsaPrintingCore.elide_if_goto_upstream.
Proof.
  intro H.
  pose proof KsaPrintingCore.ksa_print_03_upstream_drops_else_and_then_contracts as [H1 [H2 _]].
  specialize (H 99 false KsaPrintingCore.witness_if_goto_else_contract).
  lia.
Qed.

Theorem fixed_ksa_print_03_if_goto_contract_satisfies_spec :
  print_03_if_goto_spec KsaPrintingCore.elide_if_goto.
Proof.
  exact KsaPrintingCore.if_goto_elide_preserves_contracts.
Qed.

(* KSA-PRINT-04 (#406) *)

Definition print_04_asm_escape_spec (enc_fn : bstring -> bstring) : Prop :=
  forall bs,
    Forall (fun b => 0 <= b < 256) bs ->
    KsaPrinting.decode_c_string (enc_fn bs) = KOk bs.

Theorem refute_buggy_ksa_print_04_asm_c_escape :
  ~ print_04_asm_escape_spec KsaPrinting.encode_asm_string_upstream.
Proof.
  intro H.
  pose proof KsaPrinting.ksa_print_04_upstream_corrupts_asm_bytes as [Hbad _].
  specialize (H [11; 27]).
  assert (Hok : KsaPrinting.decode_c_string (KsaPrinting.encode_asm_string_upstream [11; 27]) = KOk [11; 27]).
  { apply H. repeat constructor; lia. }
  rewrite Hbad in Hok. discriminate.
Qed.

Theorem fixed_ksa_print_04_asm_c_escape_satisfies_spec :
  print_04_asm_escape_spec KsaPrinting.encode_c_string.
Proof.
  exact KsaPrinting.encode_c_string_roundtrip.
Qed.

(* KSA-PRINT-05 (#408) *)

Definition print_05_ghost_unspec_spec (op_fn : bool -> bool -> bool -> bstring) : Prop :=
  forall req kc,
    KsaPrinting.contains_comment_close (op_fn req true kc) = false /\
    KsaPrinting.contains_comment_open (op_fn req true kc) = false.

Theorem refute_buggy_ksa_print_05_ghost_unspec_comment :
  ~ print_05_ghost_unspec_spec KsaPrinting.unspec_seq_open_upstream.
Proof.
  intro H.
  pose proof (KsaPrinting.ksa_print_05_upstream_closes_ghost_comment false []) as [Hclose _].
  specialize (H true false). destruct H as [Hno _]. congruence.
Qed.

Theorem fixed_ksa_print_05_ghost_unspec_comment_satisfies_spec :
  print_05_ghost_unspec_spec KsaPrinting.unspec_seq_open.
Proof.
  exact KsaPrinting.ghost_unspec_seq_no_comment_delims.
Qed.

(* KSA-PRINT-06 (#409) *)

Definition print_06_acsl_syntax_spec
  (paren_fn : KsaPrinting.acsl_compound_kind -> Z -> bool)
  (lbl_fn : bstring -> bstring)
  (list_fn : list KsaPrinting.named_elem -> list KsaPrinting.named_elem)
  (pand_fn : KsaPrinting.named_pred -> KsaPrinting.named_pred)
  (ap_fn : KsaPrinting.attrparam -> list KsaPrinting.ap_tok) : Prop :=
  (forall k p, KsaPrinting.lexpr_inner_parseable (paren_fn k p) p = true) /\
  (forall s, Forall (fun b => 0 <= b < 256) s ->
             KsaPrinting.parse_acsl_label (lbl_fn s) = KOk s) /\
  (forall xs, map KsaPrinting.ne_names (list_fn xs) = map KsaPrinting.ne_names xs) /\
  (forall p, KsaPrinting.collect_pred_names (pand_fn p) = KsaPrinting.collect_pred_names p) /\
  (forall a, KsaPrinting.parse_attrparam (ap_fn a) = KOk a).

Theorem refute_buggy_ksa_print_06_acsl_parens_labels_attrs :
  ~ print_06_acsl_syntax_spec
      KsaPrinting.needs_lexpr_inner_parens_upstream
      KsaPrinting.print_acsl_label_upstream
      KsaPrinting.print_list_literal_upstream
      KsaPrinting.fold_pand_chain_upstream
      KsaPrinting.print_attrparam_upstream.
Proof.
  intros [Hparen _].
  pose proof KsaPrinting.ksa_print_06_upstream_compound_prec_fails as [Hbad _].
  specialize (Hparen KsaPrinting.ACKUnion KsaPrintingCore.LPREC_COMP).
  congruence.
Qed.

Theorem fixed_ksa_print_06_acsl_parens_labels_attrs_satisfies_spec :
  print_06_acsl_syntax_spec
    (fun _ => KsaPrinting.needs_lexpr_inner_parens)
    KsaPrinting.print_acsl_label
    KsaPrinting.print_list_literal
    KsaPrinting.fold_pand_chain
    KsaPrinting.print_attrparam.
Proof.
  pose proof KsaPrinting.acsl_names_preserved as [Hlist Hpand].
  unfold print_06_acsl_syntax_spec.
  split; [| split; [| split; [| split]]].
  - intros _ p. exact (KsaPrinting.acsl_compound_term_always_parseable p).
  - exact KsaPrinting.acsl_label_print_parse_roundtrip.
  - exact Hlist.
  - exact Hpand.
  - exact KsaPrinting.attrparam_print_parse_roundtrip.
Qed.

(* ========================================================================= *)
(* Pillar 4: Libc Core (KSA-LIBC-CORE-01..08, #396..#407)                    *)
(* ========================================================================= *)

(* KSA-LIBC-CORE-01 (#396) *)

Definition libc_core_01_memset_memchr_spec
  (ms_post : list Z -> Z -> bool)
  (mc_fn : list Z -> Z -> option nat) : Prop :=
  (forall n c, ms_post (KsaLibcCore.memset_verified n c) c = true) /\
  (forall n c, (0 < n)%nat -> mc_fn (KsaLibcCore.memset_verified n c) c = Some 0%nat) /\
  (forall buf c i,
     mc_fn buf c = Some i ->
     (i < length buf)%nat /\
     KsaLibcCore.c99_uchar_of_int (nth i buf 0) = KsaLibcCore.c99_uchar_of_int c /\
     (forall j, (j < i)%nat ->
        KsaLibcCore.c99_uchar_of_int (nth j buf 0) <> KsaLibcCore.c99_uchar_of_int c)) /\
  (forall buf c,
     mc_fn buf c = None ->
     forall i, (i < length buf)%nat ->
       KsaLibcCore.c99_uchar_of_int (nth i buf 0) <> KsaLibcCore.c99_uchar_of_int c).

Theorem refute_buggy_ksa_libc_core_01_memset_memchr :
  ~ libc_core_01_memset_memchr_spec
      KsaLibcCore.memset_post_upstream
      KsaLibcCore.memchr_idx_upstream.
Proof.
  intros [Hms _].
  pose proof KsaLibcCore.refute_buggy_memset_memchr_uncast_c as [Hbad _].
  specialize (Hms 1%nat 255).
  specialize (Hbad (KsaLibcCore.memset_verified 1%nat 255) ltac:(discriminate)).
  congruence.
Qed.

Theorem fixed_ksa_libc_core_01_memset_memchr_satisfies_spec :
  libc_core_01_memset_memchr_spec
    KsaLibcCore.memset_post_verified
    KsaLibcCore.memchr_idx_verified.
Proof.
  pose proof KsaLibcCore.fixed_memset_memchr_satisfies_spec as [H1 [H2 [H3 H4]]].
  split; [| split; [| split]].
  - intros n c. exact (proj1 (H1 n c)).
  - exact H2.
  - exact H3.
  - exact H4.
Qed.

(* KSA-LIBC-CORE-02 (#397) *)

Definition libc_core_02_stdio_spec
  (ft_post : Z -> Z -> Z -> bool)
  (fs_post : Z -> Z -> Z -> bool)
  (ug_post : Z -> Z -> bool)
  (fg_post : Z -> bool -> bool) : Prop :=
  (forall errno_pre pos err ok,
     (ok = true -> 0 <= pos) ->
     (ok = false -> In err KsaLibcCore.ftell_errno_set) ->
     let '(res, epost) := KsaLibcCore.ftell_exec_verified errno_pre ok pos err in
     ft_post errno_pre res epost = true) /\
  (forall errno_pre err ok,
     (ok = false -> In err KsaLibcCore.fseek_errno_set) ->
     let '(res, epost) := KsaLibcCore.fseek_exec_verified errno_pre ok err in
     fs_post errno_pre res epost = true) /\
  (forall c ok, ug_post c (KsaLibcCore.ungetc_ret_verified c ok) = true) /\
  (forall ok init_pre,
     let '(res, init_post) := KsaLibcCore.fgetpos_exec_verified ok init_pre in
     fg_post res init_post = true).

Theorem refute_buggy_ksa_libc_core_02_stdio_ftell_ungetc :
  ~ libc_core_02_stdio_spec
      KsaLibcCore.ftell_post_upstream
      KsaLibcCore.fseek_post_upstream
      KsaLibcCore.ungetc_post_upstream
      KsaLibcCore.fgetpos_post_upstream.
Proof.
  intros [Hft _].
  pose proof KsaLibcCore.refute_buggy_stdio_ftell_ungetc_post as [_ [Hbad _]].
  specialize (Hft KsaLibcCore.ERRNO_OK 0 KsaLibcCore.ERRNO_EBADF true
                  ltac:(intros _; lia) ltac:(discriminate)).
  simpl in Hft. congruence.
Qed.

Theorem fixed_ksa_libc_core_02_stdio_ftell_ungetc_satisfies_spec :
  libc_core_02_stdio_spec
    KsaLibcCore.ftell_post_verified
    KsaLibcCore.fseek_post_verified
    KsaLibcCore.ungetc_post_verified
    KsaLibcCore.fgetpos_post_verified.
Proof.
  exact KsaLibcCore.fixed_stdio_ftell_ungetc_satisfies_spec.
Qed.

(* KSA-LIBC-CORE-03 (#398) *)

Definition libc_core_03_strnlen_spec
  (snl_fn : Z -> Z -> Z)
  (stp_c : contract_spec KsaLibcCore.stpncpy_state Z)
  (snc_fn : Z -> Z -> Z -> Z) : Prop :=
  (forall sl n, 0 <= n -> 0 <= snl_fn sl n <= n) /\
  contract_sound_rel KsaLibcCore.stpncpy_step_c99 stp_c /\
  (forall dst_len sl n,
     0 <= dst_len -> 0 <= n ->
     dst_len <= snc_fn dst_len sl n <= dst_len + n).

Theorem refute_buggy_ksa_libc_core_03_strnlen_nstring :
  ~ libc_core_03_strnlen_spec
      KsaLibcCore.strnlen_upstream
      KsaLibcCore.stpncpy_contract_upstream
      KsaLibcCore.strncat_len_upstream.
Proof.
  intros [_ [Hstp _]].
  pose proof KsaLibcCore.refute_buggy_strnlen_neg_nstring as [Huns _].
  exact (Huns Hstp).
Qed.

Theorem fixed_ksa_libc_core_03_strnlen_nstring_satisfies_spec :
  libc_core_03_strnlen_spec
    KsaLibcCore.strnlen_verified
    KsaLibcCore.stpncpy_contract_verified
    KsaLibcCore.strncat_len_verified.
Proof.
  pose proof KsaLibcCore.fixed_strnlen_nstring_satisfies_spec as [H1 [H2 [_ H4]]].
  split; [exact H1 | split; [exact H2 | exact H4]].
Qed.

(* KSA-LIBC-CORE-04 (#399) *)

Definition libc_core_04_strto_spec
  (sd_asg : bool -> zone)
  (sl_asg : bool -> zone)
  (sl_post : Z -> Z -> Z -> bool -> Z -> Z -> bool) : Prop :=
  (forall s has_endptr out end_val,
     frame_sound (sd_asg has_endptr) s
                 (KsaLibcCore.strtod_step_c99 s has_endptr out end_val)) /\
  (forall s has_endptr nptr errno_pre set_einval,
     let '(s', res, epost) :=
       KsaLibcCore.strtol_cannot_convert_step_c99 s has_endptr nptr errno_pre set_einval in
     frame_sound (sl_asg has_endptr) s s' /\
     sl_post errno_pre res epost has_endptr nptr nptr = true).

Theorem refute_buggy_ksa_libc_core_04_strto_errno_endptr :
  ~ libc_core_04_strto_spec
      KsaLibcCore.strtod_assigns_upstream
      (fun _ => KsaLibcCore.strtol_cannot_convert_assigns_upstream)
      (fun ep r epo _ _ _ => KsaLibcCore.strtol_cannot_convert_post_upstream ep r epo).
Proof.
  intros [Hsd _].
  pose proof KsaLibcCore.refute_buggy_strto_errno_endptr as [Huns _].
  exact (Huns (Hsd KsaLibcCore.mem_empty true KsaLibcCore.ConvOutOfRange 4096)).
Qed.

Theorem fixed_ksa_libc_core_04_strto_errno_endptr_satisfies_spec :
  libc_core_04_strto_spec
    KsaLibcCore.strtod_assigns_verified
    KsaLibcCore.strtol_cannot_convert_assigns_verified
    KsaLibcCore.strtol_cannot_convert_post_verified.
Proof.
  exact KsaLibcCore.fixed_strto_errno_endptr_satisfies_spec.
Qed.

(* KSA-LIBC-CORE-05 (#401) *)

Definition libc_core_05_assigns_spec
  (asg_fn : KsaLibcCore.libc5_fn -> Z -> zone) : Prop :=
  (forall f n,
     0 < n ->
     zone_sub (KsaLibcCore.libc5_written_c99 f n) (asg_fn f n)) /\
  (forall f n s1 s2,
     0 < n ->
     frame_sound (KsaLibcCore.libc5_written_c99 f n) s1 s2 ->
     frame_sound (asg_fn f n) s1 s2).

Theorem refute_buggy_ksa_libc_core_05_stdlib_string_assigns :
  ~ libc_core_05_assigns_spec KsaLibcCore.libc5_assigns_upstream.
Proof.
  intros [_ Hfr].
  pose proof KsaLibcCore.refute_buggy_stdlib_string_stdio_missing_assigns as [Huns _].
  specialize (Huns KsaLibcCore.FnRand48 4 ltac:(lia)).
  apply Huns.
  apply Hfr; [lia |].
  intros b off Hout.
  unfold KsaLibcCore.mem_write.
  destruct (Z.eqb b (KsaLibcCore.libc5_witness_loc KsaLibcCore.FnRand48) && Z.eqb off 0) eqn:Heq;
    [| reflexivity].
  rewrite andb_true_iff, !Z.eqb_eq in Heq. destruct Heq as [-> ->].
  vm_compute in Hout. discriminate.
Qed.

Theorem fixed_ksa_libc_core_05_stdlib_string_assigns_satisfies_spec :
  libc_core_05_assigns_spec KsaLibcCore.libc5_assigns_verified.
Proof.
  pose proof KsaLibcCore.fixed_stdlib_string_stdio_assigns_satisfies_spec as [H1 [H2 _]].
  split; assumption.
Qed.

(* KSA-LIBC-CORE-06 (#403) *)

Definition libc_core_06_wchar_argz_spec
  (asg_fn : KsaLibcCore.libc6_fn -> Z -> zone) : Prop :=
  (forall f n,
     1 <= n ->
     zone_sub (KsaLibcCore.libc6_written_c99 f n) (asg_fn f n)) /\
  (forall f n s1 s2,
     1 <= n ->
     frame_sound (KsaLibcCore.libc6_written_c99 f n) s1 s2 ->
     frame_sound (asg_fn f n) s1 s2).

Theorem refute_buggy_ksa_libc_core_06_wchar_argz_assigns :
  ~ libc_core_06_wchar_argz_spec KsaLibcCore.libc6_assigns_upstream.
Proof.
  intros [Hsub _].
  specialize (Hsub KsaLibcCore.FnMbsrtowcs 2 ltac:(lia)
                KsaLibcCore.LOC_MBS_SRC_PTR 0 ltac:(vm_compute; reflexivity)).
  vm_compute in Hsub. discriminate.
Qed.

Theorem fixed_ksa_libc_core_06_wchar_argz_assigns_satisfies_spec :
  libc_core_06_wchar_argz_spec KsaLibcCore.libc6_assigns_verified.
Proof.
  exact KsaLibcCore.fixed_wchar_argz_assigns_satisfies_spec.
Qed.

(* KSA-LIBC-CORE-07 (#405) *)

Definition libc_core_07_c_stubs_spec
  (sc_fn : bstring -> bstring -> Z)
  (ib_fn : Z -> Z)
  (sf_fn : list KsaLibcCore.scanf_spec -> list KsaLibcCore.scanf_arg_type -> nat ->
           KsaLibcCore.scanf_outcome) : Prop :=
  (forall s, sc_fn s s = 0) /\
  (forall s1 s2, sc_fn s2 s1 = - sc_fn s1 s2) /\
  (forall c1 c2,
     KsaLibcCore.ascii_tolower c1 < KsaLibcCore.ascii_tolower c2 ->
     sc_fn [c1] [c2] < 0) /\
  (forall c, ib_fn c <> 0 <-> (c = 32 \/ c = 9)) /\
  (forall fmt args max_ok a c w,
     sf_fn fmt args max_ok = KsaLibcCore.ScanfOk a c w ->
     a = Z.of_nat c /\ c = length w /\ a <= Z.of_nat max_ok).

Theorem refute_buggy_ksa_libc_core_07_libc_c_stubs :
  ~ libc_core_07_c_stubs_spec
      KsaLibcCore.strcasecmp_upstream
      KsaLibcCore.isblank_upstream
      KsaLibcCore.scanf_exec_upstream.
Proof.
  intros [_ [_ [Hlt _]]].
  pose proof KsaLibcCore.refute_buggy_libc_c_stubs as [Hgt _].
  specialize (Hlt 97 98 ltac:(vm_compute; reflexivity)).
  lia.
Qed.

Theorem fixed_ksa_libc_core_07_libc_c_stubs_satisfies_spec :
  libc_core_07_c_stubs_spec
    KsaLibcCore.strcasecmp_verified
    KsaLibcCore.isblank_verified
    KsaLibcCore.scanf_exec_verified.
Proof.
  pose proof KsaLibcCore.fixed_libc_c_stubs_satisfies_spec as [H1 [H2 [H3 [H4 [H5 _]]]]].
  split; [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | exact H5]]]].
Qed.

(* KSA-LIBC-CORE-08 (#407) *)

Definition libc_core_08_preconds_spec
  (im_pre : Z -> Z -> bool)
  (rn_pre : Z -> Z -> bool)
  (pe_pre : option bstring -> bool)
  (pe_asg : zone) : Prop :=
  (forall n d,
     Integers.Int64.min_signed <= n <= Integers.Int64.max_signed ->
     Integers.Int64.min_signed <= d <= Integers.Int64.max_signed ->
     (d <> 0 /\ ~ (n = Integers.Int64.min_signed /\ d = -1)) ->
     im_pre n d = true) /\
  (forall oldfd newfd,
     rn_pre oldfd newfd = true <->
     (oldfd = KsaLibcCore.AT_FDCWD \/ 0 <= oldfd < KsaLibcCore.FC_MAX_OPEN_FILES) /\
     (newfd = KsaLibcCore.AT_FDCWD \/ 0 <= newfd < KsaLibcCore.FC_MAX_OPEN_FILES)) /\
  (forall s, pe_pre s = true) /\
  (forall s errnum, frame_sound pe_asg s (KsaLibcCore.perror_step_c99 s errnum)).

Theorem refute_buggy_ksa_libc_core_08_imaxdiv_renameat_perror :
  ~ libc_core_08_preconds_spec
      KsaLibcCore.imaxdiv_pre_upstream
      KsaLibcCore.renameat_pre_upstream
      KsaLibcCore.perror_pre_upstream
      KsaLibcCore.perror_assigns_upstream.
Proof.
  intros [_ [_ [Hpe _]]].
  pose proof KsaLibcCore.refute_buggy_imaxdiv_renameat_perror_pre as [_ [_ [_ [_ [Hbad _]]]]].
  specialize (Hpe None). congruence.
Qed.

Theorem fixed_ksa_libc_core_08_imaxdiv_renameat_perror_satisfies_spec :
  libc_core_08_preconds_spec
    KsaLibcCore.imaxdiv_pre_verified
    KsaLibcCore.renameat_pre_verified
    KsaLibcCore.perror_pre_verified
    KsaLibcCore.perror_assigns_verified.
Proof.
  pose proof KsaLibcCore.fixed_imaxdiv_renameat_perror_satisfies_spec as [_ [Hrn [Hpe Hfr]]].
  split; [| split; [| split]].
  - intros n d _ _ [Hd Hnoov].
    unfold KsaLibcCore.imaxdiv_pre_verified.
    rewrite andb_true_iff, !negb_true_iff, andb_false_iff, !Z.eqb_neq.
    split; [exact Hd |].
    destruct (Z.eq_dec n Integers.Int64.min_signed) as [-> | Hn];
      [right; intro Hd1; apply Hnoov; auto | left; exact Hn].
  - exact Hrn.
  - exact Hpe.
  - exact Hfr.
Qed.

(* ========================================================================= *)
(* Pillar 5: Libc Math / Fenv / Stdatomic (KSA-MATH-01..05, FENV-01, ATOM-01)*)
(* All theorems below use bit-level / rational / zone specs (100% Closed).   *)
(* ========================================================================= *)

(* KSA-MATH-01 (#378): frexp/frexpf/frexpl omit \abs in bounded_result *)

Definition math_01_frexp_bits_spec (chk_fn : Z -> Z -> bool) : Prop :=
  forall x_bits,
    0 <= x_bits < Z.pow 2 64 ->
    KsaLibcMath.f64_classify x_bits = KsaLibcMath.FPNormal ->
    chk_fn x_bits (fst (KsaLibcMath.frexp_b64_normal_bits x_bits)) = true.

Theorem refute_buggy_ksa_math_01_frexp_abs :
  ~ math_01_frexp_bits_spec KsaLibcMath.frexp_check_post_upstream.
Proof.
  intro H.
  specialize (H KsaLibcMath.F64_NEG_TWO
                ltac:(vm_compute; split; [discriminate | reflexivity])
                ltac:(vm_compute; reflexivity)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_ksa_math_01_frexp_abs_satisfies_spec :
  math_01_frexp_bits_spec KsaLibcMath.frexp_check_post_verified.
Proof.
  exact KsaLibcMath.frexp_b64_normal_bits_sound.
Qed.

(* KSA-MATH-02 (#379): fmod/fmodf overlapping domain_error & nan_argument *)

Definition math_02_fmod_behaviors_spec
  (bhv_fn : KsaLibcMath.fp_class -> KsaLibcMath.fp_class -> list KsaLibcMath.fmod_behavior)
  : Prop :=
  forall cx cy, length (bhv_fn cx cy) = 1%nat.

Theorem refute_buggy_ksa_math_02_fmod_behaviors :
  ~ math_02_fmod_behaviors_spec KsaLibcMath.fmod_behaviors_upstream.
Proof.
  intro H.
  pose proof KsaLibcMath.refute_fmod_behaviors_upstream_nan_zero as Hbad.
  specialize (H KsaLibcMath.FPNaN KsaLibcMath.FPZero).
  rewrite Hbad in H. discriminate.
Qed.

Theorem fixed_ksa_math_02_fmod_behaviors_satisfies_spec :
  math_02_fmod_behaviors_spec KsaLibcMath.fmod_behaviors_verified.
Proof.
  exact KsaLibcMath.fmod_behaviors_verified_complete_disjoint.
Qed.

(* KSA-MATH-03 (#380): sqrt/sqrtf exact real equality vs rounded IEEE-754 *)

Definition math_03_sqrt_post_spec (p : Z -> Z -> Z -> Z -> bool) : Prop :=
  (forall x_num x_den r_num r_den,
    0 <= x_num -> 0 < x_den -> 0 < r_num -> 0 < r_den ->
    (2 * r_num - 1) * (2 * r_num - 1) * x_den <= 4 * x_num * r_den * r_den ->
    4 * x_num * r_den * r_den <= (2 * r_num + 1) * (2 * r_num + 1) * x_den ->
    p x_num x_den r_num r_den = true) /\
  (forall x_num x_den r_num r_den,
    p x_num x_den r_num r_den = true ->
    0 <= x_num /\ 0 < x_den /\ 0 <= r_num /\ 0 < r_den /\
    (r_num = 0 -> x_num = 0) /\
    (0 < r_num ->
      (2 * r_num - 1) * (2 * r_num - 1) * x_den <= 4 * x_num * r_den * r_den /\
      4 * x_num * r_den * r_den <= (2 * r_num + 1) * (2 * r_num + 1) * x_den)).

Theorem refute_buggy_ksa_math_03_sqrt_exact_eq :
  ~ math_03_sqrt_post_spec KsaLibcMath.sqrt_exact_eq_upstream.
Proof.
  intros [Hcomp _].
  pose proof KsaLibcMath.refute_sqrtf_two_exact_upstream_rational as [Hbad _].
  specialize (Hcomp 2 1 11863283 8388608 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)).
  congruence.
Qed.

Theorem fixed_ksa_math_03_sqrt_exact_eq_satisfies_spec :
  math_03_sqrt_post_spec KsaLibcMath.sqrt_rounded_post_verified.
Proof.
  split.
  - intros xn xd rn rd Hx Hxd Hrn Hrd Hlo Hhi.
    apply KsaLibcMath.sqrt_rounded_post_verified_iff.
    repeat split; try lia.
  - intros xn xd rn rd H.
    apply KsaLibcMath.sqrt_rounded_post_verified_iff in H. exact H.
Qed.

(* KSA-MATH-04 (#381): atan2 errno, expf ERANGE, powf binary32 overflow *)

Definition math_04_atan2_expf_powf_spec
  (atan2_asg : zone)
  (expf_guard : Z -> bool)
  (powf_guard : Z -> bool) : Prop :=
  (forall s e, frame_sound atan2_asg s (KsaLibcMath.mem_write_errno s e)) /\
  (forall x_bits, expf_guard x_bits = true ->
    KsaLibcMath.fp_is_finite_cls (KsaLibcMath.f32_classify x_bits) = true /\
    KsaLibcMath.f32_ordered_key KsaLibcMath.F32_EXPF_LO_VER <=
      KsaLibcMath.f32_ordered_key x_bits /\
    KsaLibcMath.f32_ordered_key x_bits <=
      KsaLibcMath.f32_ordered_key KsaLibcMath.F32_EXPF_HI) /\
  (expf_guard KsaLibcMath.F32_EXPF_LO_UP = false) /\
  (forall mag_exp, powf_guard mag_exp = true -> mag_exp < 128).

Theorem refute_buggy_ksa_math_04_atan2_expf_powf :
  ~ math_04_atan2_expf_powf_spec
      KsaLibcMath.atan2_assigns_upstream
      KsaLibcMath.expf_no_error_guard_upstream
      KsaLibcMath.powf_finite_guard_upstream.
Proof.
  intros [_ [_ [Hexp _]]].
  pose proof KsaLibcMath.refute_expf_no_error_guard_upstream as [Hup _].
  congruence.
Qed.

Theorem fixed_ksa_math_04_atan2_expf_powf_satisfies_spec :
  math_04_atan2_expf_powf_spec
    KsaLibcMath.atan2_assigns_verified
    KsaLibcMath.expf_no_error_guard_verified
    KsaLibcMath.powf_finite_guard_verified.
Proof.
  split; [| split; [| split]].
  - exact KsaLibcMath.atan2_assigns_verified_sound.
  - intros x_bits H.
    unfold KsaLibcMath.expf_no_error_guard_verified in H.
    rewrite !andb_true_iff, !Z.leb_le in H.
    destruct H as [[Hfin Hlo] Hhi]. repeat split; assumption.
  - exact (proj2 KsaLibcMath.refute_expf_no_error_guard_upstream).
  - intros mag_exp H.
    exact (proj1 (KsaLibcMath.powf_finite_guard_verified_sound mag_exp H)).
Qed.

(* KSA-MATH-05 (#382): __finite(double) mask, FLT64_MANT_DIG, FLT_* macro type *)

Definition math_05_finite_float_h_spec
  (fin_fn : Z -> bool)
  (mant_dig : Z)
  (macro_fn : KsaLibcMath.float_macro_id -> c_float_kind) : Prop :=
  (forall bits, fin_fn bits = KsaLibcMath.fp_is_finite_cls (KsaLibcMath.f64_classify bits)) /\
  mant_dig = 53 /\
  (forall m, m <> KsaLibcMath.FM_DBL_MAX -> c_float_size (macro_fn m) = 4).

Theorem refute_buggy_ksa_math_05_finite_double_float_h :
  ~ math_05_finite_float_h_spec
      KsaLibcMath.finite_double_upstream
      KsaLibcMath.flt64_mant_dig_upstream
      KsaLibcMath.float_macro_kind_upstream.
Proof.
  intros [Hfin _].
  specialize (Hfin KsaLibcMath.F64_DBL_MAX).
  vm_compute in Hfin. discriminate.
Qed.

Theorem fixed_ksa_math_05_finite_double_float_h_satisfies_spec :
  math_05_finite_float_h_spec
    KsaLibcMath.finite_double_verified
    KsaLibcMath.flt64_mant_dig_verified
    KsaLibcMath.float_macro_kind_verified.
Proof.
  split; [| split; [reflexivity |]].
  - intro bits.
    unfold KsaLibcMath.finite_double_verified, KsaLibcMath.f64_classify,
           KsaLibcMath.f64_exp, KsaLibcMath.fp_is_finite_cls.
    destruct (Z.eqb (Z.land (Z.shiftr bits 52) 2047) 2047) eqn:Hinf.
    + destruct (Z.eqb (KsaLibcMath.f64_mant bits) 0); reflexivity.
    + destruct (Z.eqb (Z.land (Z.shiftr bits 52) 2047) 0);
        [destruct (Z.eqb (KsaLibcMath.f64_mant bits) 0) |]; reflexivity.
  - intros m Hne. destruct m; try contradiction; reflexivity.
Qed.

(* KSA-FENV-01 (#383): fesetenv/feupdateenv FE_DFL_ENV, feraiseexcept, fetestexcept *)

Definition fenv_01_spec
  (set_fn : KsaLibcMath.fenv_ptr -> ksa_res Z)
  (upd_fn : Z -> KsaLibcMath.fenv_ptr -> ksa_res Z)
  (raise_asg : zone)
  (test_fn : Z -> Z -> Z) : Prop :=
  (forall p, p <> KsaLibcMath.FenvNullPtr -> ksa_is_ok (set_fn p) = true) /\
  (forall cur p, p <> KsaLibcMath.FenvNullPtr -> ksa_is_ok (upd_fn cur p) = true) /\
  (forall s v, frame_sound raise_asg s (KsaLibcMath.mem_write_fenv s v)) /\
  (forall hw_state, test_fn hw_state 0 = 0) /\
  (forall hw_state excepts, Z.land (test_fn hw_state excepts) excepts = test_fn hw_state excepts).

Theorem refute_buggy_ksa_fenv_01_fenv_dfl_except :
  ~ fenv_01_spec
      KsaLibcMath.fesetenv_upstream
      KsaLibcMath.feupdateenv_upstream
      KsaLibcMath.feraiseexcept_assigns_upstream
      KsaLibcMath.fetestexcept_upstream.
Proof.
  intros [Hset _].
  pose proof KsaLibcMath.refute_fesetenv_upstream_dfl as [Hcrash _].
  specialize (Hset KsaLibcMath.FenvDflSentinel ltac:(discriminate)).
  rewrite Hcrash in Hset. discriminate.
Qed.

Theorem fixed_ksa_fenv_01_fenv_dfl_except_satisfies_spec :
  fenv_01_spec
    KsaLibcMath.fesetenv_verified
    KsaLibcMath.feupdateenv_verified
    KsaLibcMath.feraiseexcept_assigns_verified
    KsaLibcMath.fetestexcept_verified.
Proof.
  split; [| split; [| split; [| split]]].
  - intros [| v |]; [reflexivity | reflexivity | intro H; contradiction].
  - intros cur [| v |]; [reflexivity | reflexivity | intro H; contradiction].
  - exact KsaLibcMath.feraiseexcept_assigns_verified_sound.
  - exact KsaLibcMath.fetestexcept_verified_zero.
  - exact KsaLibcMath.fetestexcept_verified_masked.
Qed.

(* KSA-ATOMIC-01 (#384): stdatomic signed load, store size, postinc, flag, BE CAS, typo *)

Definition atomic_01_spec
  (ld_fn : c_int_kind -> Z -> Z)
  (st_sz : Z -> Z -> Z)
  (postinc_fn : Z -> Z * Z)
  (flag_deps : list KsaLibcMath.flag_dep)
  (be_cas_fn : Z -> nat -> list Z)
  (sym_fn : bstring -> bool) : Prop :=
  (forall k raw_bits, c_int_in_range k (ld_fn k raw_bits) = true) /\
  (forall base ptr_sz obj_sz off,
     obj_sz <= off ->
     in_byte_range base off (mk_byte_range base 0 (st_sz ptr_sz obj_sz)) = false) /\
  (forall idx, postinc_fn idx = (idx + 1, idx)) /\
  In KsaLibcMath.DepPointeeVal flag_deps /\
  (forall v, 0 <= v < Z.pow 2 32 -> KsaLibcMath.be_bytes_to_z (be_cas_fn v 4%nat) = v) /\
  sym_fn KsaLibcMath.sym_atomic_fetch_sub_8_expected = true.

Theorem refute_buggy_ksa_atomic_01_stdatomic_builtins :
  ~ atomic_01_spec
      KsaLibcMath.atomic_load_upstream
      KsaLibcMath.atomic_store_size_upstream
      KsaLibcMath.atomic_store_postinc_upstream
      KsaLibcMath.flag_test_and_set_from_upstream
      KsaLibcMath.be_cas_desired_bytes_upstream
      KsaLibcMath.resolve_gcc_atomic_symbol_upstream.
Proof.
  intros [Hld _].
  specialize (Hld CIKInt 4294967295).
  vm_compute in Hld. discriminate.
Qed.

Theorem fixed_ksa_atomic_01_stdatomic_builtins_satisfies_spec :
  atomic_01_spec
    KsaLibcMath.atomic_load_verified
    KsaLibcMath.atomic_store_size_verified
    KsaLibcMath.atomic_store_postinc_verified
    KsaLibcMath.flag_test_and_set_from_verified
    KsaLibcMath.be_cas_desired_bytes_verified
    KsaLibcMath.resolve_gcc_atomic_symbol_verified.
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - exact KsaLibcMath.atomic_load_verified_in_range.
  - exact KsaLibcMath.atomic_store_size_verified_no_clobber.
  - intro idx. reflexivity.
  - right; left; reflexivity.
  - exact KsaLibcMath.be_cas_verified_u32_exact.
  - exact (proj2 KsaLibcMath.refute_atomic_fetch_sub_8_upstream).
Qed.

(* ========================================================================= *)
(* Pillar 6: Libc POSIX (KSA-POSIX-01..05, #385..#389)                       *)
(* ========================================================================= *)

(* KSA-POSIX-01 (#385): time.h and sys/time.h *)

Definition posix_01_time_itimer_spec
  (sf_post : Z -> Z -> bool)
  (cg_post : Z -> Z -> Z -> bool)
  (tg_post : Z -> bool)
  (ct_asg : loc_id -> zone)
  (tz_asg : zone)
  (si_post : bool -> bool -> bool) : Prop :=
  (forall max res, KsaLibcPosix.posix_strftime_step max tt tt res -> sf_post max res = true) /\
  (forall clk res err, KsaLibcPosix.posix_clock_gettime_step clk res err -> cg_post clk res err = true) /\
  (forall res, c_int_min CIKLong <= res <= c_int_max CIKLong -> tg_post res = true) /\
  (forall buf off, 0 <= off < 26 -> zone_mem buf off (ct_asg buf) = true) /\
  (zone_mem LOC_TIMEZONE 0 tz_asg = true /\ zone_mem KsaLibcPosix.LOC_DAYLIGHT 0 tz_asg = true) /\
  (forall old_is_null old_init, KsaLibcPosix.posix_setitimer_step old_is_null old_init ->
                                si_post old_is_null old_init = true).

Theorem refute_buggy_ksa_posix_01_time_itimer :
  ~ posix_01_time_itimer_spec
      KsaLibcPosix.strftime_post_upstream
      (fun clk res _ => KsaLibcPosix.clock_gettime_post_upstream clk res)
      KsaLibcPosix.timegm_post_upstream
      KsaLibcPosix.ctime_r_assigns_upstream
      KsaLibcPosix.tzset_assigns_upstream
      KsaLibcPosix.setitimer_post_upstream.
Proof.
  intros [Hsf _].
  pose proof KsaLibcPosix.strftime_upstream_unsound_zero_max as Huns.
  apply Huns. exists 0. split; [lia |].
  apply Hsf. unfold KsaLibcPosix.posix_strftime_step. left; split; reflexivity.
Qed.

Theorem fixed_ksa_posix_01_time_itimer_satisfies_spec :
  posix_01_time_itimer_spec
    KsaLibcPosix.strftime_post_verified
    KsaLibcPosix.clock_gettime_post_verified
    KsaLibcPosix.timegm_post_verified
    KsaLibcPosix.ctime_r_assigns_verified
    KsaLibcPosix.tzset_assigns_verified
    KsaLibcPosix.setitimer_post_verified.
Proof.
  split; [| split; [| split; [| split; [| split; [split |]]]]].
  - intros max res Hstep.
    assert (Hmax : 0 <= max) by (destruct Hstep as [[-> _] | [? _]]; lia).
    exact (proj1 (KsaLibcPosix.strftime_verified_sound max tt tt res Hmax Hstep)).
  - intros clk res err Hstep.
    exact (proj1 (KsaLibcPosix.clock_gettime_verified_sound clk res err Hstep)).
  - exact KsaLibcPosix.timegm_verified_sound.
  - exact KsaLibcPosix.ctime_r_verified_covers_26_bytes.
  - exact (proj1 (proj2 (proj2 KsaLibcPosix.tzset_upstream_unsound_missing_globals))).
  - exact (proj2 (proj2 (proj2 KsaLibcPosix.tzset_upstream_unsound_missing_globals))).
  - exact KsaLibcPosix.setitimer_verified_sound.
Qed.

(* KSA-POSIX-02 (#386): sys/socket.h and netdb.h *)

Definition posix_02_socket_netdb_spec
  (rm_post : list Z -> bool -> Z -> bool)
  (ac_asg : loc_id -> loc_id -> loc_id -> Z -> bool -> zone)
  (gs_post : Z -> Z -> Z -> bool)
  (rv_post : Z -> Z -> Z -> Z -> bool)
  (ga_post : Z -> bool) : Prop :=
  (forall iovlens msg_trunc res,
     KsaLibcPosix.posix_recvmsg_step iovlens msg_trunc res ->
     rm_post iovlens msg_trunc res = true) /\
  (forall sock_loc addr_loc addrlen_loc addr_len,
     zone_mem addrlen_loc 0 (ac_asg sock_loc addr_loc addrlen_loc addr_len false) = true) /\
  (forall old_len actual_len written_bytes,
     KsaLibcPosix.posix_getsockname_step old_len actual_len written_bytes ->
     gs_post old_len actual_len written_bytes = true) /\
  (forall len flags res init_bytes,
     KsaLibcPosix.posix_recv_step len flags res init_bytes ->
     rv_post len flags res init_bytes = true) /\
  (forall res, In res KsaLibcPosix.getaddrinfo_errors_verified -> ga_post res = true).

Theorem refute_buggy_ksa_posix_02_socket_netdb :
  ~ posix_02_socket_netdb_spec
      (fun iov _ res => KsaLibcPosix.recvmsg_post_upstream iov res)
      (fun sl al _ alen _ => KsaLibcPosix.accept_assigns_upstream sl al alen)
      (fun ol nl _ => KsaLibcPosix.getsockname_post_upstream ol nl)
      KsaLibcPosix.recv_post_upstream
      KsaLibcPosix.getaddrinfo_post_upstream.
Proof.
  intros [Hrm _].
  pose proof KsaLibcPosix.recvmsg_upstream_unsound_iovlen_bound as [Hstep [Hbad _]].
  specialize (Hrm [10] false 10 Hstep). congruence.
Qed.

Theorem fixed_ksa_posix_02_socket_netdb_satisfies_spec :
  posix_02_socket_netdb_spec
    KsaLibcPosix.recvmsg_post_verified
    KsaLibcPosix.accept_assigns_verified
    KsaLibcPosix.getsockname_post_verified
    KsaLibcPosix.recv_post_verified
    KsaLibcPosix.getaddrinfo_post_verified.
Proof.
  split; [| split; [| split; [| split]]].
  - exact KsaLibcPosix.recvmsg_verified_sound.
  - intros sl al alen_loc alen.
    unfold KsaLibcPosix.accept_assigns_verified. simpl.
    unfold in_byte_range; simpl.
    rewrite Z.eqb_refl. simpl. rewrite !orb_true_r. reflexivity.
  - intros ol al wb Hstep.
    exact (proj1 (KsaLibcPosix.getsockname_verified_sound ol al wb Hstep)).
  - intros len flags res ib Hstep.
    exact (proj1 (KsaLibcPosix.recv_verified_sound len flags res ib Hstep)).
  - exact KsaLibcPosix.getaddrinfo_verified_sound.
Qed.

(* KSA-POSIX-03 (#387): unistd.h and getopt.h *)

Definition posix_03_unistd_getopt_spec
  (dup_post : Z -> Z -> bool)
  (gg_asg : loc_id -> Z -> zone)
  (go_asg : zone)
  (gl_pre : c_qual -> bool -> bool) : Prop :=
  (forall fildes res, KsaLibcPosix.posix_dup_step res -> dup_post fildes res = true) /\
  (forall grouplist_loc gidsetsize i,
     0 <= i < gidsetsize ->
     zone_mem grouplist_loc (4 * i) (gg_asg grouplist_loc gidsetsize) = true) /\
  (zone_mem LOC_OPTARG 0 go_asg = true /\
   zone_mem KsaLibcPosix.LOC_OPTARG_DEREF 0 go_asg = false) /\
  (forall q, gl_pre q true = true).

Theorem refute_buggy_ksa_posix_03_unistd_getopt :
  ~ posix_03_unistd_getopt_spec
      KsaLibcPosix.dup_post_upstream
      (fun _ _ => KsaLibcPosix.getgroups_assigns_upstream)
      KsaLibcPosix.getopt_assigns_upstream
      KsaLibcPosix.getopt_long_longopts_pre_upstream.
Proof.
  intros [Hdup _].
  pose proof (KsaLibcPosix.dup_upstream_unsound_lower_fd 100) as [Hstep [Hbad _]].
  specialize (Hdup 4 3 Hstep). congruence.
Qed.

Theorem fixed_ksa_posix_03_unistd_getopt_satisfies_spec :
  posix_03_unistd_getopt_spec
    (fun _ res => KsaLibcPosix.dup_post_verified res)
    KsaLibcPosix.getgroups_assigns_verified
    KsaLibcPosix.getopt_assigns_verified
    KsaLibcPosix.getopt_long_longopts_pre_verified.
Proof.
  split; [| split; [| split; [split |]]].
  - intros _ res Hstep. exact (KsaLibcPosix.dup_verified_sound res Hstep).
  - exact KsaLibcPosix.getgroups_verified_covers_elements.
  - exact (proj1 (proj2 (proj2 KsaLibcPosix.getopt_upstream_unsound_optarg_vs_deref))).
  - exact (proj2 (proj2 (proj2 KsaLibcPosix.getopt_upstream_unsound_optarg_vs_deref))).
  - intro q. reflexivity.
Qed.

(* KSA-POSIX-04 (#388): pthread.h and signal.h *)

Definition posix_04_pthread_signal_spec
  (cw_post : Z -> bool)
  (ml_post : Z -> bool)
  (po_asg : loc_id -> zone -> zone)
  (ps_post : Z -> bool) : Prop :=
  (forall res, In res KsaLibcPosix.pthread_cond_wait_errors_verified -> cw_post res = true) /\
  (forall res, In res KsaLibcPosix.pthread_mutex_lock_errors_verified -> ml_post res = true) /\
  (forall once_loc cb_footprint actual s1 s2,
     zone_sub actual (po_asg once_loc cb_footprint) ->
     frame_sound actual s1 s2 ->
     frame_sound (po_asg once_loc cb_footprint) s1 s2) /\
  (forall once_loc cb, zone_sub cb (po_asg once_loc cb)) /\
  (forall res, In res KsaLibcPosix.pthread_sigmask_errors_verified -> ps_post res = true).

Theorem refute_buggy_ksa_posix_04_pthread_signal :
  ~ posix_04_pthread_signal_spec
      KsaLibcPosix.pthread_cond_wait_post_upstream
      KsaLibcPosix.pthread_mutex_lock_post_upstream
      (fun once_loc _ => KsaLibcPosix.pthread_once_assigns_upstream once_loc)
      KsaLibcPosix.pthread_sigmask_post_upstream.
Proof.
  intros [Hcw _].
  pose proof KsaLibcPosix.pthread_cond_wait_upstream_unsound_eperm as [Hbad _].
  specialize (Hcw KsaLibcPosix.EPERM).
  assert (Hin : In KsaLibcPosix.EPERM KsaLibcPosix.pthread_cond_wait_errors_verified).
  { simpl. auto. }
  specialize (Hcw Hin). congruence.
Qed.

Theorem fixed_ksa_posix_04_pthread_signal_satisfies_spec :
  posix_04_pthread_signal_spec
    KsaLibcPosix.pthread_cond_wait_post_verified
    KsaLibcPosix.pthread_mutex_lock_post_verified
    KsaLibcPosix.pthread_once_assigns_verified
    KsaLibcPosix.pthread_sigmask_post_verified.
Proof.
  split; [| split; [| split; [| split]]].
  - intros res Hin.
    exact (proj1 (KsaLibcPosix.pthread_cond_wait_verified_sound
                    res 100 101 [] (fun _ _ => None) (fun _ _ => None)
                    Hin (fun _ _ H => match Bool.diff_false_true H with end)
                    (fun _ _ _ => eq_refl))).
  - exact KsaLibcPosix.pthread_mutex_lock_verified_sound.
  - exact KsaLibcPosix.pthread_once_verified_frame_sound.
  - intros once_loc cb b off Hmem.
    unfold KsaLibcPosix.pthread_once_assigns_verified. simpl.
    rewrite Hmem, orb_true_r. reflexivity.
  - exact KsaLibcPosix.pthread_sigmask_verified_sound.
Qed.

(* KSA-POSIX-05 (#389): sys/{msg,stat,wait,sendfile,resource}.h, __fc_select.h *)

Definition posix_05_msg_stat_wait_select_spec
  (mr_asg : loc_id -> Z -> zone)
  (ut_asg : loc_id -> zone)
  (wp_post : Z -> bool -> bool -> bool)
  (sf_post : bool -> bool -> bool)
  (ps_pre : c_qual -> c_qual -> bool -> bool -> bool)
  (sr_asg : loc_id -> loc_id -> zone) : Prop :=
  (forall msgp_loc msgsz off,
     0 <= msgsz -> 0 <= off < c_int_size CIKLong + msgsz ->
     zone_mem msgp_loc off (mr_asg msgp_loc msgsz) = true) /\
  (forall fs_loc, zone_mem LOC_ERRNO 0 (ut_asg fs_loc) = true) /\
  (forall stat_is_null res st_init,
     KsaLibcPosix.posix_waitpid_step stat_is_null tt tt (res, st_init) ->
     wp_post res stat_is_null st_init = true) /\
  (forall off_is_null off_init,
     KsaLibcPosix.posix_sendfile_step off_is_null off_init ->
     sf_post off_is_null off_init = true) /\
  (forall tq sq, ps_pre tq sq true true = true) /\
  (forall rlim_loc rlp_loc,
     rlp_loc <> rlim_loc -> rlp_loc <> LOC_ERRNO ->
     zone_mem rlp_loc 0 (sr_asg rlim_loc rlp_loc) = false).

Theorem refute_buggy_ksa_posix_05_msg_stat_wait_select :
  ~ posix_05_msg_stat_wait_select_spec
      KsaLibcPosix.msgrcv_assigns_upstream
      KsaLibcPosix.utimensat_assigns_upstream
      KsaLibcPosix.waitpid_post_upstream
      KsaLibcPosix.sendfile_post_upstream
      KsaLibcPosix.pselect_const_pre_upstream
      KsaLibcPosix.setrlimit_assigns_upstream.
Proof.
  intros [Hmr _].
  pose proof (KsaLibcPosix.msgrcv_upstream_unsound_mtext_offset 100 1 ltac:(lia)) as [Hbad _].
  specialize (Hmr 100 1 (c_int_size CIKLong + 1 - 1) ltac:(lia) ltac:(simpl; lia)).
  congruence.
Qed.

Theorem fixed_ksa_posix_05_msg_stat_wait_select_satisfies_spec :
  posix_05_msg_stat_wait_select_spec
    KsaLibcPosix.msgrcv_assigns_verified
    KsaLibcPosix.utimensat_assigns_verified
    KsaLibcPosix.waitpid_post_verified
    KsaLibcPosix.sendfile_post_verified
    KsaLibcPosix.pselect_const_pre_verified
    (fun rlim_loc _ => KsaLibcPosix.setrlimit_assigns_verified rlim_loc).
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - exact KsaLibcPosix.msgrcv_verified_covers_mtype_and_mtext.
  - intro fs_loc.
    unfold KsaLibcPosix.utimensat_assigns_verified. simpl.
    unfold in_byte_range; simpl. rewrite orb_true_r. reflexivity.
  - intros stat_is_null res st_init Hstep.
    exact (proj1 (KsaLibcPosix.waitpid_verified_sound stat_is_null tt tt (res, st_init) I Hstep)).
  - exact KsaLibcPosix.sendfile_verified_sound.
  - intros tq sq. reflexivity.
  - intros rlim_loc rlp_loc Hne1 Hne2.
    exact (proj2 (KsaLibcPosix.setrlimit_upstream_unsound_const_rlp_assigns
                    rlim_loc rlp_loc Hne1 Hne2)).
Qed.
