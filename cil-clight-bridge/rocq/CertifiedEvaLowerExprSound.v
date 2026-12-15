(** * CertifiedEvaLowerExprSound: CompCert 3.18 expression, lvalue-address,
      and branch lowering soundness proofs for `CertifiedEvaLower`.

    Proves directly against upstream CompCert 3.18 `Clight.eval_expr`,
    `Clight.eval_lvalue`, `Cop`, `Ctypes`, and `CertifiedEvaChecker.cfg_step`
    that pure expression lowering, lvalue address lowering, hoisted memory
    loads, and branch lowering faithfully simulate Clight evaluation. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Maps Coqlib.
From compcert.common Require Import Values AST Memory Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaDomain CertifiedEvaMemSound CertifiedEvaChecker CertifiedEvaLower.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Simulation relation, memory/machdep predicates, pure CFG expressions   *)
(* ========================================================================= *)

Definition machdep_ok_lp64 (md : cil_machdep) : Prop :=
  check_machdep md x86_64_linux_compcert_cfg = VOk tt \/
  check_machdep md aarch64_linux_compcert_cfg = VOk tt \/
  check_machdep md riscv64_linux_compcert_cfg = VOk tt.

Lemma machdep_ok_lp64_sizeof : forall md ce cce t,
  machdep_ok_lp64 md ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_sizeof_type md ce t = Ctypes.sizeof cce (to_ctype t).
Proof.
  intros md ce cce t [H | [H | H]] Hce Hcl.
  - eapply check_composite_env_sizeof_agree; eassumption.
  - eapply check_composite_env_sizeof_agree_aarch64; eassumption.
  - eapply check_composite_env_sizeof_agree_riscv64; eassumption.
Qed.

Lemma machdep_ok_lp64_alignof : forall md ce cce t,
  machdep_ok_lp64 md ->
  check_composite_env ce cce = VOk tt ->
  btype_composites_closed ce t ->
  cil_alignof_type md ce t = Ctypes.alignof cce (to_ctype t).
Proof.
  intros md ce cce t [H | [H | H]] Hce Hcl.
  - eapply check_composite_env_alignof_agree; eassumption.
  - eapply check_composite_env_alignof_agree_aarch64; eassumption.
  - eapply check_composite_env_alignof_agree_riscv64; eassumption.
Qed.

Definition lower_env_rel
  (ge : Clight.genv) (e : Clight.env) (mem_vars : list Z) (max_id : Z)
  (le_cl le_cfg : Clight.temp_env) (m : mem) : Prop :=
  (forall tid,
     0 < tid <= max_id ->
     Maps.PTree.get (pos_of_z tid) le_cl =
     Maps.PTree.get (pos_of_z (tmp_cfg_id tid)) le_cfg) /\
  (forall vid b ty v,
     0 < vid <= max_id ->
     is_mem_var mem_vars vid = false ->
     is_supported_mem_btype ty = true ->
     Maps.PTree.get (pos_of_z vid) e = Some (b, to_ctype ty) ->
     Mem.load (chunk_of_btype ty) m b 0 = Some v ->
     Maps.PTree.get (pos_of_z (var_cfg_id vid)) le_cfg = Some v) /\
  (forall vid b ty,
     0 < vid <= max_id ->
     is_mem_var mem_vars vid = true ->
     Maps.PTree.get (pos_of_z vid) e = Some (b, ty) ->
     Maps.PTree.get (pos_of_z (var_cfg_id vid)) le_cfg = Some (Vptr b Ptrofs.zero)) /\
  (forall vid b,
     0 < vid <= max_id ->
     is_mem_var mem_vars vid = true ->
     Maps.PTree.get (pos_of_z vid) e = None ->
     Globalenvs.Genv.find_symbol ge (pos_of_z vid) = Some b ->
     Maps.PTree.get (pos_of_z (var_cfg_id vid)) le_cfg = Some (Vptr b Ptrofs.zero)) /\
  (forall vid,
     0 < vid <= max_id ->
     is_mem_var mem_vars vid = false ->
     Maps.PTree.get (pos_of_z vid) e = None ->
     Globalenvs.Genv.find_symbol ge (pos_of_z vid) = None).

Definition mem_loads_defined (m : mem) : Prop :=
  forall ty b ofs v,
    is_supported_mem_btype ty = true ->
    Mem.load (chunk_of_btype ty) m b ofs = Some v ->
    val_is_defined_for_btype ty v.

Fixpoint expr_loads_defined (ge : Clight.genv) (e : Clight.env) (le : Clight.temp_env)
  (m : mem) (mem_vars : list Z) (ex : clight_expr) : Prop :=
  match ex with
  | KEConstInt _ _ | KEConstLong _ _ | KEConstFloat32 _ _ | KEConstFloat64 _ _
  | KETemp _ _ | KESizeof _ _ | KEAlignof _ _ => True
  | KEVar vid ty =>
      is_mem_var mem_vars vid = true ->
      is_supported_mem_btype ty = true ->
      forall b v,
        Clight.eval_lvalue ge e le m (to_clight_expr (KEVar vid ty)) b Ptrofs.zero Ctypes.Full ->
        Mem.load (chunk_of_btype ty) m b 0 = Some v ->
        val_is_defined_for_btype ty v
  | KEAddrof inner _ => lval_loads_defined ge e le m mem_vars inner
  | KEDeref pe elem_ty =>
      expr_loads_defined ge e le m mem_vars pe /\
      (is_supported_mem_btype elem_ty = true ->
       forall b ofs v,
         Clight.eval_expr ge e le m (to_clight_expr pe) (Vptr b ofs) ->
         Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some v ->
         val_is_defined_for_btype elem_ty v)
  | KEField base fid fty =>
      lval_loads_defined ge e le m mem_vars base /\
      (is_supported_mem_btype fty = true ->
       forall b ofs v,
         Clight.eval_lvalue ge e le m (to_clight_expr (KEField base fid fty)) b ofs Ctypes.Full ->
         Mem.load (chunk_of_btype fty) m b (Ptrofs.unsigned ofs) = Some v ->
         val_is_defined_for_btype fty v)
  | KEUnop _ a _ | KECast a _ => expr_loads_defined ge e le m mem_vars a
  | KEBinop _ a b _ =>
      expr_loads_defined ge e le m mem_vars a /\ expr_loads_defined ge e le m mem_vars b
  end
with lval_loads_defined (ge : Clight.genv) (e : Clight.env) (le : Clight.temp_env)
  (m : mem) (mem_vars : list Z) (lv : clight_expr) : Prop :=
  match lv with
  | KEDeref pe _ => expr_loads_defined ge e le m mem_vars pe
  | KEField base _ _ => lval_loads_defined ge e le m mem_vars base
  | _ => True
  end.

Lemma mem_loads_defined_to_expr_lval : forall ge e le m mem_vars ex,
  mem_loads_defined m ->
  expr_loads_defined ge e le m mem_vars ex /\
  lval_loads_defined ge e le m mem_vars ex.
Proof.
  intros ge e le m mem_vars ex Hdef; induction ex; simpl; repeat split;
    try exact I; try tauto; intros; eapply Hdef; eassumption.
Qed.

Fixpoint cfg_expr_pure (bound : Z) (e : clight_expr) : Prop :=
  match e with
  | KEConstInt _ _ | KEConstLong _ _ | KEConstFloat32 _ _ | KEConstFloat64 _ _ => True
  | KETemp t _ => 0 < t < bound
  | KEUnop _ a _ | KECast a _ => cfg_expr_pure bound a
  | KEBinop _ a b _ => cfg_expr_pure bound a /\ cfg_expr_pure bound b
  | _ => False
  end.

Lemma cfg_expr_pure_mono : forall bound bound' ke,
  bound <= bound' ->
  cfg_expr_pure bound ke ->
  cfg_expr_pure bound' ke.
Proof.
  intros bound bound' ke Hle.
  induction ke; simpl; intros Hp; try exact Hp; try lia; try (apply IHke; exact Hp).
  destruct Hp as [H1 H2]; split; [apply IHke1 | apply IHke2]; assumption.
Qed.

Definition cfg_env_agree_below (bound : Z) (le1 le2 : Clight.temp_env) : Prop :=
  forall z, 0 < z < bound ->
    Maps.PTree.get (pos_of_z z) le1 = Maps.PTree.get (pos_of_z z) le2.

Lemma cfg_env_agree_below_refl : forall bound le,
  cfg_env_agree_below bound le le.
Proof. intros bound le z _; reflexivity. Qed.

Lemma cfg_env_agree_below_trans : forall bound le1 le2 le3,
  cfg_env_agree_below bound le1 le2 ->
  cfg_env_agree_below bound le2 le3 ->
  cfg_env_agree_below bound le1 le3.
Proof. intros bound le1 le2 le3 H12 H23 z Hz; rewrite (H12 z Hz); apply H23; exact Hz. Qed.

Lemma cfg_env_agree_below_mono : forall b1 b2 le1 le2,
  b1 <= b2 ->
  cfg_env_agree_below b2 le1 le2 ->
  cfg_env_agree_below b1 le1 le2.
Proof. intros b1 b2 le1 le2 Hle Hag z Hz; apply Hag; lia. Qed.

Lemma cfg_env_agree_below_set : forall bound dst v le,
  bound <= dst ->
  cfg_env_agree_below bound le (Maps.PTree.set (pos_of_z dst) v le).
Proof.
  intros bound dst v le Hle z Hz.
  rewrite Maps.PTree.gso; [reflexivity |].
  intro Heq. apply pos_of_z_inj in Heq; lia.
Qed.

Lemma cfg_expr_pure_eval_agree : forall ge e le1 le2 m bound ke v,
  cfg_expr_pure bound ke ->
  cfg_env_agree_below bound le1 le2 ->
  Clight.eval_expr ge e le1 m (to_clight_expr ke) v ->
  Clight.eval_expr ge e le2 m (to_clight_expr ke) v.
Proof.
  intros ge e le1 le2 m bound ke.
  induction ke; intros val0 Hp Hag Hev; simpl in Hp; try contradiction;
    inversion Hev; subst;
    try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
  - constructor.
  - constructor.
  - constructor.
  - constructor.
  - constructor. rewrite <- (Hag tid Hp). assumption.
  - econstructor; [apply IHke; eassumption | assumption].
  - destruct Hp as [Hp1 Hp2].
    econstructor; [apply IHke1; eassumption | apply IHke2; eassumption | assumption].
  - econstructor; [apply IHke; eassumption | assumption].
Qed.

Lemma lower_env_rel_agree_below : forall ge e mem_vars max_id bound le_cl le_cfg le_cfg' m,
  2 * max_id + 2 <= bound ->
  cfg_env_agree_below bound le_cfg le_cfg' ->
  lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
  lower_env_rel ge e mem_vars max_id le_cl le_cfg' m.
Proof.
  intros ge e mem_vars max_id bound le_cl le_cfg le_cfg' m Hbd Hag [Ht [Hnm [Hml [Hmg Hng]]]].
  unfold lower_env_rel, tmp_cfg_id, var_cfg_id in *.
  repeat split; intros.
  - rewrite <- (Hag (2 * tid) ltac:(lia)). apply Ht; assumption.
  - rewrite <- (Hag (2 * vid + 1) ltac:(lia)). eapply Hnm; eassumption.
  - rewrite <- (Hag (2 * vid + 1) ltac:(lia)). eapply Hml; eassumption.
  - rewrite <- (Hag (2 * vid + 1) ltac:(lia)). eapply Hmg; eassumption.
  - eapply Hng; eassumption.
Qed.

Definition cfg_nodes_subset (nds1 nds2 : list cfg_node) : Prop :=
  forall nd, In nd nds1 -> In nd nds2.

Lemma cfg_nodes_subset_refl : forall nds, cfg_nodes_subset nds nds.
Proof. intros nds nd H; exact H. Qed.

Lemma cfg_nodes_subset_trans : forall nds1 nds2 nds3,
  cfg_nodes_subset nds1 nds2 ->
  cfg_nodes_subset nds2 nds3 ->
  cfg_nodes_subset nds1 nds3.
Proof. intros nds1 nds2 nds3 H12 H23 nd H; apply H23, H12, H. Qed.

Lemma ls_extends_nodes_subset : forall st1 st2 nds,
  ls_extends st1 st2 ->
  cfg_nodes_subset (ls_nodes st2) nds ->
  cfg_nodes_subset (ls_nodes st1) nds.
Proof. intros st1 st2 nds [_ [_ Hext]] Hsub nd Hin; apply Hsub, Hext, Hin. Qed.

Lemma cfg_step_mono : forall fe ge e f1 f2 s1 s2,
  cfg_nodes_subset (cg_nodes f1) (cg_nodes f2) ->
  cfg_step fe ge e f1 s1 s2 ->
  cfg_step fe ge e f2 s1 s2.
Proof.
  intros fe ge e f1 f2 s1 s2 Hsub Hstep.
  destruct Hstep;
    [ eapply CStep_skip | eapply CStep_set | eapply CStep_branch_true | eapply CStep_branch_false
    | eapply CStep_branch_cmp | eapply CStep_branch_bool | eapply CStep_switch | eapply CStep_bounds
    | eapply CStep_load | eapply CStep_store | eapply CStep_alloc | eapply CStep_extern_pure ];
    try (apply Hsub; eassumption); eassumption.
Qed.

Lemma cfg_reachable_mono : forall fe ge e f1 f2 s1 s2,
  cfg_nodes_subset (cg_nodes f1) (cg_nodes f2) ->
  cfg_reachable fe ge e f1 s1 s2 ->
  cfg_reachable fe ge e f2 s1 s2.
Proof.
  intros fe ge e f1 f2 s1 s2 Hsub Hreach.
  induction Hreach as [|s1' s2' Hr IH Hst].
  - apply CReach_refl.
  - eapply CReach_step; [exact IH | eapply cfg_step_mono; eassumption].
Qed.

Lemma cfg_reachable_trans : forall fe ge e f s1 s2 s3,
  cfg_reachable fe ge e f s1 s2 ->
  cfg_reachable fe ge e f s2 s3 ->
  cfg_reachable fe ge e f s1 s3.
Proof.
  intros fe ge e f s1 s2 s3 H12 H23.
  induction H23 as [|s2' s3' Hr IH Hst].
  - exact H12.
  - eapply CReach_step; [exact IH | exact Hst].
Qed.

(* ========================================================================= *)
(* 2. CompCert Ctypes/Cop helpers and combinator evaluation soundness        *)
(* ========================================================================= *)

Lemma access_mode_supported_btype : forall ty,
  is_supported_mem_btype ty = true ->
  Ctypes.access_mode (to_ctype ty) = Ctypes.By_value (chunk_of_btype ty).
Proof.
  intros ty Hs.
  destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; simpl in *; try discriminate;
    try (destruct sz, sg); try (destruct fsz); destruct vol; try discriminate; reflexivity.
Qed.

Lemma deref_loc_supported_load : forall ty m b ofs v,
  is_supported_mem_btype ty = true ->
  Clight.deref_loc (to_ctype ty) m b ofs Ctypes.Full v ->
  Mem.load (chunk_of_btype ty) m b (Ptrofs.unsigned ofs) = Some v.
Proof.
  intros ty m b ofs v Hsup Hdl.
  pose proof (access_mode_supported_btype ty Hsup) as Ham.
  inversion Hdl; subst; try congruence.
  rewrite Ham in H. injection H as <-.
  unfold Mem.loadv in H0.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Ptrofs.modulus);
    [exact H0 | discriminate].
Qed.

Lemma lookup_field_in : forall fs fid f,
  lookup_field fs fid = Some f ->
  In f fs /\ fd_id f = fid.
Proof.
  induction fs as [|hd tl IH]; intros fid f Hlu; simpl in Hlu; [discriminate |].
  destruct (Z.eqb (fd_id hd) fid) eqn:E.
  - inversion Hlu; subst. apply Z.eqb_eq in E. split; [left; reflexivity | exact E].
  - apply IH in Hlu; destruct Hlu as [Hin Hid]; split; [right; exact Hin | exact Hid].
Qed.

Lemma vptrofs_repr_eq_vlong : forall z,
  Values.Vptrofs (Ptrofs.repr z) = Vlong (Int64.repr z).
Proof.
  intro z. unfold Values.Vptrofs. change Archi.ptr64 with true. cbn iota.
  f_equal. unfold Ptrofs.to_int64.
  apply Int64.eqm_samerepr.
  pose proof (Ptrofs.eqm_unsigned_repr z) as Heqm.
  unfold Ptrofs.eqm in Heqm.
  change Ptrofs.modulus with Int64.modulus in Heqm.
  apply Int64.eqm_sym. exact Heqm.
Qed.

Lemma sem_cast_idempotent : forall ty v1 v m,
  is_idempotent_cast_btype ty = true ->
  Cop.sem_cast v1 (to_ctype ty) (to_ctype ty) m = Some v ->
  v = v1.
Proof.
  intros ty v1 v m Hid Hsc.
  destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; simpl in Hid; try discriminate;
    try (destruct sz); try (destruct fsz); destruct vol; try discriminate;
    cbn [to_ctype to_intsize to_signedness to_floatsize to_attr] in Hsc;
    unfold Cop.sem_cast, Cop.classify_cast in Hsc;
    change Archi.ptr64 with true in Hsc; cbn beta iota in Hsc;
    destruct v1; try discriminate;
    try (destruct sg; simpl in Hsc);
    injection Hsc as <-; reflexivity.
Qed.

Lemma retype_ptr_pure : forall bound e et,
  cfg_expr_pure bound e ->
  cfg_expr_pure bound (retype_ptr e et).
Proof.
  intros bound e et Hp. unfold retype_ptr.
  destruct e; try (destruct (btype_eqb _ (BTpointer et false)); exact Hp).
  destruct ty; try (destruct vol);
    try (destruct (btype_eqb _ (BTpointer et false)); exact Hp);
    exact Hp.
Qed.

Lemma add_byte_offset_pure : forall bound base off et,
  cfg_expr_pure bound base ->
  cfg_expr_pure bound (add_byte_offset base off et).
Proof.
  intros bound base off et Hp. unfold add_byte_offset.
  destruct (Z.eqb off 0); [apply retype_ptr_pure; exact Hp |].
  destruct (Z.eqb (Z.modulo off 8) 0);
    [apply retype_ptr_pure; simpl; split; [apply retype_ptr_pure; exact Hp | exact I] |].
  destruct (Z.eqb (Z.modulo off 4) 0);
    [apply retype_ptr_pure; simpl; split; [apply retype_ptr_pure; exact Hp | exact I] |].
  destruct (Z.eqb (Z.modulo off 2) 0);
    (apply retype_ptr_pure; simpl; split; [apply retype_ptr_pure; exact Hp | exact I]).
Qed.

Lemma cast_for_assign_pure : forall bound kr dst_ty,
  cfg_expr_pure bound kr ->
  cfg_expr_pure bound (cast_for_assign kr dst_ty).
Proof.
  intros bound kr dst_ty Hp. unfold cast_for_assign.
  destruct (btype_eqb (clight_typeof kr) dst_ty && is_idempotent_cast_btype dst_ty);
    [exact Hp | simpl; exact Hp].
Qed.

Theorem retype_ptr_eval_sound : forall ge e le m expr et et0 v,
  clight_typeof expr = BTpointer et0 false ->
  (match v with Vptr _ _ | Vlong _ => True | _ => False end) ->
  Clight.eval_expr ge e le m (to_clight_expr expr) v ->
  Clight.eval_expr ge e le m (to_clight_expr (retype_ptr expr et)) v.
Proof.
  intros ge e le m expr et et0 val0 Hty Hv Hev.
  destruct val0; simpl in Hv; try contradiction.
  all: unfold retype_ptr; cbn zeta; destruct expr; simpl in Hty; subst ty.
  all: try now (inversion Hev; subst;
                [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end];
                apply Clight.eval_Etempvar; assumption).
  all: destruct (btype_eqb _ _); [exact Hev |
         eapply Clight.eval_Ecast; [exact Hev |];
         cbn [to_clight_expr Clight.typeof to_ctype to_attr];
         unfold Cop.sem_cast, Cop.classify_cast;
         (try change Archi.ptr64 with true); reflexivity].
Qed.

Lemma add_byte_offset_step_sound : forall (ge : Clight.genv) e le m base_ptr et0 step_ty step_sz off b ofs,
  clight_typeof base_ptr = BTpointer et0 false ->
  0 <= off <= i32_max ->
  0 < step_sz ->
  Z.modulo off step_sz = 0 ->
  Ctypes.sizeof ge (to_ctype step_ty) = step_sz ->
  Clight.eval_expr ge e le m (to_clight_expr base_ptr) (Vptr b ofs) ->
  Clight.eval_expr ge e le m
    (to_clight_expr
       (KEBinop BAdd (retype_ptr base_ptr step_ty)
          (KEConstInt (Z.div off step_sz) (BTint BI32 BSigned false))
          (BTpointer step_ty false)))
    (Vptr b (Ptrofs.add ofs (Ptrofs.repr off))).
Proof.
  intros ge e le m base_ptr et0 step_ty step_sz off b ofs Hty Hoff Hszp Hmod Hsz Hev.
  eapply Clight.eval_Ebinop.
  - eapply retype_ptr_eval_sound with (v := Vptr b ofs); [exact Hty | exact I | exact Hev].
  - apply Clight.eval_Econst_int.
  - rewrite !to_clight_expr_typeof, retype_ptr_typeof.
    cbn [Clight.typeof clight_typeof to_ctype to_intsize to_signedness to_attr to_clight_binop].
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add,
      Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes,
      Cop.sem_add_ptr_int, Cop.ptrofs_of_int.
    change Archi.ptr64 with true; cbn beta iota.
    rewrite Hsz.
    f_equal. f_equal. f_equal.
    unfold Ptrofs.of_ints.
    assert (Hq_range : Int.min_signed <= Z.div off step_sz <= Int.max_signed).
    { unfold i32_max in Hoff.
      change Int.min_signed with (-2147483648).
      change Int.max_signed with 2147483647.
      assert (Hlo : 0 <= Z.div off step_sz) by (apply Z.div_pos; lia).
      assert (Hhi : Z.div off step_sz <= off) by (apply Z.div_le_upper_bound; nia).
      lia. }
    rewrite Int.signed_repr by exact Hq_range.
    assert (Hmul : step_sz * Z.div off step_sz = off).
    { pose proof (Z.div_mod off step_sz ltac:(lia)) as Hdm. lia. }
    unfold Ptrofs.mul.
    apply Ptrofs.eqm_samerepr.
    rewrite <- Hmul at 2.
    apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Theorem add_byte_offset_eval_sound : forall ge e le m base_ptr et0 off elem_ty b ofs,
  clight_typeof base_ptr = BTpointer et0 false ->
  0 <= off <= i32_max ->
  Clight.eval_expr ge e le m (to_clight_expr base_ptr) (Vptr b ofs) ->
  Clight.eval_expr ge e le m
    (to_clight_expr (add_byte_offset base_ptr off elem_ty))
    (Vptr b (Ptrofs.add ofs (Ptrofs.repr off))).
Proof.
  intros ge e le m base_ptr et0 off elem_ty b ofs Hty Hoff Hev.
  unfold add_byte_offset.
  destruct (Z.eqb off 0) eqn:Ez.
  - apply Z.eqb_eq in Ez; subst off.
    change (Ptrofs.repr 0) with Ptrofs.zero.
    rewrite Ptrofs.add_zero.
    eapply retype_ptr_eval_sound; [exact Hty | exact I | exact Hev].
  - destruct (Z.eqb (Z.modulo off 8) 0) eqn:E8.
    + apply Z.eqb_eq in E8.
      eapply retype_ptr_eval_sound; [reflexivity | exact I |].
      eapply add_byte_offset_step_sound; [exact Hty | exact Hoff | lia | exact E8 | reflexivity | exact Hev].
    + destruct (Z.eqb (Z.modulo off 4) 0) eqn:E4.
      * apply Z.eqb_eq in E4.
        eapply retype_ptr_eval_sound; [reflexivity | exact I |].
        eapply add_byte_offset_step_sound; [exact Hty | exact Hoff | lia | exact E4 | reflexivity | exact Hev].
      * destruct (Z.eqb (Z.modulo off 2) 0) eqn:E2.
        -- apply Z.eqb_eq in E2.
           eapply retype_ptr_eval_sound; [reflexivity | exact I |].
           eapply add_byte_offset_step_sound; [exact Hty | exact Hoff | lia | exact E2 | reflexivity | exact Hev].
        -- eapply retype_ptr_eval_sound; [reflexivity | exact I |].
           eapply add_byte_offset_step_sound;
             [exact Hty | exact Hoff | lia | apply Z.mod_1_r | reflexivity | exact Hev].
Qed.

Theorem cast_for_assign_eval_sound : forall ge e le m kr dst_ty v2 v,
  Clight.eval_expr ge e le m (to_clight_expr kr) v2 ->
  Cop.sem_cast v2 (to_ctype (clight_typeof kr)) (to_ctype dst_ty) m = Some v ->
  Clight.eval_expr ge e le m (to_clight_expr (cast_for_assign kr dst_ty)) v.
Proof.
  intros ge e le m kr dst_ty v2 v Hev Hsc.
  unfold cast_for_assign.
  destruct (btype_eqb (clight_typeof kr) dst_ty && is_idempotent_cast_btype dst_ty) eqn:Ec.
  - apply andb_true_iff in Ec; destruct Ec as [Heq Hid].
    apply btype_eqb_eq in Heq. rewrite Heq in Hsc.
    apply (sem_cast_idempotent dst_ty v2 v m Hid) in Hsc; subst v.
    exact Hev.
  - eapply Clight.eval_Ecast; [exact Hev | rewrite to_clight_expr_typeof; exact Hsc].
Qed.

Lemma resolve_field_addr_eval_sound : forall ge e le m comps base_ptr et0 cid fid fty addr_e fty' co b ofs0 delta bf bound,
  check_composite_env comps (Clight.genv_cenv ge) = VOk tt ->
  clight_typeof base_ptr = BTpointer et0 false ->
  cfg_expr_pure bound base_ptr ->
  resolve_field_addr comps base_ptr (BTstruct cid false) fid fty = VOk (addr_e, fty') ->
  Clight.eval_expr ge e le m (to_clight_expr base_ptr) (Vptr b ofs0) ->
  Maps.PTree.get (pos_of_z cid) (Clight.genv_cenv ge) = Some co ->
  Ctypes.field_offset (Clight.genv_cenv ge) (pos_of_z fid) (Ctypes.co_members co) = Errors.OK (delta, bf) ->
  fty' = fty /\
  bf = Ctypes.Full /\
  cfg_expr_pure bound addr_e /\
  Clight.eval_expr ge e le m (to_clight_expr addr_e) (Vptr b (Ptrofs.add ofs0 (Ptrofs.repr delta))).
Proof.
  intros ge e le m comps base_ptr et0 cid fid fty addr_e fty' co b ofs0 delta bf bound
    Hce Hbp Hpure Hres Hev Hco Hfo.
  unfold resolve_field_addr in Hres.
  destruct (lookup_comp comps cid) as [c|] eqn:Hlc; [|discriminate].
  destruct (cd_is_struct c && negb (cd_packed c)) eqn:Hst; [|discriminate].
  destruct (lookup_field (cd_fields c) fid) as [f|] eqn:Hlf; [|discriminate].
  destruct (negb (fd_is_bitfield f) && negb (btype_volatile fty) &&
            btype_eqb (fd_type f) fty && Z.leb 0 (fd_offset f) && Z.leb (fd_offset f) i32_max) eqn:Hok;
    [|discriminate].
  inversion Hres; subst; clear Hres.
  repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H end.
  apply Z.leb_le in H1; apply Z.leb_le in H0.
  apply lookup_field_in in Hlf; destruct Hlf as [Hin Hfid].
  pose proof (check_composite_env_field_offset_agree comps (Clight.genv_cenv ge) cid c f Hce Hlc Hin)
    as [co' [Hget' [_ Hfo']]].
  rewrite Hco in Hget'; injection Hget' as <-.
  rewrite Hfid in Hfo'.
  rewrite Hfo in Hfo'; injection Hfo' as Hdelta Hbf; subst delta bf.
  repeat split.
  - apply add_byte_offset_pure; exact Hpure.
  - eapply add_byte_offset_eval_sound; [exact Hbp | lia | exact Hev].
Qed.

(* ========================================================================= *)
(* 3. Lowering type-preservation lemmas for CompCert Cop operations          *)
(* ========================================================================= *)

Lemma lower_expr_type_rel : forall cfg mem_vars e st ke loads st',
  lower_expr cfg mem_vars e st = VOk (ke, loads, st') ->
  clight_typeof ke = clight_typeof e \/
  (exists et n, clight_typeof e = BTarray et n false /\ clight_typeof ke = BTpointer et false) \/
  (exists cid, (clight_typeof e = BTstruct cid false \/ clight_typeof e = BTunion cid false) /\
               clight_typeof ke = BTpointer (BTint BI8 BUnsigned false) false).
Proof.
  intros cfg mem_vars e st ke loads st' H.
  pose proof (lower_expr_typeof cfg mem_vars e st ke loads st' H) as [_ [Hna Harr]].
  destruct (is_agg_btype (clight_typeof e)) eqn:Hagg; [| left; apply Hna; reflexivity].
  destruct e; cbn [clight_typeof is_agg_btype] in Hagg; cbn [lower_expr] in H;
    try now (destruct ty; simpl in Hagg; (try discriminate); (try destruct vol); discriminate).
  - (* KEVar *)
    destruct (Z.gtb id 0); cbn [negb] in H; [|discriminate].
    destruct (btype_volatile ty) eqn:Hv; [discriminate |].
    destruct ty; simpl in Hagg, Hv; (try discriminate); subst vol;
      (destruct (is_mem_var mem_vars id); [|discriminate]);
      inversion H; subst; simpl.
    + right; left; exists ty, len; split; reflexivity.
    + right; right; exists cid; split; [left; reflexivity | reflexivity].
    + right; right; exists cid; split; [right; reflexivity | reflexivity].
  - (* KETemp *)
    destruct (Z.gtb tid 0 && negb (btype_volatile ty)); [|discriminate].
    inversion H; subst; left; reflexivity.
  - (* KEUnop *)
    destruct op; (try discriminate);
      (destruct (btype_volatile ty); [discriminate |]);
      (destruct (lower_expr cfg mem_vars e st) as [[[ka l1] s1]|]; [|discriminate]); cbn [vbind] in H;
      (destruct (clight_typeof ka); try (destruct vol; [discriminate |]));
      inversion H; subst; left; reflexivity.
  - (* KEBinop *)
    destruct (btype_volatile ty); [discriminate |].
    destruct (lower_expr cfg mem_vars e1 st) as [[[ka l1] s1]|]; [|discriminate]; cbn [vbind] in H.
    destruct (lower_expr cfg mem_vars e2 s1) as [[[kb l2] s2]|]; [|discriminate]; cbn [vbind] in H.
    destruct (check_binop_types op (clight_typeof ka) (clight_typeof kb) ty); [|discriminate].
    inversion H; subst; left; reflexivity.
  - (* KEField *)
    destruct (lower_lval_addr cfg mem_vars e st) as [[[[bp bt] l1] s1]|]; [|discriminate]; cbn [vbind] in H.
    destruct (resolve_field_addr (lc_composites cfg) bp bt fid ty) as [[ae ft']|] eqn:Hr; [|discriminate]; cbn [vbind] in H.
    apply resolve_field_addr_inv in Hr; destruct Hr as [-> [Hv _]].
    destruct ty; simpl in Hagg, Hv; (try discriminate); subst vol.
    inversion H; subst. right; left; exists ty, len; split; [reflexivity | apply retype_ptr_typeof].
Qed.

Lemma sem_unary_op_lower_type : forall cfg mem_vars a st ka loads st' op v1 v m,
  op <> BAbsfloat ->
  lower_expr cfg mem_vars a st = VOk (ka, loads, st') ->
  Cop.sem_unary_operation (to_clight_unop op) v1 (to_ctype (clight_typeof a)) m = Some v ->
  Cop.sem_unary_operation (to_clight_unop op) v1 (to_ctype (clight_typeof ka)) m = Some v.
Proof.
  intros cfg mem_vars a st ka loads st' op v1 v m Hna Hlo Hsem.
  destruct (lower_expr_type_rel _ _ _ _ _ _ _ Hlo) as [Heq | [[et [n [Ha Hka]]] | [cid [[Ha | Ha] Hka]]]];
    [rewrite Heq; exact Hsem | rewrite Ha in Hsem; rewrite Hka | rewrite Ha in Hsem | rewrite Ha in Hsem];
    destruct op; try contradiction;
    cbn [to_clight_unop to_ctype to_attr] in Hsem |- *;
    unfold Cop.sem_unary_operation, Cop.sem_notbool, Cop.bool_val, Cop.classify_bool,
      Cop.sem_notint, Cop.classify_notint, Cop.sem_neg, Cop.classify_neg,
      Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes in Hsem |- *;
    try discriminate; exact Hsem.
Qed.

Lemma sem_binarith_default_none : forall fi fl ff fs v1 t1 v2 t2 m,
  Cop.classify_binarith t1 t2 = Cop.bin_default ->
  Cop.sem_binarith fi fl ff fs v1 t1 v2 t2 m = None.
Proof.
  intros fi fl ff fs v1 t1 v2 t2 m Hc; unfold Cop.sem_binarith; rewrite Hc.
  destruct (Cop.sem_cast v1 t1 (Cop.binarith_type Cop.bin_default) m); [|reflexivity].
  destruct (Cop.sem_cast v2 t2 (Cop.binarith_type Cop.bin_default) m); reflexivity.
Qed.

Lemma classify_binarith_nonarith_l : forall t1 t2,
  match t1 with Ctypes.Tpointer _ _ | Ctypes.Tarray _ _ _ | Ctypes.Tstruct _ _ | Ctypes.Tunion _ _ => True | _ => False end ->
  Cop.classify_binarith t1 t2 = Cop.bin_default.
Proof. intros t1 t2 Ht; destruct t1; try contradiction; reflexivity. Qed.

Lemma classify_binarith_nonarith_r : forall t1 t2,
  match t2 with Ctypes.Tpointer _ _ | Ctypes.Tarray _ _ _ | Ctypes.Tstruct _ _ | Ctypes.Tunion _ _ => True | _ => False end ->
  Cop.classify_binarith t1 t2 = Cop.bin_default.
Proof.
  intros t1 t2 Ht; destruct t2; try contradiction.
  all: destruct t1 as [|sz sg a1|sg a1|fsz a1| | | | |]; try destruct sz; try destruct sg; try destruct fsz; reflexivity.
Qed.

Lemma classify_shift_nonint_l : forall t1 t2,
  match t1 with Ctypes.Tpointer _ _ | Ctypes.Tarray _ _ _ | Ctypes.Tstruct _ _ | Ctypes.Tunion _ _ => True | _ => False end ->
  Cop.classify_shift t1 t2 = Cop.shift_default.
Proof. intros t1 t2 Ht; destruct t1; try contradiction; reflexivity. Qed.

Lemma classify_shift_nonint_r : forall t1 t2,
  match t2 with Ctypes.Tpointer _ _ | Ctypes.Tarray _ _ _ | Ctypes.Tstruct _ _ | Ctypes.Tunion _ _ => True | _ => False end ->
  Cop.classify_shift t1 t2 = Cop.shift_default.
Proof.
  intros t1 t2 Ht; destruct t2; try contradiction.
  all: destruct t1 as [|sz sg a1|sg a1|fsz a1| | | | |]; try destruct sz; try destruct sg; reflexivity.
Qed.

Lemma sem_binary_op_array_ptr_l : forall ge op v1 et n v2 t2 m,
  Cop.sem_binary_operation ge op v1 (Ctypes.Tarray et n (to_attr false)) v2 t2 m =
  Cop.sem_binary_operation ge op v1 (Ctypes.Tpointer et (to_attr false)) v2 t2 m.
Proof.
  intros ge op v1 et n v2 t2 m.
  assert (Hca : Cop.classify_add (Ctypes.Tarray et n (to_attr false)) t2 =
                Cop.classify_add (Ctypes.Tpointer et (to_attr false)) t2) by reflexivity.
  assert (Hcs : Cop.classify_sub (Ctypes.Tarray et n (to_attr false)) t2 =
                Cop.classify_sub (Ctypes.Tpointer et (to_attr false)) t2) by reflexivity.
  assert (Hcc : Cop.classify_cmp (Ctypes.Tarray et n (to_attr false)) t2 =
                Cop.classify_cmp (Ctypes.Tpointer et (to_attr false)) t2) by reflexivity.
  destruct op;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
      Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
      Cop.sem_shl, Cop.sem_shr, Cop.sem_shift, Cop.sem_cmp.
  all: try now (rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_l; exact I); reflexivity).
  all: try now (rewrite !classify_binarith_nonarith_l by exact I; reflexivity).
  all: try now (rewrite !classify_shift_nonint_l by exact I; reflexivity).
  all: try now (rewrite Hca; destruct (Cop.classify_add (Ctypes.Tpointer et (to_attr false)) t2); (try reflexivity);
                rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_l; exact I); reflexivity).
  all: try now (rewrite Hcs; destruct (Cop.classify_sub (Ctypes.Tpointer et (to_attr false)) t2); (try reflexivity);
                rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_l; exact I); reflexivity).
  all: rewrite Hcc; destruct (Cop.classify_cmp (Ctypes.Tpointer et (to_attr false)) t2); (try reflexivity);
       rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_l; exact I); reflexivity.
Qed.

Lemma sem_binary_op_array_ptr_r : forall ge op v1 t1 v2 et n m,
  Cop.sem_binary_operation ge op v1 t1 v2 (Ctypes.Tarray et n (to_attr false)) m =
  Cop.sem_binary_operation ge op v1 t1 v2 (Ctypes.Tpointer et (to_attr false)) m.
Proof.
  intros ge op v1 t1 v2 et n m.
  assert (Hca : Cop.classify_add t1 (Ctypes.Tarray et n (to_attr false)) =
                Cop.classify_add t1 (Ctypes.Tpointer et (to_attr false)))
    by (unfold Cop.classify_add; destruct (Ctypes.typeconv t1); reflexivity).
  assert (Hcs : Cop.classify_sub t1 (Ctypes.Tarray et n (to_attr false)) =
                Cop.classify_sub t1 (Ctypes.Tpointer et (to_attr false)))
    by (unfold Cop.classify_sub; destruct (Ctypes.typeconv t1); reflexivity).
  assert (Hcc : Cop.classify_cmp t1 (Ctypes.Tarray et n (to_attr false)) =
                Cop.classify_cmp t1 (Ctypes.Tpointer et (to_attr false)))
    by (unfold Cop.classify_cmp; destruct (Ctypes.typeconv t1); reflexivity).
  destruct op;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
      Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
      Cop.sem_shl, Cop.sem_shr, Cop.sem_shift, Cop.sem_cmp.
  all: try now (rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_r; exact I); reflexivity).
  all: try now (rewrite !classify_binarith_nonarith_r by exact I; reflexivity).
  all: try now (rewrite !classify_shift_nonint_r by exact I; reflexivity).
  all: try now (rewrite Hca; destruct (Cop.classify_add t1 (Ctypes.Tpointer et (to_attr false))); (try reflexivity);
                rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_r; exact I); reflexivity).
  all: try now (rewrite Hcs; destruct (Cop.classify_sub t1 (Ctypes.Tpointer et (to_attr false))); (try reflexivity);
                rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_r; exact I); reflexivity).
  all: rewrite Hcc; destruct (Cop.classify_cmp t1 (Ctypes.Tpointer et (to_attr false))); (try reflexivity);
       rewrite !sem_binarith_default_none by (apply classify_binarith_nonarith_r; exact I); reflexivity.
Qed.

Lemma sem_binary_op_struct_union_l_none : forall ge op v1 cid att v2 t2 m,
  Cop.sem_binary_operation ge op v1 (Ctypes.Tstruct cid att) v2 t2 m = None /\
  Cop.sem_binary_operation ge op v1 (Ctypes.Tunion cid att) v2 t2 m = None.
Proof.
  intros ge op v1 cid att v2 t2 m.
  split; destruct op;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
      Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
      Cop.sem_shl, Cop.sem_shr, Cop.sem_shift, Cop.sem_cmp.
  all: try now (rewrite classify_shift_nonint_l by exact I; reflexivity).
  all: try now (rewrite classify_binarith_nonarith_l by exact I; reflexivity).
  all: try replace (Cop.classify_add _ t2) with Cop.add_default by reflexivity.
  all: try replace (Cop.classify_sub _ t2) with Cop.sub_default by reflexivity.
  all: try replace (Cop.classify_cmp _ t2) with Cop.cmp_default by reflexivity.
  all: apply sem_binarith_default_none; apply classify_binarith_nonarith_l; exact I.
Qed.

Lemma sem_binary_op_struct_union_r_none : forall ge op v1 t1 v2 cid att m,
  Cop.sem_binary_operation ge op v1 t1 v2 (Ctypes.Tstruct cid att) m = None /\
  Cop.sem_binary_operation ge op v1 t1 v2 (Ctypes.Tunion cid att) m = None.
Proof.
  intros ge op v1 t1 v2 cid att m.
  split; destruct op;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul,
      Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
      Cop.sem_shl, Cop.sem_shr, Cop.sem_shift, Cop.sem_cmp.
  all: try now (rewrite classify_shift_nonint_r by exact I; reflexivity).
  all: try now (rewrite classify_binarith_nonarith_r by exact I; reflexivity).
  all: try replace (Cop.classify_add t1 _) with Cop.add_default by (unfold Cop.classify_add; destruct (Ctypes.typeconv t1); reflexivity).
  all: try replace (Cop.classify_sub t1 _) with Cop.sub_default by (unfold Cop.classify_sub; destruct (Ctypes.typeconv t1); reflexivity).
  all: try replace (Cop.classify_cmp t1 _) with Cop.cmp_default by (unfold Cop.classify_cmp; destruct (Ctypes.typeconv t1); reflexivity).
  all: apply sem_binarith_default_none; apply classify_binarith_nonarith_r; exact I.
Qed.

Lemma sem_binary_op_lower_type : forall cfg mem_vars ge a b st0 st1 st2 ka kb l1 l2 op v1 v2 v m,
  lower_expr cfg mem_vars a st0 = VOk (ka, l1, st1) ->
  lower_expr cfg mem_vars b st1 = VOk (kb, l2, st2) ->
  Cop.sem_binary_operation ge op v1 (to_ctype (clight_typeof a)) v2 (to_ctype (clight_typeof b)) m = Some v ->
  Cop.sem_binary_operation ge op v1 (to_ctype (clight_typeof ka)) v2 (to_ctype (clight_typeof kb)) m = Some v.
Proof.
  intros cfg mem_vars ge a b st0 st1 st2 ka kb l1 l2 op v1 v2 v m Ha Hb Hsem.
  assert (Hstep1 : Cop.sem_binary_operation ge op v1 (to_ctype (clight_typeof ka)) v2 (to_ctype (clight_typeof b)) m = Some v).
  { destruct (lower_expr_type_rel _ _ _ _ _ _ _ Ha) as [Heq | [[et [n [Hta Htk]]] | [cid [[Hta | Hta] _]]]].
    - rewrite Heq; exact Hsem.
    - rewrite Hta in Hsem; rewrite Htk; simpl in Hsem |- *.
      rewrite <- (sem_binary_op_array_ptr_l ge op v1 (to_ctype et) n v2 (to_ctype (clight_typeof b)) m); exact Hsem.
    - rewrite Hta in Hsem; simpl in Hsem.
      rewrite (proj1 (sem_binary_op_struct_union_l_none ge op v1 (pos_of_z cid) (to_attr false) v2 _ m)) in Hsem; discriminate.
    - rewrite Hta in Hsem; simpl in Hsem.
      rewrite (proj2 (sem_binary_op_struct_union_l_none ge op v1 (pos_of_z cid) (to_attr false) v2 _ m)) in Hsem; discriminate. }
  destruct (lower_expr_type_rel _ _ _ _ _ _ _ Hb) as [Heq | [[et [n [Htb Htk]]] | [cid [[Htb | Htb] _]]]].
  - rewrite Heq; exact Hstep1.
  - rewrite Htb in Hstep1; rewrite Htk; simpl in Hstep1 |- *.
    rewrite <- (sem_binary_op_array_ptr_r ge op v1 (to_ctype (clight_typeof ka)) v2 (to_ctype et) n m); exact Hstep1.
  - rewrite Htb in Hstep1; simpl in Hstep1.
    rewrite (proj1 (sem_binary_op_struct_union_r_none ge op v1 _ v2 (pos_of_z cid) (to_attr false) m)) in Hstep1; discriminate.
  - rewrite Htb in Hstep1; simpl in Hstep1.
    rewrite (proj2 (sem_binary_op_struct_union_r_none ge op v1 _ v2 (pos_of_z cid) (to_attr false) m)) in Hstep1; discriminate.
Qed.

Lemma sem_cast_lower_type : forall cfg mem_vars a st ka loads st' ty v1 v m,
  is_agg_btype ty = false ->
  lower_expr cfg mem_vars a st = VOk (ka, loads, st') ->
  Cop.sem_cast v1 (to_ctype (clight_typeof a)) (to_ctype ty) m = Some v ->
  Cop.sem_cast v1 (to_ctype (clight_typeof ka)) (to_ctype ty) m = Some v.
Proof.
  intros cfg mem_vars a st ka loads st' ty v1 v m Hna Hlo Hsc.
  destruct (lower_expr_type_rel _ _ _ _ _ _ _ Hlo) as [Heq | [[et [n [Ha Hka]]] | [cid [[Ha | Ha] Hka]]]];
    [rewrite Heq; exact Hsc | rewrite Ha in Hsc; rewrite Hka | rewrite Ha in Hsc; rewrite Hka | rewrite Ha in Hsc; rewrite Hka];
    destruct ty; simpl in Hna, Hsc |- *; try discriminate;
    unfold Cop.sem_cast, Cop.classify_cast in Hsc |- *; try discriminate; exact Hsc.
Qed.

(* ========================================================================= *)
(* 4. Core soundness of lower_lval_addr and lower_expr                       *)
(* ========================================================================= *)

Lemma emit_loads_single_step : forall fe ge e f start_pc dst ptr_e elem_ty st_em after_pc st_em' le_cfg m b ofs v,
  emit_loads start_pc [(dst, ptr_e, elem_ty)] st_em = (after_pc, st_em') ->
  cfg_nodes_subset (ls_nodes st_em') (cg_nodes f) ->
  val_is_defined_for_btype elem_ty v ->
  Clight.eval_expr ge e le_cfg m (to_clight_expr ptr_e) (Vptr b ofs) ->
  Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some v ->
  cfg_step fe ge e f (start_pc, le_cfg, m) (after_pc, Maps.PTree.set (pos_of_z dst) v le_cfg, m).
Proof.
  intros fe ge e f start_pc dst ptr_e elem_ty st_em after_pc st_em' le_cfg m b ofs v
    Hem Hsub Hdef Hptr Hload.
  cbn [emit_loads] in Hem.
  destruct (alloc_pc st_em) as [nxt st1] eqn:Ea.
  inversion Hem; subst; clear Hem.
  eapply CStep_load.
  - apply Hsub. left; reflexivity.
  - exact Hptr.
  - exact Hload.
  - exact Hdef.
Qed.

Lemma lval_eval_expr_to_lvalue : forall cfg mem_vars base st0 base_ptr base_ty loads st1 ge e le m v,
  lower_lval_addr cfg mem_vars base st0 = VOk (base_ptr, base_ty, loads, st1) ->
  Clight.eval_expr ge e le m (to_clight_expr base) v ->
  exists b0 ofs0 bf0,
    Clight.eval_lvalue ge e le m (to_clight_expr base) b0 ofs0 bf0 /\
    Clight.deref_loc (to_ctype (clight_typeof base)) m b0 ofs0 bf0 v.
Proof.
  intros cfg mem_vars base st0 base_ptr base_ty loads st1 ge e le m v Hlv Hev.
  destruct base; cbn [lower_lval_addr] in Hlv; try discriminate.
  all: inversion Hev; subst;
    exists loc, ofs, bf; split; [assumption | rewrite to_clight_expr_typeof in *; assumption].
Qed.

Lemma max_id_expr_nonneg : forall e, 0 <= max_id_expr e.
Proof. induction e; simpl; lia. Qed.

Local Ltac split5 := split; [| split; [| split; [| split]]].

Lemma lower_expr_lval_sound : forall fe ge e f cfg mem_vars max_id ex,
  machdep_ok_lp64 (lc_machdep cfg) ->
  check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
  max_id_expr ex <= max_id ->
  (forall st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v,
     2 * max_id + 2 <= ls_next_tmp st0 ->
     lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
     expr_loads_defined ge e le_cl m mem_vars ex ->
     lower_expr cfg mem_vars ex st0 = VOk (ke, loads, st1) ->
     emit_loads start_pc loads st_em = (after_pc, st_em') ->
     cfg_nodes_subset (ls_nodes st_em') (cg_nodes f) ->
     Clight.eval_expr ge e le_cl m (to_clight_expr ex) v ->
     exists le_cfg',
       cfg_reachable fe ge e f (start_pc, le_cfg, m) (after_pc, le_cfg', m) /\
       cfg_env_agree_below (ls_next_tmp st0) le_cfg le_cfg' /\
       lower_env_rel ge e mem_vars max_id le_cl le_cfg' m /\
       cfg_expr_pure (ls_next_tmp st1) ke /\
       Clight.eval_expr ge e le_cfg' m (to_clight_expr ke) v) /\
  (forall st0 addr_e ty loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m b ofs bf,
     2 * max_id + 2 <= ls_next_tmp st0 ->
     lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
     lval_loads_defined ge e le_cl m mem_vars ex ->
     lower_lval_addr cfg mem_vars ex st0 = VOk (addr_e, ty, loads, st1) ->
     emit_loads start_pc loads st_em = (after_pc, st_em') ->
     cfg_nodes_subset (ls_nodes st_em') (cg_nodes f) ->
     Clight.eval_lvalue ge e le_cl m (to_clight_expr ex) b ofs bf ->
     bf = Ctypes.Full /\
     exists le_cfg',
       cfg_reachable fe ge e f (start_pc, le_cfg, m) (after_pc, le_cfg', m) /\
       cfg_env_agree_below (ls_next_tmp st0) le_cfg le_cfg' /\
       lower_env_rel ge e mem_vars max_id le_cl le_cfg' m /\
       cfg_expr_pure (ls_next_tmp st1) addr_e /\
       Clight.eval_expr ge e le_cfg' m (to_clight_expr addr_e) (Vptr b ofs)).
Proof.
  intros fe ge e f cfg mem_vars max_id ex Hmd Hce.
  induction ex; intros Hmax; split.
  - (* KEConstInt expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m val0 Htmp Hrel Hdef Hlo Hem Hsub Hev;
    cbn [lower_expr] in Hlo; destruct ty; (try discriminate); destruct vol; [discriminate |];
    inversion Hlo; subst; clear Hlo; cbn [emit_loads] in Hem; inversion Hem; subst;
    inversion Hev; subst; [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end];
    exists le_cfg; split5; [apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel | exact I | constructor].
  - intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEConstLong expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m val0 Htmp Hrel Hdef Hlo Hem Hsub Hev;
    cbn [lower_expr] in Hlo; destruct ty; (try discriminate); destruct vol; [discriminate |];
    inversion Hlo; subst; clear Hlo; cbn [emit_loads] in Hem; inversion Hem; subst;
    inversion Hev; subst; [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end];
    exists le_cfg; split5; [apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel | exact I | constructor].
  - intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEConstFloat32 expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v Htmp Hrel Hdef Hlo Hem Hsub Hev;
    cbn [lower_expr] in Hlo; destruct ty; (try discriminate); destruct fsz, vol; try discriminate;
    inversion Hlo; subst; clear Hlo; cbn [emit_loads] in Hem; inversion Hem; subst;
    inversion Hev; subst; [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end];
    exists le_cfg; split5; [apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel | exact I | constructor].
  - intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEConstFloat64 expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v Htmp Hrel Hdef Hlo Hem Hsub Hev;
    cbn [lower_expr] in Hlo; destruct ty; (try discriminate); destruct fsz, vol; try discriminate;
    inversion Hlo; subst; clear Hlo; cbn [emit_loads] in Hem; inversion Hem; subst;
    inversion Hev; subst; [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end];
    exists le_cfg; split5; [apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel | exact I | constructor].
  - intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEVar expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax.
    cbn [lower_expr] in Hlo.
    destruct (Z.gtb id 0) eqn:Hid; cbn [negb] in Hlo; [|discriminate].
    apply Z.gtb_lt in Hid.
    destruct (btype_volatile ty) eqn:Hvol; [discriminate |].
    cbn [to_clight_expr] in Hev. inversion Hev; subst.
    match goal with
    | Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _,
      Hdl : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        rename Hlv into Hvar_lv; rename Hdl into Hvar_dl
    end.
    cbn [Clight.typeof] in Hvar_dl.
    destruct Hrel as [Ht [Hnm [Hml [Hmg Hng]]]].
    assert (Hrel' : lower_env_rel ge e mem_vars max_id le_cl le_cfg m)
      by (unfold lower_env_rel; repeat split; assumption).
    assert (Hvid_bounds : 0 < id <= max_id) by lia.
    assert (Hvar_ptr : is_mem_var mem_vars id = true ->
                       Maps.PTree.get (pos_of_z (var_cfg_id id)) le_cfg = Some (Vptr loc Ptrofs.zero) /\
                       ofs = Ptrofs.zero /\ bf = Ctypes.Full).
    { intro Hmv. inversion Hvar_lv; subst.
      - split; [eapply Hml; eassumption | split; reflexivity].
      - split; [eapply Hmg; eassumption | split; reflexivity]. }
    assert (Hvar_ld : is_supported_mem_btype ty = true -> bf = Ctypes.Full ->
                      Mem.load (chunk_of_btype ty) m loc (Ptrofs.unsigned ofs) = Some v)
      by (intros Hs ->; apply (deref_loc_supported_load ty m loc ofs v Hs Hvar_dl)).
    assert (Hvar_nm : is_mem_var mem_vars id = false -> is_supported_mem_btype ty = true ->
                      Maps.PTree.get (pos_of_z (var_cfg_id id)) le_cfg = Some v).
    { intros Hmv0 Hs. inversion Hvar_lv; subst;
        [| exfalso; pose proof (Hng id Hvid_bounds Hmv0 ltac:(assumption)); congruence].
      pose proof (Hvar_ld Hs eq_refl) as Hld.
      change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hld.
      eapply Hnm; [exact Hvid_bounds | exact Hmv0 | exact Hs | eassumption | exact Hld]. }
    destruct (is_mem_var mem_vars id) eqn:Hmv.
    + (* KEVar mem *)
      destruct (Hvar_ptr eq_refl) as [Hpt [Hofs Hbf]]; subst ofs bf.
      destruct ty; simpl in Hvol; (try subst vol); rewrite ?Hmv in Hlo;
        cbn [is_supported_mem_btype] in Hlo; cbn iota in Hlo; try discriminate.
      all: try now (destruct (alloc_tmp st0) as [t st1'] eqn:Ea;
                    apply alloc_tmp_mono in Ea; destruct Ea as [Ht_eq [Hnt_eq _]];
                    inversion Hlo; subst ke loads st1; clear Hlo;
                    specialize (Hvar_ld eq_refl eq_refl);
                    set (le_cfg' := Maps.PTree.set (pos_of_z t) v le_cfg);
                    exists le_cfg'; split5;
                      [ eapply CReach_step; [apply CReach_refl |];
                        eapply emit_loads_single_step;
                          [exact Hem | exact Hsub | eapply Hdef; [exact Hmv | reflexivity | exact Hvar_lv | change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hvar_ld; exact Hvar_ld] | apply Clight.eval_Etempvar; exact Hpt | exact Hvar_ld]
                      | apply cfg_env_agree_below_set; lia
                      | eapply lower_env_rel_agree_below; [exact Htmp | apply cfg_env_agree_below_set; lia | exact Hrel']
                      | simpl; lia
                      | apply Clight.eval_Etempvar; unfold le_cfg'; apply Maps.PTree.gss ]).
      all: inversion Hlo; subst ke loads st1; clear Hlo; cbn [emit_loads] in Hem; inversion Hem; subst;
           inversion Hvar_dl; subst; cbn [to_ctype Ctypes.access_mode] in *; (try discriminate);
           exists le_cfg; split5;
             [ apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel'
             | cbn [cfg_expr_pure]; unfold var_cfg_id; lia | apply Clight.eval_Etempvar; exact Hpt ].
    + (* KEVar non-mem *)
      destruct ty; simpl in Hvol; (try subst vol); rewrite ?Hmv in Hlo;
        cbn [is_supported_mem_btype] in Hlo; cbn iota in Hlo; try discriminate.
      all: inversion Hlo; subst ke loads st1; clear Hlo; cbn [emit_loads] in Hem; inversion Hem; subst;
           exists le_cfg; split5;
             [ apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel'
             | cbn [cfg_expr_pure]; unfold var_cfg_id; lia
             | apply Clight.eval_Etempvar; apply Hvar_nm; reflexivity ].
  - (* KEVar lval *)
    intros st0 addr_e ty' loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m b ofs bf
      Htmp Hrel Hdef Hlo Hem Hsub Hlv.
    cbn [max_id_expr] in Hmax. cbn [lower_lval_addr] in Hlo.
    destruct (Z.gtb id 0 && negb (btype_volatile ty) && is_mem_var mem_vars id) eqn:Ec; [|discriminate].
    apply andb_true_iff in Ec; destruct Ec as [Ec Hmv].
    apply andb_true_iff in Ec; destruct Ec as [Hid _]. apply Z.gtb_lt in Hid.
    inversion Hlo; subst; clear Hlo. cbn [emit_loads] in Hem; inversion Hem; subst.
    destruct Hrel as [Ht [Hnm [Hml [Hmg Hng]]]].
    assert (Hrel' : lower_env_rel ge e mem_vars max_id le_cl le_cfg m)
      by (unfold lower_env_rel; repeat split; assumption).
    inversion Hlv; subst; (split; [reflexivity |]); exists le_cfg; split5;
      try apply CReach_refl; try apply cfg_env_agree_below_refl; try exact Hrel';
      try (simpl; unfold var_cfg_id; lia).
    + apply Clight.eval_Etempvar; eapply Hml; [lia | exact Hmv | eassumption].
    + apply Clight.eval_Etempvar; eapply Hmg; [lia | exact Hmv | eassumption | eassumption].
  - (* KETemp expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax. cbn [lower_expr] in Hlo.
    destruct (Z.gtb tid 0 && negb (btype_volatile ty)) eqn:Ec; [|discriminate].
    apply andb_true_iff in Ec; destruct Ec as [Htid _]; apply Z.gtb_lt in Htid.
    inversion Hlo; subst; clear Hlo. cbn [emit_loads] in Hem; inversion Hem; subst.
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    destruct Hrel as [Ht Hrest].
    assert (Hrel' : lower_env_rel ge e mem_vars max_id le_cl le_cfg m) by (split; assumption).
    exists le_cfg; split5; [apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel' | |].
    + simpl; unfold tmp_cfg_id; lia.
    + constructor. rewrite <- (Ht tid ltac:(lia)). assumption.
  - (* KETemp lval *)
    intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEDeref expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax.
    cbn [lower_expr] in Hlo.
    destruct (is_supported_mem_btype ty) eqn:Hsup; [|discriminate].
    destruct (lower_expr cfg mem_vars ex st0) as [[[kptr loads1] st1']|] eqn:El1; [|discriminate]; cbn [vbind] in Hlo.
    destruct (clight_typeof kptr) eqn:Ek; (try discriminate); destruct vol; [discriminate |].
    destruct (alloc_tmp st1') as [t st2] eqn:Ea.
    apply alloc_tmp_mono in Ea; destruct Ea as [Ht_eq [Hnt_eq _]].
    inversion Hlo; subst ke loads st1; clear Hlo.
    rewrite emit_loads_app in Hem.
    destruct (emit_loads start_pc loads1 st_em) as [mid_pc st_mid] eqn:Hem1.
    pose proof (emit_loads_mono mid_pc [(t, kptr, ty)] st_mid after_pc st_em' Hem) as Hext_m.
    pose proof (ls_extends_nodes_subset st_mid st_em' (cg_nodes f) Hext_m Hsub) as Hsub1.
    cbn [to_clight_expr] in Hev. inversion Hev; subst.
    match goal with
    | Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _,
      Hdl : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        inversion Hlv; subst; cbn [Clight.typeof] in Hdl; rename Hdl into Hder_dl
    end.
    pose proof (deref_loc_supported_load ty m loc ofs v Hsup Hder_dl) as Hld.
    destruct (IHex Hmax) as [IHe _].
    destruct Hdef as [Hdef1 Hdef2].
    destruct (IHe st0 kptr loads1 st1' start_pc st_em mid_pc st_mid le_cl le_cfg m (Vptr loc ofs)
                Htmp Hrel Hdef1 El1 Hem1 Hsub1 ltac:(assumption))
      as [le_cfg1 [Hr1 [Hag1 [Hrel1 [Hp1 Hev1]]]]].
    pose proof (lower_expr_mono _ _ _ _ _ _ _ El1) as [_ [Hnt01 _]].
    pose proof (max_id_expr_nonneg ex) as Hmax0.
    set (le_cfg2 := Maps.PTree.set (pos_of_z (ls_next_tmp st1')) v le_cfg1).
    exists le_cfg2; split5.
    + eapply CReach_step; [exact Hr1 |].
      eapply emit_loads_single_step; [exact Hem | exact Hsub | eapply Hdef2; [exact Hsup | eassumption | exact Hld] | exact Hev1 | exact Hld].
    + eapply cfg_env_agree_below_trans; [exact Hag1 | apply cfg_env_agree_below_set; lia].
    + eapply lower_env_rel_agree_below with (bound := ls_next_tmp st1');
        [lia | apply cfg_env_agree_below_set; lia | exact Hrel1].
    + simpl; lia.
    + apply Clight.eval_Etempvar; unfold le_cfg2; apply Maps.PTree.gss.
  - (* KEDeref lval *)
    intros st0 addr_e ty' loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m b ofs bf
      Htmp Hrel Hdef Hlo Hem Hsub Hlv.
    cbn [max_id_expr] in Hmax.
    cbn [lower_lval_addr] in Hlo.
    destruct (btype_volatile ty); [discriminate |].
    destruct (lower_expr cfg mem_vars ex st0) as [[[kptr loads1] st1']|] eqn:El1; [|discriminate]; cbn [vbind] in Hlo.
    destruct (clight_typeof kptr) eqn:Ek; (try discriminate); destruct vol; [discriminate |].
    inversion Hlo; subst; clear Hlo.
    inversion Hlv; subst.
    split; [reflexivity |].
    destruct (IHex Hmax) as [IHe _].
    destruct (IHe st0 kptr loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m (Vptr b ofs)
                Htmp Hrel Hdef El1 Hem Hsub ltac:(assumption))
      as [le_cfg' [Hr [Hag [Hrel' [Hp Hev]]]]].
    exists le_cfg'; split5; [exact Hr | exact Hag | exact Hrel' | |].
    + apply retype_ptr_pure; exact Hp.
    + eapply retype_ptr_eval_sound; [exact Ek | exact I | exact Hev].
  - (* KEAddrof expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax.
    cbn [lower_expr] in Hlo.
    destruct ty; (try discriminate); destruct vol; [discriminate |].
    destruct (lower_lval_addr cfg mem_vars ex st0) as [[[[addr_e ty0] loads1] st1']|] eqn:Elv;
      [|discriminate]; cbn [vbind] in Hlo.
    inversion Hlo; subst; clear Hlo.
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    pose proof (lower_lval_addr_typeof _ _ _ _ _ _ _ _ Elv) as [_ [_ [et0 Hta]]].
    destruct (IHex Hmax) as [_ IHlv].
    destruct (IHlv st0 addr_e ty0 loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m loc ofs Ctypes.Full
                Htmp Hrel Hdef Elv Hem Hsub ltac:(assumption))
      as [_ [le_cfg' [Hr [Hag [Hrel' [Hp Hev']]]]]].
    exists le_cfg'; split5; [exact Hr | exact Hag | exact Hrel' | |].
    + apply retype_ptr_pure; exact Hp.
    + eapply retype_ptr_eval_sound; [exact Hta | exact I | exact Hev'].
  - (* KEAddrof lval *)
    intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEUnop expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax.
    cbn [lower_expr] in Hlo.
    assert (Hop_na : op <> BAbsfloat) by (destruct op; try discriminate; intro Hc; discriminate).
    destruct op; (try discriminate);
      (destruct (btype_volatile ty); [discriminate |]);
      (destruct (lower_expr cfg mem_vars ex st0) as [[[ka loads1] st1']|] eqn:El1; [|discriminate]);
      cbn [vbind] in Hlo;
      (destruct (clight_typeof ka); try (destruct vol; [discriminate |]));
      inversion Hlo; subst; clear Hlo;
      inversion Hev; subst;
      (try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end));
      destruct (IHex Hmax) as [IHe _];
      match goal with
      | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ex) ?v1,
        Hsem : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
          rewrite to_clight_expr_typeof in Hsem;
          destruct (IHe st0 ka loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v1
                      Htmp Hrel Hdef El1 Hem Hsub Hev1)
            as [le_cfg' [Hr [Hag [Hrel' [Hp Hev']]]]];
          exists le_cfg'; split5; [exact Hr | exact Hag | exact Hrel' | exact Hp |];
          eapply Clight.eval_Eunop;
            [ exact Hev'
            | rewrite to_clight_expr_typeof; eapply sem_unary_op_lower_type; [exact Hop_na | exact El1 | exact Hsem] ]
      end.
  - (* KEUnop lval *)
    intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEBinop expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax.
    cbn [lower_expr] in Hlo.
    destruct (btype_volatile ty); [discriminate |].
    destruct (lower_expr cfg mem_vars ex1 st0) as [[[ka loads1] st1']|] eqn:El1; [|discriminate]; cbn [vbind] in Hlo.
    destruct (lower_expr cfg mem_vars ex2 st1') as [[[kb loads2] st2']|] eqn:El2; [|discriminate]; cbn [vbind] in Hlo.
    destruct (check_binop_types op (clight_typeof ka) (clight_typeof kb) ty); [|discriminate].
    inversion Hlo; subst; clear Hlo.
    rewrite emit_loads_app in Hem.
    destruct (emit_loads start_pc loads1 st_em) as [mid_pc st_mid] eqn:Hem1.
    pose proof (emit_loads_mono mid_pc loads2 st_mid after_pc st_em' Hem) as Hext_m.
    pose proof (ls_extends_nodes_subset st_mid st_em' (cg_nodes f) Hext_m Hsub) as Hsub1.
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    match goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ex1) ?v1,
      Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr ex2) ?v2,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        rewrite !to_clight_expr_typeof in Hsem;
        destruct (IHex1 ltac:(lia)) as [IH1 _];
        destruct (IHex2 ltac:(lia)) as [IH2 _];
        destruct Hdef as [Hdef1 Hdef2];
        destruct (IH1 st0 ka loads1 st1' start_pc st_em mid_pc st_mid le_cl le_cfg m v1
                    Htmp Hrel Hdef1 El1 Hem1 Hsub1 Hev1)
          as [le_cfg1 [Hr1 [Hag1 [Hrel1 [Hp1 Hev1']]]]];
        pose proof (lower_expr_mono _ _ _ _ _ _ _ El1) as [_ [Hnt01 _]];
        pose proof (lower_expr_mono _ _ _ _ _ _ _ El2) as [_ [Hnt12 _]];
        destruct (IH2 st1' kb loads2 st1 mid_pc st_mid after_pc st_em' le_cl le_cfg1 m v2
                    ltac:(lia) Hrel1 Hdef2 El2 Hem Hsub Hev2)
          as [le_cfg2 [Hr2 [Hag2 [Hrel2 [Hp2 Hev2']]]]];
        exists le_cfg2; split5;
          [ eapply cfg_reachable_trans; [exact Hr1 | exact Hr2]
          | eapply cfg_env_agree_below_trans;
              [exact Hag1 | eapply cfg_env_agree_below_mono; [exact Hnt01 | exact Hag2]]
          | exact Hrel2
          | simpl; split; [eapply cfg_expr_pure_mono; [exact Hnt12 | exact Hp1] | exact Hp2]
          | eapply Clight.eval_Ebinop;
              [ eapply cfg_expr_pure_eval_agree; [exact Hp1 | exact Hag2 | exact Hev1']
              | exact Hev2'
              | rewrite !to_clight_expr_typeof; eapply sem_binary_op_lower_type; [exact El1 | exact El2 | exact Hsem] ] ]
    end.
  - (* KEBinop lval *)
    intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KECast expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax.
    cbn [lower_expr] in Hlo.
    destruct (btype_volatile ty) eqn:Hvol; [discriminate |].
    destruct (is_agg_btype ty) eqn:Hna_ty; [discriminate |].
    destruct (lower_expr cfg mem_vars ex st0) as [[[ka loads1] st1']|] eqn:El1; [|discriminate]; cbn [vbind] in Hlo.
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    match goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ex) ?v1,
      Hsc : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        rename Hev1 into Hcast_ev1; rename Hsc into Hcast_sc
    end.
    rewrite to_clight_expr_typeof in Hcast_sc.
    pose proof (sem_cast_lower_type _ _ _ _ _ _ _ _ _ _ _ Hna_ty El1 Hcast_sc) as Hsc'.
    destruct (IHex Hmax) as [IHe _].
    pose proof (lower_expr_typeof _ _ _ _ _ _ _ El1) as [Hvol_ka _].
    destruct (clight_typeof ka) eqn:Ek; simpl in Hvol_ka; (try subst vol); cbn iota beta zeta in Hlo.
    all: try now (destruct (btype_eqb _ ty && is_idempotent_cast_btype ty) eqn:Eid; cbn iota in Hlo;
                  inversion Hlo; subst; clear Hlo;
                  destruct (IHe _ _ _ _ _ _ _ _ _ _ _ _ Htmp Hrel Hdef El1 Hem Hsub Hcast_ev1)
                    as [le_cfg' [Hr [Hag [Hrel' [Hp Hev']]]]];
                  (exists le_cfg'; split5; [exact Hr | exact Hag | exact Hrel' | exact Hp |]);
                  [ apply andb_true_iff in Eid; destruct Eid as [Heq Hid];
                    apply btype_eqb_eq in Heq; subst ty;
                    apply (sem_cast_idempotent _ _ _ _ Hid) in Hsc'; subst v; exact Hev'
                  | eapply Clight.eval_Ecast; [exact Hev' | rewrite to_clight_expr_typeof, Ek; exact Hsc'] ]).
    (* BTpointer _ false case *)
    destruct ty; simpl in Hvol; (try subst vol); cbn iota in Hlo; inversion Hlo; subst; clear Hlo.
    all: destruct (IHe _ _ _ _ _ _ _ _ _ _ _ _ Htmp Hrel Hdef El1 Hem Hsub Hcast_ev1)
           as [le_cfg' [Hr [Hag [Hrel' [Hp Hev']]]]];
         exists le_cfg'; split5; [exact Hr | exact Hag | exact Hrel' | |].
    all: try now exact Hp.
    all: try now (eapply Clight.eval_Ecast; [exact Hev' | rewrite to_clight_expr_typeof, Ek; exact Hsc']).
    all: try now (apply retype_ptr_pure; exact Hp).
    cbn [to_ctype to_attr] in Hsc'.
    unfold Cop.sem_cast, Cop.classify_cast in Hsc'; change Archi.ptr64 with true in Hsc'.
    destruct v1; try discriminate.
    all: injection Hsc' as <-; eapply retype_ptr_eval_sound; [exact Ek | exact I | exact Hev'].
  - (* KECast lval *)
    intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEField expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [max_id_expr] in Hmax.
    cbn [lower_expr] in Hlo.
    destruct (lower_lval_addr cfg mem_vars ex st0) as [[[[base_ptr base_ty] loads1] st1']|] eqn:Elv;
      [|discriminate]; cbn [vbind] in Hlo.
    destruct (resolve_field_addr (lc_composites cfg) base_ptr base_ty fid ty) as [[addr_e fty']|] eqn:Hres;
      [|discriminate]; cbn [vbind] in Hlo.
    pose proof (resolve_field_addr_inv _ _ _ _ _ _ _ Hres) as [Hfty_eq [Hvol_f [et_a Hta]]]; subst fty'.
    pose proof (lower_lval_addr_typeof _ _ _ _ _ _ _ _ Elv) as [Hbt_eq [_ [et0 Hbp]]].
    assert (Hcid : exists cid, base_ty = BTstruct cid false).
    { unfold resolve_field_addr in Hres; destruct base_ty; (try discriminate); destruct vol; [discriminate | exists cid; reflexivity]. }
    destruct Hcid as [cid Hbase_ty]; subst base_ty.
    cbn [to_clight_expr] in Hev. inversion Hev; subst.
    match goal with
    | Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _,
      Hdl : Clight.deref_loc _ _ _ _ _ _ |- _ =>
        rename Hlv into Hf_lv; rename Hdl into Hf_dl
    end.
    cbn [Clight.typeof] in Hf_dl.
    assert (Hf_ld : is_supported_mem_btype ty = true -> bf = Ctypes.Full ->
                    Mem.load (chunk_of_btype ty) m loc (Ptrofs.unsigned ofs) = Some v)
      by (intros Hs ->; apply (deref_loc_supported_load ty m loc ofs v Hs Hf_dl)).
    inversion Hf_lv; subst;
      try now (rewrite to_clight_expr_typeof, Hbase_ty in *; discriminate).
    rewrite to_clight_expr_typeof, Hbase_ty in *; cbn [to_ctype] in *.
    match goal with H : Ctypes.Tstruct _ _ = Ctypes.Tstruct _ _ |- _ => injection H as Hid_eq _; subst id end.
    match goal with
    | Hev_b : Clight.eval_expr _ _ _ _ (to_clight_expr ex) (Vptr loc _),
      Hco : Maps.PTree.get (pos_of_z cid) (Clight.genv_cenv ge) = Some _,
      Hfo : Ctypes.field_offset (Clight.genv_cenv ge) (pos_of_z fid) (Ctypes.co_members _) = Errors.OK (_, _) |- _ =>
        rename Hev_b into Hf_evb; rename Hco into Hf_co; rename Hfo into Hf_fo
    end.
    destruct (lval_eval_expr_to_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ Elv Hf_evb)
      as [b0 [ofs0' [bf0 [Hblv Hbdl]]]].
    destruct (IHex Hmax) as [_ IHlv].
    destruct Hdef as [Hdef1 Hdef2].
    destruct ty; simpl in Hvol_f; (try subst vol); cbn [is_supported_mem_btype] in Hlo; cbn iota in Hlo;
      try discriminate.
    all: try now (destruct (alloc_tmp st1') as [t st2] eqn:Ea; apply alloc_tmp_mono in Ea; destruct Ea as [Ht_eq [Hnt_eq _]];
                  inversion Hlo; subst ke loads st1; clear Hlo;
                  rewrite emit_loads_app in Hem;
                  destruct (emit_loads start_pc loads1 st_em) as [mid_pc st_mid] eqn:Hem1;
                  pose proof (emit_loads_mono mid_pc _ st_mid after_pc st_em' Hem) as Hext_m;
                  pose proof (ls_extends_nodes_subset st_mid st_em' (cg_nodes f) Hext_m Hsub) as Hsub1;
                  destruct (IHlv st0 base_ptr _ loads1 st1' start_pc st_em mid_pc st_mid le_cl le_cfg m b0 ofs0' bf0
                              Htmp Hrel Hdef1 Elv Hem1 Hsub1 Hblv)
                    as [Hbf0 [le_cfg1 [Hr1 [Hag1 [Hrel1 [Hp1 Hev1]]]]]];
                  subst bf0; rewrite Hbase_ty in Hbdl; inversion Hbdl; subst;
                    cbn [to_ctype Ctypes.access_mode] in *; (try discriminate);
                  pose proof (resolve_field_addr_eval_sound ge e le_cfg1 m (lc_composites cfg) base_ptr et0 cid fid
                                _ addr_e _ _ _ _ _ _ (ls_next_tmp st1')
                                Hce Hbp Hp1 Hres Hev1 Hf_co Hf_fo) as [_ [Hbf [_ Hev_addr]]];
                  subst bf;
                  specialize (Hf_ld eq_refl eq_refl);
                  pose proof (lower_lval_addr_mono _ _ _ _ _ _ _ _ Elv) as [_ [Hnt01 _]];
                  pose proof (max_id_expr_nonneg ex) as Hmax0;
                  set (le_cfg2 := Maps.PTree.set (pos_of_z (ls_next_tmp st1')) v le_cfg1);
                  exists le_cfg2; split5;
                    [ eapply CReach_step; [exact Hr1 |];
                      eapply emit_loads_single_step;
                        [exact Hem | exact Hsub | eapply Hdef2; [reflexivity | exact Hf_lv | exact Hf_ld] | exact Hev_addr | exact Hf_ld]
                    | eapply cfg_env_agree_below_trans; [exact Hag1 | apply cfg_env_agree_below_set; lia]
                    | eapply lower_env_rel_agree_below with (bound := ls_next_tmp st1');
                        [lia | apply cfg_env_agree_below_set; lia | exact Hrel1]
                    | cbn [cfg_expr_pure]; lia
                    | apply Clight.eval_Etempvar; unfold le_cfg2; apply Maps.PTree.gss ]).
    (* BTarray field *)
    inversion Hlo; subst ke loads st1; clear Hlo.
    destruct (IHlv st0 base_ptr _ loads1 st1' start_pc st_em after_pc st_em' le_cl le_cfg m b0 ofs0' bf0
                Htmp Hrel Hdef1 Elv Hem Hsub Hblv)
      as [Hbf0 [le_cfg1 [Hr1 [Hag1 [Hrel1 [Hp1 Hev1]]]]]].
    subst bf0; rewrite Hbase_ty in Hbdl; inversion Hbdl; subst;
      cbn [to_ctype Ctypes.access_mode] in *; try discriminate.
    pose proof (resolve_field_addr_eval_sound ge e le_cfg1 m (lc_composites cfg) base_ptr et0 cid fid
                  (BTarray ty len false) addr_e (BTarray ty len false) _ _ _ _ _ (ls_next_tmp st1')
                  Hce Hbp Hp1 Hres Hev1 Hf_co Hf_fo) as [_ [Hbf [Hp_addr Hev_addr]]].
    subst bf.
    inversion Hf_dl; subst; cbn [to_ctype Ctypes.access_mode] in *; try discriminate.
    exists le_cfg1; split5; [exact Hr1 | exact Hag1 | exact Hrel1 | |].
    + apply retype_ptr_pure; exact Hp_addr.
    + eapply retype_ptr_eval_sound; [exact Hta | exact I | exact Hev_addr].
  - (* KEField lval *)
    intros st0 addr_e ty' loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m b ofs bf
      Htmp Hrel Hdef Hlo Hem Hsub Hlv.
    cbn [max_id_expr] in Hmax.
    cbn [lower_lval_addr] in Hlo.
    destruct (lower_lval_addr cfg mem_vars ex st0) as [[[[base_ptr base_ty] loads1] st1']|] eqn:Elv;
      [|discriminate]; cbn [vbind] in Hlo.
    destruct (resolve_field_addr (lc_composites cfg) base_ptr base_ty fid ty) as [[addr_e' fty']|] eqn:Hres;
      [|discriminate]; cbn [vbind] in Hlo.
    inversion Hlo; subst; clear Hlo.
    pose proof (lower_lval_addr_typeof _ _ _ _ _ _ _ _ Elv) as [Hbt_eq [_ [et0 Hbp]]].
    assert (Hcid : exists cid, base_ty = BTstruct cid false).
    { unfold resolve_field_addr in Hres; destruct base_ty; (try discriminate); destruct vol; [discriminate | exists cid; reflexivity]. }
    destruct Hcid as [cid Hbase_ty]; subst base_ty.
    inversion Hlv; subst;
      try now (rewrite to_clight_expr_typeof, Hbase_ty in *; discriminate).
    rewrite to_clight_expr_typeof, Hbase_ty in *; cbn [to_ctype] in *.
    match goal with H : Ctypes.Tstruct _ _ = Ctypes.Tstruct _ _ |- _ => injection H as Hid_eq _; subst id end.
    match goal with
    | Hev_b : Clight.eval_expr _ _ _ _ (to_clight_expr ex) (Vptr b _),
      Hco : Maps.PTree.get (pos_of_z cid) (Clight.genv_cenv ge) = Some _,
      Hfo : Ctypes.field_offset (Clight.genv_cenv ge) (pos_of_z fid) (Ctypes.co_members _) = Errors.OK (_, bf) |- _ =>
        rename Hev_b into Hf_evb; rename Hco into Hf_co; rename Hfo into Hf_fo
    end.
    destruct (lval_eval_expr_to_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ Elv Hf_evb)
      as [b0 [ofs0' [bf0 [Hblv Hbdl]]]].
    destruct (IHex Hmax) as [_ IHlv].
    destruct (IHlv st0 base_ptr _ loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m b0 ofs0' bf0
                Htmp Hrel Hdef Elv Hem Hsub Hblv)
      as [Hbf0 [le_cfg1 [Hr1 [Hag1 [Hrel1 [Hp1 Hev1]]]]]].
    subst bf0; rewrite Hbase_ty in Hbdl; inversion Hbdl; subst;
      cbn [to_ctype Ctypes.access_mode] in *; try discriminate.
    pose proof (resolve_field_addr_eval_sound ge e le_cfg1 m (lc_composites cfg) base_ptr et0 cid fid
                  ty addr_e ty' _ _ _ _ bf (ls_next_tmp st1)
                  Hce Hbp Hp1 Hres Hev1 Hf_co Hf_fo) as [_ [Hbf [Hp_addr Hev_addr]]].
    split; [exact Hbf | exists le_cfg1; split5; assumption].
  - (* KESizeof expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [lower_expr] in Hlo.
    destruct ty; (try discriminate); destruct vol; [discriminate |].
    destruct (btype_composites_closed_b (lc_composites cfg) arg_ty) eqn:Hcl; [|discriminate].
    inversion Hlo; subst; clear Hlo. cbn [emit_loads] in Hem; inversion Hem; subst.
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    apply btype_composites_closed_b_sound in Hcl.
    pose proof (machdep_ok_lp64_sizeof (lc_machdep cfg) (lc_composites cfg) (Clight.genv_cenv ge) arg_ty Hmd Hce Hcl) as Hsz.
    exists le_cfg; split5; [apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel | exact I |].
    rewrite vptrofs_repr_eq_vlong, <- Hsz. constructor.
  - (* KESizeof lval *)
    intros; cbn [lower_lval_addr] in *; discriminate.
  - (* KEAlignof expr *)
    intros st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
      Htmp Hrel Hdef Hlo Hem Hsub Hev.
    cbn [lower_expr] in Hlo.
    destruct ty; (try discriminate); destruct vol; [discriminate |].
    destruct (btype_composites_closed_b (lc_composites cfg) arg_ty) eqn:Hcl; [|discriminate].
    inversion Hlo; subst; clear Hlo. cbn [emit_loads] in Hem; inversion Hem; subst.
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    apply btype_composites_closed_b_sound in Hcl.
    pose proof (machdep_ok_lp64_alignof (lc_machdep cfg) (lc_composites cfg) (Clight.genv_cenv ge) arg_ty Hmd Hce Hcl) as Hal.
    exists le_cfg; split5; [apply CReach_refl | apply cfg_env_agree_below_refl | exact Hrel | exact I |].
    rewrite vptrofs_repr_eq_vlong, <- Hal. constructor.
  - (* KEAlignof lval *)
    intros; cbn [lower_lval_addr] in *; discriminate.
Qed.

Theorem lower_lval_addr_sound : forall fe ge e f cfg mem_vars max_id lv
  st0 addr_e ty loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m b ofs bf,
  machdep_ok_lp64 (lc_machdep cfg) ->
  check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
  max_id_expr lv <= max_id ->
  2 * max_id + 2 <= ls_next_tmp st0 ->
  lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
  lval_loads_defined ge e le_cl m mem_vars lv ->
  lower_lval_addr cfg mem_vars lv st0 = VOk (addr_e, ty, loads, st1) ->
  emit_loads start_pc loads st_em = (after_pc, st_em') ->
  cfg_nodes_subset (ls_nodes st_em') (cg_nodes f) ->
  Clight.eval_lvalue ge e le_cl m (to_clight_expr lv) b ofs bf ->
  bf = Ctypes.Full /\
  exists le_cfg',
    cfg_reachable fe ge e f (start_pc, le_cfg, m) (after_pc, le_cfg', m) /\
    cfg_env_agree_below (ls_next_tmp st0) le_cfg le_cfg' /\
    lower_env_rel ge e mem_vars max_id le_cl le_cfg' m /\
    cfg_expr_pure (ls_next_tmp st1) addr_e /\
    Clight.eval_expr ge e le_cfg' m (to_clight_expr addr_e) (Vptr b ofs).
Proof.
  intros fe ge e f cfg mem_vars max_id lv
    st0 addr_e ty loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m b ofs bf
    Hmd Hce Hmax Htmp Hrel Hdef Hlo Hem Hsub Hlv.
  destruct (lower_expr_lval_sound fe ge e f cfg mem_vars max_id lv Hmd Hce Hmax) as [_ Hlv_s].
  eapply Hlv_s; eassumption.
Qed.

Theorem lower_expr_sound : forall fe ge e f cfg mem_vars max_id ex
  st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v,
  machdep_ok_lp64 (lc_machdep cfg) ->
  check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
  max_id_expr ex <= max_id ->
  2 * max_id + 2 <= ls_next_tmp st0 ->
  lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
  expr_loads_defined ge e le_cl m mem_vars ex ->
  lower_expr cfg mem_vars ex st0 = VOk (ke, loads, st1) ->
  emit_loads start_pc loads st_em = (after_pc, st_em') ->
  cfg_nodes_subset (ls_nodes st_em') (cg_nodes f) ->
  Clight.eval_expr ge e le_cl m (to_clight_expr ex) v ->
  exists le_cfg',
    cfg_reachable fe ge e f (start_pc, le_cfg, m) (after_pc, le_cfg', m) /\
    cfg_env_agree_below (ls_next_tmp st0) le_cfg le_cfg' /\
    lower_env_rel ge e mem_vars max_id le_cl le_cfg' m /\
    cfg_expr_pure (ls_next_tmp st1) ke /\
    Clight.eval_expr ge e le_cfg' m (to_clight_expr ke) v.
Proof.
  intros fe ge e f cfg mem_vars max_id ex
    st0 ke loads st1 start_pc st_em after_pc st_em' le_cl le_cfg m v
    Hmd Hce Hmax Htmp Hrel Hdef Hlo Hem Hsub Hev.
  destruct (lower_expr_lval_sound fe ge e f cfg mem_vars max_id ex Hmd Hce Hmax) as [He_s _].
  eapply He_s; eassumption.
Qed.

(* ========================================================================= *)
(* 5. Branch lowering step soundness                                         *)
(* ========================================================================= *)

Theorem emit_branch_step_sound : forall fe ge e f br_pc kc t_pc f_pc st0 st1 le_cfg m vc b,
  emit_branch br_pc kc t_pc f_pc st0 = st1 ->
  cfg_nodes_subset (ls_nodes st1) (cg_nodes f) ->
  Clight.eval_expr ge e le_cfg m (to_clight_expr kc) vc ->
  Cop.bool_val vc (to_ctype (clight_typeof kc)) m = Some b ->
  cfg_step fe ge e f (br_pc, le_cfg, m) (if b then t_pc else f_pc, le_cfg, m).
Proof.
  intros fe ge e f br_pc kc. revert br_pc.
  induction kc; intros br_pc t_pc f_pc st0 st1 le_cfg m vc bres Hem Hsub Hev Hbv;
    cbn [emit_branch] in Hem;
    try (subst st1; eapply CStep_branch_bool; [apply Hsub; left; reflexivity | exact Hev | exact Hbv]).
  - (* KEUnop *)
    destruct op;
      try (subst st1; eapply CStep_branch_bool; [apply Hsub; left; reflexivity | exact Hev | exact Hbv]).
    destruct ty;
      try (subst st1; eapply CStep_branch_bool; [apply Hsub; left; reflexivity | exact Hev | exact Hbv]).
    destruct vol;
      [subst st1; eapply CStep_branch_bool; [apply Hsub; left; reflexivity | exact Hev | exact Hbv] |].
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    match goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr kc) ?v1,
      Hsem : Cop.sem_unary_operation _ ?v1 _ m = Some vc |- _ =>
        rename Hev1 into Hb_ev1; rename Hsem into Hb_sem
    end.
    rewrite to_clight_expr_typeof in Hb_sem.
    cbn [to_clight_unop] in Hb_sem.
    unfold Cop.sem_unary_operation, Cop.sem_notbool in Hb_sem.
    destruct (Cop.bool_val _ (to_ctype (clight_typeof kc)) m) as [b0|] eqn:Eb0;
      simpl in Hb_sem; [|discriminate].
    injection Hb_sem as <-.
    cbn [clight_typeof to_ctype to_intsize to_signedness to_attr] in Hbv.
    unfold Cop.bool_val, Cop.classify_bool, Ctypes.typeconv,
      Ctypes.remove_attributes, Ctypes.change_attributes in Hbv.
    destruct sz; destruct b0; simpl in Hbv;
      (try change (Int.eq Int.zero Int.zero) with true in Hbv);
      (try change (Int.eq Int.one Int.zero) with false in Hbv);
      simpl in Hbv; injection Hbv as <-;
      exact (IHkc br_pc f_pc t_pc st0 _ le_cfg m _ _ eq_refl Hsub Hb_ev1 Eb0).
  - (* KEBinop *)
    destruct ty;
      try (subst st1; eapply CStep_branch_bool; [apply Hsub; left; reflexivity | exact Hev | exact Hbv]).
    destruct sz, sg, vol;
      try (subst st1; eapply CStep_branch_bool; [apply Hsub; left; reflexivity | exact Hev | exact Hbv]).
    destruct (_ && _);
      [| subst st1; eapply CStep_branch_bool; [apply Hsub; left; reflexivity | exact Hev | exact Hbv]].
    subst st1.
    inversion Hev; subst;
      [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
    match goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr kc1) ?v1,
      Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr kc2) ?v2,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some vc |- _ =>
        rewrite !to_clight_expr_typeof in Hsem;
        eapply CStep_branch_cmp;
          [apply Hsub; left; reflexivity | exact Hev1 | exact Hev2 | exact Hsem | exact Hbv]
    end.
Qed.
