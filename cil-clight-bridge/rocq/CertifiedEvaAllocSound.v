(** * CertifiedEvaAllocSound: Fresh-base checks, valid-block & memory-pointer
      invariants, constructive base-map updates, and CompCert 3.18 Mem.alloc
      soundness helpers for CIAlloc CFG transitions. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values AST Events Memory Memdata.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaFloat CertifiedEvaDomain CertifiedEvaBinopSound
  CertifiedEvaShiftSound CertifiedEvaExprSound CertifiedEvaMemSound.

Import ListNotations.
Open Scope Z_scope.
(* ========================================================================= *)
(* 6. Fresh-base checks, valid-block preservation & CIAlloc soundness        *)
(* ========================================================================= *)

Definition av_uses_base (bid : Z) (av : abs_val) : bool :=
  match av with
  | AVPtr b _ _ _ => Z.eqb b bid
  | _ => false
  end.

Definition av_base_list (av : abs_val) : list Z :=
  match av with
  | AVPtr b _ _ _ => [b]
  | _ => nil
  end.

Definition ae_base_fresh (ae : abs_env) (skip_id bid : Z) : bool :=
  forallb (fun '(k, _) =>
    if Z.leb k 0 || Z.eqb k skip_id then true
    else negb (av_uses_base bid (ae_get ae k))) ae.

Definition ae_used_bases (ae : abs_env) (skip_id : Z) : list Z :=
  flat_map (fun '(k, _) =>
    if Z.leb k 0 || Z.eqb k skip_id then nil
    else av_base_list (ae_get ae k)) ae.

Definition slots_base_fresh (slots : list mem_slot_inv) (bid : Z) : bool :=
  forallb (fun s => negb (Z.eqb (ms_base s) bid) && negb (av_uses_base bid (ms_av s))) slots.

Definition slots_used_bases (slots : list mem_slot_inv) : list Z :=
  flat_map (fun s => ms_base s :: av_base_list (ms_av s)) slots.

Lemma ae_get_non_top_in : forall ae k,
  ae_get ae k <> AVTop ->
  exists v, In (k, v) ae.
Proof.
  induction ae as [|[k0 v0] tl IH]; intros k Hnt; simpl in *.
  - contradiction.
  - destruct (Z.eqb k0 k) eqn:E.
    + apply Z.eqb_eq in E; subst k0; exists v0; left; reflexivity.
    + destruct (IH k Hnt) as [v Hin]; exists v; right; exact Hin.
Qed.

Lemma ae_base_fresh_not_in_used : forall ae skip_id bid,
  ae_base_fresh ae skip_id bid = true ->
  ~ In bid (ae_used_bases ae skip_id).
Proof.
  intros ae skip_id bid Hf Hin.
  unfold ae_used_bases in Hin; apply in_flat_map in Hin.
  destruct Hin as [[k v] [Hink Hinv]].
  unfold ae_base_fresh in Hf; rewrite forallb_forall in Hf.
  specialize (Hf (k, v) Hink); simpl in Hf.
  destruct (Z.leb k 0 || Z.eqb k skip_id); [contradiction|].
  destruct (ae_get ae k) eqn:Eg; simpl in Hinv, Hf; try contradiction.
  destruct Hinv as [<- | []]; rewrite Z.eqb_refl in Hf; discriminate.
Qed.

Lemma slots_base_fresh_not_in_used : forall slots bid,
  slots_base_fresh slots bid = true ->
  ~ In bid (slots_used_bases slots).
Proof.
  intros slots bid Hf Hin.
  unfold slots_used_bases in Hin; apply in_flat_map in Hin.
  destruct Hin as [s [Hins Hinb]].
  unfold slots_base_fresh in Hf; rewrite forallb_forall in Hf.
  specialize (Hf s Hins); apply andb_true_iff in Hf; destruct Hf as [H1 H2].
  destruct Hinb as [<- | Hinv].
  - rewrite Z.eqb_refl in H1; discriminate.
  - destruct (ms_av s); simpl in Hinv, H2; try contradiction.
    destruct Hinv as [<- | []]; rewrite Z.eqb_refl in H2; discriminate.
Qed.

Definition temp_env_valid_blocks (m : mem) (le : Clight.temp_env) : Prop :=
  forall pid b ofs,
    pid > 0 ->
    Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) ->
    Mem.valid_block m b.

Definition mem_ptrs_valid (m : mem) : Prop :=
  forall thr, Ple (Mem.nextblock m) thr -> Mem.inject_neutral thr m.

Lemma mem_ptrs_valid_empty : mem_ptrs_valid Mem.empty.
Proof.
  intros thr _; apply Mem.empty_inject_neutral.
Qed.

Lemma mem_ptrs_valid_alloc : forall m lo hi m' b_new,
  mem_ptrs_valid m ->
  Mem.alloc m lo hi = (m', b_new) ->
  mem_ptrs_valid m'.
Proof.
  intros m lo hi m' b_new Hmv Halloc thr Hple.
  pose proof (Mem.nextblock_alloc _ _ _ _ _ Halloc) as Hnb.
  eapply Mem.alloc_inject_neutral; [exact Halloc | apply Hmv; unfold Ple in *; lia | unfold Plt, Ple in *; lia].
Qed.

Lemma val_inject_flat_self : forall thr v,
  (forall b' o', v = Vptr b' o' -> Plt b' thr) ->
  Val.inject (Mem.flat_inj thr) v v.
Proof.
  intros thr v Hv; destruct v; try constructor.
  econstructor.
  - unfold Mem.flat_inj; destruct (plt b thr); [reflexivity | exfalso; exact (n (Hv b i eq_refl))].
  - rewrite Ptrofs.add_zero; reflexivity.
Qed.

Lemma mem_ptrs_valid_store : forall ch m b ofs v_wr m',
  mem_ptrs_valid m ->
  (forall b' o', v_wr = Vptr b' o' -> Mem.valid_block m b') ->
  Mem.store ch m b ofs v_wr = Some m' ->
  mem_ptrs_valid m'.
Proof.
  intros ch m b ofs v_wr m' Hmv Hvwr Hst thr Hple.
  pose proof (Mem.nextblock_store _ _ _ _ _ _ Hst) as Hnb.
  rewrite Hnb in Hple.
  pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ Hst) as Hva.
  pose proof (Mem.valid_access_valid_block m ch b ofs (Mem.valid_access_implies _ _ _ _ _ _ Hva (perm_any_N _))) as Hvb.
  eapply Mem.store_inject_neutral.
  - exact Hst.
  - apply Hmv; exact Hple.
  - unfold Mem.valid_block, Plt, Ple in *; lia.
  - apply val_inject_flat_self; intros b' o' Heq.
    pose proof (Hvwr b' o' Heq) as Hvb'; unfold Mem.valid_block, Plt, Ple in *; lia.
Qed.

Lemma mem_ptrs_valid_load : forall ch m b ofs b' ofs',
  mem_ptrs_valid m ->
  Mem.load ch m b ofs = Some (Vptr b' ofs') ->
  Mem.valid_block m b'.
Proof.
  intros ch m b ofs b' ofs' Hmv Hld.
  pose proof (Mem.neutral_inject m (Hmv (Mem.nextblock m) (Ple_refl _))) as Hinj.
  pose proof (Mem.load_valid_access _ _ _ _ _ Hld) as Hva.
  pose proof (Mem.valid_access_valid_block m ch b ofs (Mem.valid_access_implies _ _ _ _ _ _ Hva (perm_any_N _))) as Hvb.
  assert (Hfb : Mem.flat_inj (Mem.nextblock m) b = Some (b, 0))
    by (unfold Mem.flat_inj; destruct (plt b (Mem.nextblock m)); [reflexivity | contradiction]).
  destruct (Mem.load_inject _ _ _ ch b ofs b 0 _ Hinj Hld Hfb) as [v2 [_ Hvinj]].
  inversion Hvinj; subst.
  match goal with
  | H : Mem.flat_inj (Mem.nextblock m) b' = Some _ |- _ =>
      unfold Mem.flat_inj in H; destruct (plt b' (Mem.nextblock m)); [exact p | discriminate]
  end.
Qed.

Fixpoint expr_is_pure_temp (e : clight_expr) : bool :=
  match e with
  | KEConstInt _ _ | KEConstLong _ _ | KEConstFloat32 _ _ | KEConstFloat64 _ _ => true
  | KETemp tid _ => Z.gtb tid 0
  | KEUnop _ a _ => expr_is_pure_temp a
  | KECast a _ => expr_is_pure_temp a
  | KEBinop _ a b _ => expr_is_pure_temp a && expr_is_pure_temp b
  | _ => false
  end.

Lemma abs_expr_ub_free_pure_temp : forall ae e,
  abs_expr_ub_free ae e = true ->
  expr_is_pure_temp e = true.
Proof.
  induction e; intros Hub; simpl in *; try discriminate; try reflexivity.
  - destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; try discriminate;
    destruct vol; try discriminate; try (destruct sg); try (destruct fsz);
    try discriminate; apply andb_true_iff in Hub; exact (proj1 Hub).
  - destruct op; try discriminate;
    destruct ty as [|sz sg vol|sg vol|fsz vol| | | | |]; try discriminate;
    destruct vol; try discriminate; try (destruct sz); try (destruct sg); try (destruct fsz);
    try discriminate; repeat rewrite andb_true_iff in Hub; apply IHe; tauto.
  - destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; try discriminate;
    destruct vol; try discriminate; try (destruct sz); try (destruct sg); try (destruct fsz);
    try discriminate; repeat rewrite andb_true_iff in Hub;
    (apply andb_true_iff; split; [apply IHe1; tauto | apply IHe2; tauto]).
  - apply andb_true_iff in Hub; destruct Hub as [Hub _]; apply IHe; exact Hub.
Qed.

Lemma sem_unary_not_ptr : forall op v ty m b ofs,
  Cop.sem_unary_operation op v ty m <> Some (Vptr b ofs).
Proof.
  intros op v ty m b ofs H.
  destruct op; simpl in H.
  - unfold Cop.sem_notbool in H; destruct (Cop.bool_val v ty m); [|discriminate];
    unfold Val.of_bool, Vtrue, Vfalse in H; destruct b0; discriminate.
  - unfold Cop.sem_notint in H; destruct (Cop.classify_notint ty), v; discriminate.
  - unfold Cop.sem_neg in H; destruct (Cop.classify_neg ty), v; discriminate.
  - unfold Cop.sem_absfloat in H; destruct (Cop.classify_neg ty), v; discriminate.
Qed.

Lemma sem_cast_ptr_preserves_block : forall v t1 t2 m b ofs,
  Cop.sem_cast v t1 t2 m = Some (Vptr b ofs) ->
  exists ofs0, v = Vptr b ofs0.
Proof.
  intros v t1 t2 m b ofs H.
  unfold Cop.sem_cast in H.
  destruct (Cop.classify_cast t1 t2); destruct v; simpl in H; try discriminate;
    try (destruct Archi.ptr64; simpl in H; try discriminate);
    repeat match type of H with
    | context [if ?c then _ else _] => destruct c; simpl in H; try discriminate
    | context [match ?c with Some _ => _ | None => _ end] => destruct c; simpl in H; try discriminate
    end;
    injection H as <- _; eexists; reflexivity.
Qed.

Lemma sem_binarith_not_ptr : forall si sl sf ss v1 t1 v2 t2 m b ofs,
  (forall sg x y, si sg x y <> Some (Vptr b ofs)) ->
  (forall sg x y, sl sg x y <> Some (Vptr b ofs)) ->
  (forall x y, sf x y <> Some (Vptr b ofs)) ->
  (forall x y, ss x y <> Some (Vptr b ofs)) ->
  Cop.sem_binarith si sl sf ss v1 t1 v2 t2 m <> Some (Vptr b ofs).
Proof.
  intros si sl sf ss v1 t1 v2 t2 m b ofs H1 H2 H3 H4 H.
  unfold Cop.sem_binarith in H.
  destruct (Cop.classify_binarith t1 t2); simpl in H; try discriminate;
    destruct (Cop.sem_cast v1 _ _ _) as [v1'|]; try discriminate;
    destruct (Cop.sem_cast v2 _ _ _) as [v2'|]; try discriminate;
    destruct v1', v2'; try discriminate;
    first [eapply H1; exact H | eapply H2; exact H | eapply H3; exact H | eapply H4; exact H].
Qed.

Lemma option_map_of_bool_not_ptr : forall x b ofs,
  option_map Val.of_bool x <> Some (Vptr b ofs).
Proof.
  intros [[|]|] b ofs; unfold Val.of_bool, Vtrue, Vfalse; discriminate.
Qed.

Lemma sem_cmp_not_ptr : forall c v1 t1 v2 t2 m b ofs,
  Cop.sem_cmp c v1 t1 v2 t2 m <> Some (Vptr b ofs).
Proof.
  intros c v1 t1 v2 t2 m b ofs H.
  unfold Cop.sem_cmp in H.
  destruct (Cop.classify_cmp t1 t2);
    try (unfold Cop.cmp_ptr in H; change Archi.ptr64 with true in H; cbv beta iota in H;
         try (eapply option_map_of_bool_not_ptr; exact H);
         destruct v1, v2; try discriminate; eapply option_map_of_bool_not_ptr; exact H).
  eapply sem_binarith_not_ptr; [| | | |exact H]; intros;
    try (destruct sg); unfold Val.of_bool, Vtrue, Vfalse;
    match goal with |- Some (if ?x then _ else _) <> _ => destruct x; discriminate end.
Qed.

Lemma sem_binary_ptr_preserves_block : forall ge op v1 t1 v2 t2 m b ofs,
  Cop.sem_binary_operation ge op v1 t1 v2 t2 m = Some (Vptr b ofs) ->
  (exists o1, v1 = Vptr b o1) \/ (exists o2, v2 = Vptr b o2).
Proof.
  intros ge op v1 t1 v2 t2 m b ofs H.
  destruct op; simpl in H;
    try (exfalso; eapply sem_cmp_not_ptr; exact H).
  - unfold Cop.sem_add in H; destruct (Cop.classify_add t1 t2).
    + unfold Cop.sem_add_ptr_int in H; destruct v1, v2; try discriminate;
      injection H as <- _; left; exists i; reflexivity.
    + unfold Cop.sem_add_ptr_long in H; destruct v1, v2; try discriminate;
      injection H as <- _; left; exists i; reflexivity.
    + unfold Cop.sem_add_ptr_int in H; destruct v1, v2; try discriminate;
      injection H as <- _; right; exists i0; reflexivity.
    + unfold Cop.sem_add_ptr_long in H; destruct v1, v2; try discriminate;
      injection H as <- _; right; exists i0; reflexivity.
    + exfalso; eapply sem_binarith_not_ptr; [| | | |exact H]; intros; discriminate.
  - unfold Cop.sem_sub in H; destruct (Cop.classify_sub t1 t2).
    + destruct v1, v2; try discriminate; injection H as <- _; left; exists i; reflexivity.
    + destruct v1, v2; try discriminate;
      destruct (eq_block b0 b1); try discriminate;
      unfold Vptrofs in H; change Archi.ptr64 with true in H;
      destruct (_ && _); discriminate.
    + destruct v1, v2; try discriminate; injection H as <- _; left; exists i; reflexivity.
    + exfalso; eapply sem_binarith_not_ptr; [| | | |exact H]; intros; discriminate.
  - exfalso; unfold Cop.sem_mul in H; eapply sem_binarith_not_ptr; [| | | |exact H]; intros; discriminate.
  - exfalso; unfold Cop.sem_div in H; eapply sem_binarith_not_ptr; [| | | |exact H];
      intros; try discriminate; destruct sg; try discriminate;
      repeat match goal with |- (if ?c then _ else _) <> _ => destruct c; try discriminate end.
  - exfalso; unfold Cop.sem_mod in H; eapply sem_binarith_not_ptr; [| | | |exact H];
      intros; try discriminate; destruct sg; try discriminate;
      repeat match goal with |- (if ?c then _ else _) <> _ => destruct c; try discriminate end.
  - exfalso; unfold Cop.sem_and in H; eapply sem_binarith_not_ptr; [| | | |exact H]; intros; discriminate.
  - exfalso; unfold Cop.sem_or in H; eapply sem_binarith_not_ptr; [| | | |exact H]; intros; discriminate.
  - exfalso; unfold Cop.sem_xor in H; eapply sem_binarith_not_ptr; [| | | |exact H]; intros; discriminate.
  - exfalso; unfold Cop.sem_shl, Cop.sem_shift in H; destruct (Cop.classify_shift t1 t2), v1, v2;
      try discriminate; try (destruct (Int.ltu _ _)); try (destruct (Int64.ltu _ _)); discriminate.
  - exfalso; unfold Cop.sem_shr, Cop.sem_shift in H; destruct (Cop.classify_shift t1 t2), v1, v2;
      try discriminate; try (destruct (Int.ltu _ _)); try (destruct (Int64.ltu _ _)); discriminate.
Qed.

Lemma eval_expr_pure_temp_valid_block : forall ge e le m expr b ofs,
  temp_env_valid_blocks m le ->
  expr_is_pure_temp expr = true ->
  Clight.eval_expr ge e le m (to_clight_expr expr) (Vptr b ofs) ->
  Mem.valid_block m b.
Proof.
  intros ge e le m expr.
  induction expr; intros b ofs Hvb Hp Hev; simpl in Hp; try discriminate;
    inversion Hev; subst;
    try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
  - apply Z.gtb_gt in Hp; eapply Hvb; [exact Hp | eassumption].
  - exfalso; eapply sem_unary_not_ptr; eassumption.
  - apply andb_true_iff in Hp; destruct Hp as [Hp1 Hp2].
    destruct (sem_binary_ptr_preserves_block _ _ _ _ _ _ _ _ _ ltac:(eassumption))
      as [[o1 ->] | [o2 ->]];
      [eapply IHexpr1 | eapply IHexpr2]; eassumption.
  - destruct (sem_cast_ptr_preserves_block _ _ _ _ _ _ ltac:(eassumption)) as [o0 ->].
    eapply IHexpr; eassumption.
Qed.

Lemma temp_env_valid_blocks_set : forall m le dst v,
  temp_env_valid_blocks m le ->
  dst > 0 ->
  (forall b ofs, v = Vptr b ofs -> Mem.valid_block m b) ->
  temp_env_valid_blocks m (Maps.PTree.set (pos_of_z dst) v le).
Proof.
  intros m le dst v Hvb Hpos Hv pid b ofs Hpid Hpt.
  destruct (Z.eq_dec pid dst) as [-> | Hne].
  - rewrite Maps.PTree.gss in Hpt; injection Hpt as Hveq; eapply Hv; exact Hveq.
  - rewrite Maps.PTree.gso in Hpt by (intro Heq; apply Hne; symmetry; apply pos_of_z_inj; lia || assumption).
    eapply Hvb; [exact Hpid | exact Hpt].
Qed.

Lemma temp_env_valid_blocks_alloc : forall m lo hi m' b_new le,
  temp_env_valid_blocks m le ->
  Mem.alloc m lo hi = (m', b_new) ->
  temp_env_valid_blocks m' le.
Proof.
  intros m lo hi m' b_new le Hvb Halloc pid b ofs Hpid Hpt.
  eapply Mem.valid_block_alloc; [exact Halloc | eapply Hvb; eassumption].
Qed.

Lemma temp_env_valid_blocks_store : forall ch m b ofs v m' le,
  temp_env_valid_blocks m le ->
  Mem.store ch m b ofs v = Some m' ->
  temp_env_valid_blocks m' le.
Proof.
  intros ch m b ofs v m' le Hvb Hst pid b0 ofs0 Hpid Hpt.
  eapply Mem.store_valid_block_1; [exact Hst | eapply Hvb; eassumption].
Qed.

Definition z_to_pos_inj (z : Z) : positive :=
  match z with
  | Z0 => 1%positive
  | Zpos p => xO p
  | Zneg p => xI p
  end.

Lemma z_to_pos_inj_injective : forall z1 z2,
  z_to_pos_inj z1 = z_to_pos_inj z2 -> z1 = z2.
Proof.
  intros [|p1|p1] [|p2|p2] H; simpl in H; congruence.
Qed.

Definition max_mb_block (mb : Z -> block * Z) (live : list Z) (floor : block) : block :=
  fold_right (fun id acc => Pos.max (fst (mb id)) acc) floor live.

Lemma max_mb_block_ge_floor : forall mb live floor,
  Pos.le floor (max_mb_block mb live floor).
Proof.
  induction live as [|hd tl IH]; intros floor; simpl; [apply Pos.le_refl|].
  eapply Pos.le_trans; [apply IH | apply Pos.le_max_r].
Qed.

Lemma max_mb_block_ge_in : forall mb live floor id,
  In id live ->
  Pos.le (fst (mb id)) (max_mb_block mb live floor).
Proof.
  induction live as [|hd tl IH]; intros floor id Hin; simpl in *; [contradiction|].
  destruct Hin as [<- | Htl].
  - apply Pos.le_max_l.
  - eapply Pos.le_trans; [apply IH; exact Htl | apply Pos.le_max_r].
Qed.

Definition mb_alloc_update (mb : Z -> block * Z) (live : list Z)
  (base_id : Z) (b_new : block) (byte_size : Z) (nextb : block) : Z -> block * Z :=
  if Z.gtb base_id 0 then
    let bound := max_mb_block mb live (Pos.max b_new nextb) in
    fun id =>
      if Z.eqb id base_id then (b_new, byte_size)
      else if existsb (Z.eqb id) live then mb id
      else (Pos.add bound (z_to_pos_inj id), 0)
  else mb.

Lemma mb_alloc_update_injective : forall mb live base_id b_new byte_size nextb,
  mb_injective mb ->
  (base_id > 0 -> ~ In base_id live) ->
  (forall id, In id live -> fst (mb id) <> b_new) ->
  mb_injective (mb_alloc_update mb live base_id b_new byte_size nextb).
Proof.
  intros mb live base_id b_new byte_size nextb Hinj Hfresh Hne id1 id2 Heq.
  unfold mb_alloc_update in Heq.
  destruct (Z.gtb base_id 0) eqn:Hbp; [|apply Hinj; exact Heq].
  apply Z.gtb_gt in Hbp.
  set (bound := max_mb_block mb live (Pos.max b_new nextb)) in *.
  assert (Hb_le : Pos.le b_new bound)
    by (eapply Pos.le_trans; [apply Pos.le_max_l | apply max_mb_block_ge_floor]).
  destruct (Z.eqb id1 base_id) eqn:E1; destruct (Z.eqb id2 base_id) eqn:E2.
  - apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; congruence.
  - apply Z.eqb_eq in E1; subst id1; simpl in Heq.
    destruct (existsb (Z.eqb id2) live) eqn:El2.
    + apply existsb_exists in El2; destruct El2 as [x [Hin Hx]]; apply Z.eqb_eq in Hx; subst x.
      exfalso; apply (Hne id2 Hin); symmetry; exact Heq.
    + simpl in Heq; exfalso; pose proof (Pos.lt_add_diag_r bound (z_to_pos_inj id2)); lia.
  - apply Z.eqb_eq in E2; subst id2; simpl in Heq.
    destruct (existsb (Z.eqb id1) live) eqn:El1.
    + apply existsb_exists in El1; destruct El1 as [x [Hin Hx]]; apply Z.eqb_eq in Hx; subst x.
      exfalso; apply (Hne id1 Hin); exact Heq.
    + simpl in Heq; exfalso; pose proof (Pos.lt_add_diag_r bound (z_to_pos_inj id1)); lia.
  - destruct (existsb (Z.eqb id1) live) eqn:El1; destruct (existsb (Z.eqb id2) live) eqn:El2.
    + apply Hinj; exact Heq.
    + apply existsb_exists in El1; destruct El1 as [x [Hin Hx]]; apply Z.eqb_eq in Hx; subst x.
      simpl in Heq.
      assert (Hle : Pos.le (fst (mb id1)) bound) by (apply max_mb_block_ge_in; exact Hin).
      exfalso; apply (proj1 (Pos.le_nlt (fst (mb id1)) bound) Hle);
        rewrite Heq; apply Pos.lt_add_diag_r.
    + apply existsb_exists in El2; destruct El2 as [x [Hin Hx]]; apply Z.eqb_eq in Hx; subst x.
      simpl in Heq.
      assert (Hle : Pos.le (fst (mb id2)) bound) by (apply max_mb_block_ge_in; exact Hin).
      exfalso; apply (proj1 (Pos.le_nlt (fst (mb id2)) bound) Hle);
        rewrite <- Heq; apply Pos.lt_add_diag_r.
    + simpl in Heq; apply Pos.add_reg_l in Heq; apply z_to_pos_inj_injective; exact Heq.
Qed.

Lemma mb_alloc_update_base : forall mb live base_id b_new byte_size nextb,
  base_id > 0 ->
  mb_alloc_update mb live base_id b_new byte_size nextb base_id = (b_new, byte_size).
Proof.
  intros mb live base_id b_new byte_size nextb Hbp.
  unfold mb_alloc_update; rewrite (proj2 (Z.gtb_gt _ _) Hbp), Z.eqb_refl; reflexivity.
Qed.

Lemma mb_alloc_update_live : forall mb live base_id b_new byte_size nextb id,
  (base_id > 0 -> ~ In base_id live) ->
  In id live ->
  mb_alloc_update mb live base_id b_new byte_size nextb id = mb id.
Proof.
  intros mb live base_id b_new byte_size nextb id Hfresh Hin.
  unfold mb_alloc_update.
  destruct (Z.gtb base_id 0) eqn:Hbp; [|reflexivity].
  apply Z.gtb_gt in Hbp.
  destruct (Z.eqb id base_id) eqn:Eeq.
  - apply Z.eqb_eq in Eeq; subst id; exfalso; exact (Hfresh Hbp Hin).
  - assert (Hex : existsb (Z.eqb id) live = true)
      by (apply existsb_exists; exists id; split; [exact Hin | apply Z.eqb_refl]).
    rewrite Hex; reflexivity.
Qed.

Lemma mem_bounds_ok_alloc : forall bs m byte_size m' b_new,
  mem_bounds_ok bs m ->
  0 < byte_size <= u64_max ->
  Mem.alloc m 0 byte_size = (m', b_new) ->
  mem_bounds_ok (fun b => if eq_block b b_new then byte_size else bs b) m'.
Proof.
  intros bs m byte_size m' b_new [Hmax Hperm] Hbsz Halloc.
  split.
  - intro b; destruct (eq_block b b_new); [lia | apply Hmax].
  - intros b ofs Ho; destruct (eq_block b b_new) as [-> | Hne].
    + eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact Halloc | exact Ho] | constructor].
    + eapply Mem.perm_alloc_1; [exact Halloc | apply Hperm; exact Ho].
Qed.

Lemma gamma_val_alloc_preserve : forall mb mb' bs bs' b_new av v,
  (forall bid, In bid (av_base_list av) -> mb' bid = mb bid) ->
  (forall b, b <> b_new -> bs' b = bs b) ->
  (forall b ofs, v = Vptr b ofs -> b <> b_new) ->
  gamma_val mb bs av v ->
  gamma_val mb' bs' av v.
Proof.
  intros mb mb' bs bs' b_new av v Hmb Hbs Hv Hg.
  destruct av; simpl in *; try exact Hg.
  - destruct Hg as [ofs [Hv_eq [Hsnd [Hbsb Hrng]]]].
    pose proof (Hmb base_id (or_introl eq_refl)) as Hmbeq.
    pose proof (Hv (fst (mb base_id)) ofs Hv_eq) as Hne.
    exists ofs; rewrite Hmbeq, Hbs by exact Hne;
    split; [exact Hv_eq | split; [exact Hsnd | split; [exact Hbsb | exact Hrng]]].
  - destruct Hg as [b [ofs [Hv_eq [H0 [Hrng [Hrem [Hal Hdiv]]]]]]].
    pose proof (Hv b ofs Hv_eq) as Hne.
    exists b, ofs; rewrite Hbs by exact Hne;
    split; [exact Hv_eq | split; [exact H0 | split; [exact Hrng | split; [exact Hrem | split; [exact Hal | exact Hdiv]]]]].
  - destruct Hg as [-> | [b [ofs [Hv_eq [H0 [Hrng [Hrem [Hal Hdiv]]]]]]]]; [left; reflexivity|].
    pose proof (Hv b ofs Hv_eq) as Hne.
    right; exists b, ofs; rewrite Hbs by exact Hne;
    split; [exact Hv_eq | split; [exact H0 | split; [exact Hrng | split; [exact Hrem | split; [exact Hal | exact Hdiv]]]]].
Qed.

Lemma gamma_env_alloc_step : forall mb live bs ae le m var_id base_id byte_size align m' b_new,
  var_id > 0 ->
  0 < byte_size ->
  0 < align ->
  (base_id > 0 -> ~ In base_id live) ->
  (forall bid, In bid (ae_used_bases ae var_id) -> In bid live) ->
  gamma_env mb bs ae le ->
  temp_env_valid_blocks m le ->
  Mem.alloc m 0 byte_size = (m', b_new) ->
  let mb' := mb_alloc_update mb live base_id b_new byte_size (Mem.nextblock m') in
  let bs' := fun b => if eq_block b b_new then byte_size else bs b in
  let av := if Z.gtb base_id 0 then AVPtr base_id 0 0 byte_size else AVPtrBound 0 0 byte_size align in
  gamma_env mb' bs' (ae_set ae var_id av) (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le).
Proof.
  intros mb live bs ae le m var_id base_id byte_size align m' b_new
         Hvid Hbsz Hal Hfresh Hsub Hge Hvb Halloc mb' bs' av k Hk Hnt.
  unfold ae_set in *; simpl in *.
  destruct (Z.eqb var_id k) eqn:E.
  - apply Z.eqb_eq in E; subst k.
    exists (Vptr b_new Ptrofs.zero); rewrite Maps.PTree.gss; split; [reflexivity|].
    unfold av; destruct (Z.gtb base_id 0) eqn:Hbp.
    + apply Z.gtb_gt in Hbp; simpl; exists Ptrofs.zero.
      unfold mb', bs'; rewrite mb_alloc_update_base by exact Hbp; simpl.
      destruct (eq_block b_new b_new); [|congruence].
      change (Ptrofs.unsigned Ptrofs.zero) with 0; repeat split; try reflexivity; lia.
    + simpl; exists b_new, Ptrofs.zero; unfold bs'; destruct (eq_block b_new b_new); [|congruence].
      change (Ptrofs.unsigned Ptrofs.zero) with 0; repeat split; try lia; apply Z.divide_0_r.
  - apply Z.eqb_neq in E.
    rewrite Maps.PTree.gso by (intro Heq; apply E; apply pos_of_z_inj; lia || assumption).
    destruct (Hge k Hk Hnt) as [v [Hpt Hgv]].
    exists v; split; [exact Hpt|].
    eapply gamma_val_alloc_preserve; [| | |exact Hgv].
    + intros bid Hinb. apply mb_alloc_update_live; [exact Hfresh | apply Hsub].
      destruct (ae_get_non_top_in ae k Hnt) as [v0 Hin0].
      unfold ae_used_bases; apply in_flat_map; exists (k, v0); split; [exact Hin0|].
      destruct (Z.leb k 0) eqn:Ek0; [apply Z.leb_le in Ek0; lia|].
      destruct (Z.eqb k var_id) eqn:Ekv; [apply Z.eqb_eq in Ekv; lia|].
      simpl; exact Hinb.
    + intros b Hneb; unfold bs'; destruct (eq_block b b_new) as [Heq | _]; [exfalso; exact (Hneb Heq) | reflexivity].
    + intros b ofs Hv_eq; subst v; intro Heq; subst b.
      exact (Mem.fresh_block_alloc _ _ _ _ _ Halloc (Hvb k b_new ofs Hk Hpt)).
Qed.

Lemma mem_slots_ok_alloc : forall mb live bs slots m base_id byte_size m' b_new,
  (base_id > 0 -> ~ In base_id live) ->
  (forall bid, In bid (slots_used_bases slots) -> In bid live) ->
  mem_slots_ok mb bs slots m ->
  mem_ptrs_valid m ->
  Mem.alloc m 0 byte_size = (m', b_new) ->
  let mb' := mb_alloc_update mb live base_id b_new byte_size (Mem.nextblock m') in
  let bs' := fun b => if eq_block b b_new then byte_size else bs b in
  mem_slots_ok mb' bs' slots m'.
Proof.
  intros mb live bs slots m base_id byte_size m' b_new Hfresh Hsub Hms Hmv Halloc mb' bs' s Hins.
  destruct (Hms s Hins) as [v [Hld Hgv]].
  assert (Hmb_s : mb' (ms_base s) = mb (ms_base s)).
  { apply mb_alloc_update_live; [exact Hfresh | apply Hsub].
    unfold slots_used_bases; apply in_flat_map; exists s; split; [exact Hins | left; reflexivity]. }
  pose proof (Mem.load_valid_access _ _ _ _ _ Hld) as Hva.
  pose proof (Mem.valid_access_valid_block m _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Hva (perm_any_N _))) as Hvb.
  exists v; split.
  - rewrite Hmb_s; erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | exact Hvb].
  - eapply gamma_val_alloc_preserve; [| | |exact Hgv].
    + intros bid Hinb; apply mb_alloc_update_live; [exact Hfresh | apply Hsub].
      unfold slots_used_bases; apply in_flat_map; exists s; split; [exact Hins | right; exact Hinb].
    + intros b Hne; unfold bs'; destruct (eq_block b b_new) as [Heq | _]; [exfalso; exact (Hne Heq) | reflexivity].
    + intros b ofs Hv; subst v; intro Heq; subst b.
      exact (Mem.fresh_block_alloc _ _ _ _ _ Halloc (mem_ptrs_valid_load _ _ _ _ _ _ Hmv Hld)).
Qed.


