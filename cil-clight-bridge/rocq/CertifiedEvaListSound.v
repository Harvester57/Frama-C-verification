From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import Values Memory AST.
From compcert.cfrontend Require Import Ctypes Clight Cop.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaRelState
  CertifiedEvaRelTransfer
  CertifiedEvaListPool CertifiedEvaListTransfer.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* CertifiedEvaListSound.v                                                   *)
(*                                                                           *)
(* CompCert 3.18 Memory & Clight soundness proofs for the cyclic-ring        *)
(* doubly-linked list pool domain:                                           *)
(*   - ptr_var_const_offset_eval                                             *)
(*   - dlist_ptr_valid_access_sound                                          *)
(*   - dlist_load_u32_bounds_sound                                           *)
(*   - kill_dlist_var_sound & dlist_state_le_sound                           *)
(*   - dlist_transfer_set_sound                                              *)
(*   - dlist_transfer_load_sound                                             *)
(*   - dlist_transfer_branch_cmp_sound                                       *)
(*   - dlist_transfer_alloc_sound                                            *)
(* ========================================================================= *)

(* ========================================================================= *)
(* 1. Basic helper lemmas                                                    *)
(* ========================================================================= *)

Lemma z_in_list_true_iff : forall x xs,
  z_in_list x xs = true <-> In x xs.
Proof.
  intros x xs; unfold z_in_list; rewrite existsb_exists; split.
  - intros [y [Hy Heq]]; apply Z.eqb_eq in Heq; subst; exact Hy.
  - intros Hin; exists x; split; [exact Hin | apply Z.eqb_refl].
Qed.

Lemma subset_z_sound : forall l1 l2,
  subset_z l1 l2 = true ->
  forall x, In x l1 -> In x l2.
Proof.
  intros l1 l2 Hs x Hin; unfold subset_z in Hs.
  rewrite forallb_forall in Hs; apply z_in_list_true_iff; exact (Hs x Hin).
Qed.

Lemma find_wl_in : forall id ls wl,
  find_wl id ls = Some wl -> In wl ls /\ dwl_id wl = id.
Proof.
  intros id ls wl Hf; unfold find_wl in Hf.
  apply find_some in Hf; destruct Hf as [Hin Heq]; apply Z.eqb_eq in Heq; split; assumption.
Qed.

Lemma find_wr_in : forall id rs wr,
  find_wr id rs = Some wr -> In wr rs /\ dwr_id wr = id.
Proof.
  intros id rs wr Hf; unfold find_wr in Hf.
  apply find_some in Hf; destruct Hf as [Hin Heq]; apply Z.eqb_eq in Heq; split; assumption.
Qed.

Lemma find_wl_unique : forall ls id wl1 wl2,
  NoDup (map dwl_id ls) ->
  In wl1 ls -> dwl_id wl1 = id ->
  In wl2 ls -> dwl_id wl2 = id ->
  wl1 = wl2.
Proof.
  induction ls as [|a ls IH]; intros id wl1 wl2 Hnd H1 E1 H2 E2; simpl in *; [contradiction|].
  inversion Hnd as [|? ? Hnin Hnd']; subst.
  destruct H1 as [<- | H1]; destruct H2 as [<- | H2].
  - reflexivity.
  - exfalso; apply Hnin; apply in_map_iff; exists wl2; split; [congruence | exact H2].
  - exfalso; apply Hnin; apply in_map_iff; exists wl1; split; [congruence | exact H1].
  - exact (IH _ wl1 wl2 Hnd' H1 eq_refl H2 E2).
Qed.

Lemma find_wr_unique : forall rs id wr1 wr2,
  NoDup (map dwr_id rs) ->
  In wr1 rs -> dwr_id wr1 = id ->
  In wr2 rs -> dwr_id wr2 = id ->
  wr1 = wr2.
Proof.
  induction rs as [|a rs IH]; intros id wr1 wr2 Hnd H1 E1 H2 E2; simpl in *; [contradiction|].
  inversion Hnd as [|? ? Hnin Hnd']; subst.
  destruct H1 as [<- | H1]; destruct H2 as [<- | H2].
  - reflexivity.
  - exfalso; apply Hnin; apply in_map_iff; exists wr2; split; [congruence | exact H2].
  - exfalso; apply Hnin; apply in_map_iff; exists wr1; split; [congruence | exact H1].
  - exact (IH _ wr1 wr2 Hnd' H1 eq_refl H2 E2).
Qed.

Lemma find_wl_of_in : forall ls wl,
  NoDup (map dwl_id ls) ->
  In wl ls ->
  find_wl (dwl_id wl) ls = Some wl.
Proof.
  induction ls as [|a ls IH]; intros wl Hnd Hin; simpl in *; [contradiction|].
  inversion Hnd as [|? ? Hnin Hnd']; subst.
  unfold find_wl; simpl.
  destruct Hin as [<- | Hin].
  - rewrite Z.eqb_refl; reflexivity.
  - destruct (Z.eqb (dwl_id a) (dwl_id wl)) eqn:Eeq.
    + apply Z.eqb_eq in Eeq; exfalso; apply Hnin; apply in_map_iff; exists wl; split; [symmetry; exact Eeq | exact Hin].
    + exact (IH wl Hnd' Hin).
Qed.

Lemma find_wr_of_in : forall rs wr,
  NoDup (map dwr_id rs) ->
  In wr rs ->
  find_wr (dwr_id wr) rs = Some wr.
Proof.
  induction rs as [|a rs IH]; intros wr Hnd Hin; simpl in *; [contradiction|].
  inversion Hnd as [|? ? Hnin Hnd']; subst.
  unfold find_wr; simpl.
  destruct Hin as [<- | Hin].
  - rewrite Z.eqb_refl; reflexivity.
  - destruct (Z.eqb (dwr_id a) (dwr_id wr)) eqn:Eeq.
    + apply Z.eqb_eq in Eeq; exfalso; apply Hnin; apply in_map_iff; exists wr; split; [symmetry; exact Eeq | exact Hin].
    + exact (IH wr Hnd' Hin).
Qed.

Lemma find_dle_at_some : forall v off ls e foff,
  find_dle_at v off ls = Some (e, foff) ->
  In e ls /\ dle_var e = v /\ dle_off e <= off < dle_off e + list_hdr_size /\ foff = off - dle_off e.
Proof.
  intros v off ls e foff Hf; unfold find_dle_at in Hf.
  destruct (find _ ls) as [e0|] eqn:Ef; [|discriminate].
  injection Hf as <- <-.
  apply find_some in Ef; destruct Ef as [Hin Hcond].
  repeat rewrite andb_true_iff in Hcond; destruct Hcond as [[Hv Hlo] Hhi].
  apply Z.eqb_eq in Hv; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi.
  repeat split; try assumption; lia.
Qed.

Lemma find_dre_at_some : forall v off rs r foff,
  find_dre_at v off rs = Some (r, foff) ->
  In r rs /\ dre_var r = v /\ dre_off r <= off < dre_off r + list_hdr_size /\ foff = off - dre_off r.
Proof.
  intros v off rs r foff Hf; unfold find_dre_at in Hf.
  destruct (find _ rs) as [r0|] eqn:Ef; [|discriminate].
  injection Hf as <- <-.
  apply find_some in Ef; destruct Ef as [Hin Hcond].
  repeat rewrite andb_true_iff in Hcond; destruct Hcond as [[Hv Hlo] Hhi].
  apply Z.eqb_eq in Hv; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi.
  repeat split; try assumption; lia.
Qed.

Lemma find_dfe_at_some : forall v off fs f foff,
  find_dfe_at v off fs = Some (f, foff) ->
  In f fs /\ dfe_var f = v /\ dfe_off f <= off < dfe_off f + list_item_size /\ foff = off - dfe_off f.
Proof.
  intros v off fs f foff Hf; unfold find_dfe_at in Hf.
  destruct (find _ fs) as [f0|] eqn:Ef; [|discriminate].
  injection Hf as <- <-.
  apply find_some in Ef; destruct Ef as [Hin Hcond].
  repeat rewrite andb_true_iff in Hcond; destruct Hcond as [[Hv Hlo] Hhi].
  apply Z.eqb_eq in Hv; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi.
  repeat split; try assumption; lia.
Qed.

Lemma find_dla_some : forall v al a,
  find_dla v al = Some a -> In a al /\ dla_var a = v.
Proof.
  intros v al a Hf; unfold find_dla in Hf; apply find_some in Hf; destruct Hf as [Hin Heq];
  apply Z.eqb_eq in Heq; split; assumption.
Qed.

Lemma find_dnv_some : forall v ns n,
  find_dnv v ns = Some n -> In n ns /\ dnv_var n = v.
Proof.
  intros v ns n Hf; unfold find_dnv in Hf; apply find_some in Hf; destruct Hf as [Hin Heq];
  apply Z.eqb_eq in Heq; split; assumption.
Qed.

Lemma ptrofs_unsigned_repr_u64 : forall z,
  0 <= z <= u64_max -> Ptrofs.unsigned (Ptrofs.repr z) = z.
Proof.
  intros z Hz; apply Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned, u64_max in *;
  change Ptrofs.modulus with 18446744073709551616; lia.
Qed.

Lemma ptr_var_const_offset_bounds : forall e v d,
  ptr_var_const_offset e = Some (v, d) -> v > 0 /\ 0 <= d <= u64_max.
Proof.
  induction e; intros v0 d H; simpl in H; try discriminate.
  - destruct ty; try discriminate; destruct vol; try discriminate.
    destruct (Z.gtb tid 0) eqn:Hp; [|discriminate]; apply Z.gtb_gt in Hp.
    injection H as <- <-; unfold u64_max; lia.
  - destruct op; try discriminate; destruct e2; try discriminate.
    destruct ty0 as [|sz sg vol0| | | | | | |]; try discriminate.
    destruct sz, sg, vol0; try discriminate.
    destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (btype_eqb (clight_typeof e1) (BTpointer et false) &&
              Z.leb 0 v && Z.leb v i32_max && Z.ltb 0 (btype_elem_size et) && Z.leb (btype_elem_size et) u64_max) eqn:Egd; [|discriminate].
    destruct (ptr_var_const_offset e1) as [[v1 o1]|] eqn:Ee1; [|discriminate].
    destruct (Z.leb 0 (o1 + v * btype_elem_size et) && Z.leb (o1 + v * btype_elem_size et) u64_max) eqn:Ebd; [|discriminate].
    apply andb_true_iff in Ebd; destruct Ebd as [Hlo Hhi]; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
    injection H as <- <-; destruct (IHe1 v1 o1 eq_refl) as [Hv1 _]; split; [exact Hv1 | lia].
  - destruct ty; try discriminate; destruct vol; try discriminate.
    exact (IHe v0 d H).
Qed.

Lemma ptr_var_const_offset_eval : forall ge e0 le m e v d b ofs,
  ptr_var_const_offset e = Some (v, d) ->
  Clight.eval_expr ge e0 le m (to_clight_expr e) (Vptr b ofs) ->
  exists o0,
    Maps.PTree.get (pos_of_z v) le = Some (Vptr b o0) /\
    (Ptrofs.unsigned o0 + d <= u64_max -> Ptrofs.unsigned ofs = Ptrofs.unsigned o0 + d).
Proof.
  intros ge e0 le m; induction e; intros v0 d b ofs Hptr Hev; simpl in Hptr; try discriminate.
  - destruct ty; try discriminate; destruct vol; try discriminate.
    destruct (Z.gtb tid 0) eqn:Hp; [|discriminate]; injection Hptr as <- <-.
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    exists ofs; split; [assumption | intros _; lia].
  - destruct op; try discriminate; destruct e2; try discriminate.
    destruct ty0 as [|sz sg vol0| | | | | | |]; try discriminate.
    destruct sz, sg, vol0; try discriminate.
    destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (btype_eqb (clight_typeof e1) (BTpointer et false) &&
              Z.leb 0 v && Z.leb v i32_max && Z.ltb 0 (btype_elem_size et) && Z.leb (btype_elem_size et) u64_max) eqn:Egd; [|discriminate].
    repeat rewrite andb_true_iff in Egd; destruct Egd as [[[[Htp Hk0] Hkm] Hesz] Hesz_max].
    apply btype_eqb_eq in Htp; apply Z.leb_le in Hk0; apply Z.leb_le in Hkm; apply Z.ltb_lt in Hesz; apply Z.leb_le in Hesz_max.
    destruct (ptr_var_const_offset e1) as [[v1 o1]|] eqn:Ee1; [|discriminate].
    destruct (Z.leb 0 (o1 + v * btype_elem_size et) && Z.leb (o1 + v * btype_elem_size et) u64_max) eqn:Ebd; [|discriminate].
    injection Hptr as <- <-.
    pose proof (ptr_var_const_offset_bounds e1 v1 o1 Ee1) as [_ Ho1_rng].
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr e1) ?v1_,
      Hev2 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?v2_,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr b ofs) |- _ =>
        inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
        rewrite to_clight_expr_typeof, Htp in Hsem;
        simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add in Hsem;
        cbn [to_ctype] in Hsem; unfold Cop.sem_add_ptr_int in Hsem;
        destruct v1_ as [| | | | |b1 ofs1]; simpl in Hsem; try discriminate;
        cbv beta iota zeta in Hsem; injection Hsem as <- <-;
        destruct (IHe1 v1 o1 b1 ofs1 eq_refl Hev1) as [o0 [Hpt Ho1_eq]];
        exists o0; split; [exact Hpt|];
        intro Hsum;
        assert (H1 : Ptrofs.unsigned o0 + o1 <= u64_max) by nia;
        specialize (Ho1_eq H1);
        assert (Hesz_eq : Ctypes.sizeof ge (to_ctype et) = btype_elem_size et)
          by (apply ctype_sizeof_elem_eq; lia);
        rewrite Hesz_eq;
        unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints;
        rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, i32_max in *; change Int.half_modulus with 2147483648; lia);
        rewrite (Ptrofs.unsigned_repr (btype_elem_size et)) by (unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616; lia);
        rewrite (Ptrofs.unsigned_repr v) by (unfold Ptrofs.max_unsigned, u64_max, i32_max in *; change Ptrofs.modulus with 18446744073709551616; lia);
        pose proof (Ptrofs.unsigned_range o0);
        rewrite (Ptrofs.unsigned_repr (btype_elem_size et * v)) by (unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616; nia);
        rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616; nia);
        lia
    end.
  - destruct ty; try discriminate; destruct vol; try discriminate.
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr e) ?v1_,
      Hsc : Cop.sem_cast ?v1_ _ _ _ = Some (Vptr b ofs) |- _ =>
        cbn [to_ctype] in Hsc; unfold Cop.sem_cast, Cop.classify_cast in Hsc;
        destruct (Clight.typeof (to_clight_expr e)) as [| | | | | | | |]; simpl in Hsc;
        change Archi.ptr64 with true in Hsc; simpl in Hsc;
        destruct v1_; try discriminate;
        try (injection Hsc as <- <-; eapply IHe; [exact Hptr | exact Hev1]);
        destruct (Mem.weak_valid_pointer _ _ _); discriminate
    end.
Qed.

(* ========================================================================= *)
(* 2. Valid access and num_items bounds soundness                            *)
(* ========================================================================= *)

Lemma list_field_valid_access : forall bs m hb ho foff elem_ty perm,
  valid_list_hdr bs m (hb, ho) ->
  list_field_valid foff elem_ty = true ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m (chunk_of_btype elem_ty) hb (ho + foff) perm.
Proof.
  intros bs m hb ho foff elem_ty perm Hhdr Hf Hperm.
  destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hf; try discriminate.
  - destruct sz, sg, vol; try discriminate.
    repeat rewrite orb_true_iff in Hf; destruct Hf as [[E | E] | E]; apply Z.eqb_eq in E; subst foff; simpl.
    + exact (valid_list_hdr_access_num bs m hb ho perm Hhdr Hperm).
    + replace (ho + 16) with (ho + list_off_sent + item_off_val) by (unfold list_off_sent, item_off_val; lia).
      exact (valid_item_region_access_val bs m hb (ho + list_off_sent) perm (valid_list_hdr_sentinel _ _ _ _ Hhdr) Hperm).
    + replace (ho + 40) with (ho + list_off_sent + item_off_owner) by (unfold list_off_sent, item_off_owner; lia).
      exact (valid_item_region_access_owner bs m hb (ho + list_off_sent) perm (valid_list_hdr_sentinel _ _ _ _ Hhdr) Hperm).
  - destruct vol; [discriminate|].
    repeat rewrite orb_true_iff in Hf; destruct Hf as [[E | E] | E]; apply Z.eqb_eq in E; subst foff; simpl.
    + exact (valid_list_hdr_access_idx bs m hb ho perm Hhdr Hperm).
    + replace (ho + 24) with (ho + list_off_sent + item_off_next) by (unfold list_off_sent, item_off_next; lia).
      exact (valid_item_region_access_next bs m hb (ho + list_off_sent) perm (valid_list_hdr_sentinel _ _ _ _ Hhdr) Hperm).
    + replace (ho + 32) with (ho + list_off_sent + item_off_prev) by (unfold list_off_sent, item_off_prev; lia).
      exact (valid_item_region_access_prev bs m hb (ho + list_off_sent) perm (valid_list_hdr_sentinel _ _ _ _ Hhdr) Hperm).
Qed.

Lemma item_field_valid_access : forall bs m b off foff elem_ty perm,
  valid_item_region bs m (b, off) ->
  item_field_valid foff elem_ty = true ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m (chunk_of_btype elem_ty) b (off + foff) perm.
Proof.
  intros bs m b off foff elem_ty perm Hreg Hf Hperm.
  destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hf; try discriminate.
  - destruct sz, sg, vol; try discriminate.
    rewrite orb_true_iff in Hf; destruct Hf as [E | E]; apply Z.eqb_eq in E; subst foff; simpl.
    + exact (valid_item_region_access_val bs m b off perm Hreg Hperm).
    + exact (valid_item_region_access_owner bs m b off perm Hreg Hperm).
  - destruct vol; [discriminate|].
    rewrite orb_true_iff in Hf; destruct Hf as [E | E]; apply Z.eqb_eq in E; subst foff; simpl.
    + exact (valid_item_region_access_next bs m b off perm Hreg Hperm).
    + exact (valid_item_region_access_prev bs m b off perm Hreg Hperm).
Qed.

Theorem dlist_ptr_valid_access_sound : forall ge e0 le m bs dls ptr elem_ty b ofs perm,
  gamma_dlist_state bs le m dls ->
  dlist_ptr_valid_access dls ptr elem_ty = true ->
  Clight.eval_expr ge e0 le m (to_clight_expr ptr) (Vptr b ofs) ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) perm.
Proof.
  intros ge e0 le m bs dls ptr elem_ty b ofs perm [w Hw] Hacc Hev Hperm.
  destruct Hw as [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn _]]]]]]]]]].
  unfold dlist_ptr_valid_access in Hacc.
  destruct (ptr_var_const_offset ptr) as [[v off]|] eqn:Eptr; [|discriminate].
  destruct (ptr_var_const_offset_eval ge e0 le m ptr v off b ofs Eptr Hev) as [o0 [Hpt0 Hofs]].
  destruct (find_dle_at v off (dl_lists dls)) as [[e foff]|] eqn:Ede.
  - apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng Efoff]]]; subst v foff.
    destruct (Hdl e Hine) as [_ [Heo [wl [o1 [Hfw [Hpt1 [Ho1 _]]]]]]].
    rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
    destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
    destruct (Hwl wl Hinw) as [[Hhdr _] _].
    destruct Hhdr as [H0 [Hle [Hbm [Hal Hrp]]]].
    assert (Hbound : Ptrofs.unsigned o0 + off <= u64_max) by (unfold list_hdr_size in *; lia).
    rewrite (Hofs Hbound).
    replace (Ptrofs.unsigned o0 + off) with (dwl_off wl + (off - dle_off e)) by lia.
    eapply list_field_valid_access; [split; [exact H0 | split; [exact Hle | split; [exact Hbm | split; [exact Hal | exact Hrp]]]] | exact Hacc | exact Hperm].
  - destruct (find_dre_at v off (dl_raws dls)) as [[r foff]|] eqn:Edr.
    + apply find_dre_at_some in Edr; destruct Edr as [Hinr [Ev [Hrng Efoff]]]; subst v foff.
      destruct (Hdr r Hinr) as [_ [Hro [wr [o1 [Hfw [Hpt1 Ho1]]]]]].
      rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
      destruct (find_wr_in _ _ _ Hfw) as [Hinw _].
      pose proof (Hwr wr Hinw) as Hhdr; destruct Hhdr as [H0 [Hle [Hbm [Hal Hrp]]]].
      assert (Hbound : Ptrofs.unsigned o0 + off <= u64_max) by (unfold list_hdr_size in *; lia).
      rewrite (Hofs Hbound).
      replace (Ptrofs.unsigned o0 + off) with (dwr_off wr + (off - dre_off r)) by lia.
      eapply list_field_valid_access; [split; [exact H0 | split; [exact Hle | split; [exact Hbm | split; [exact Hal | exact Hrp]]]] | exact Hacc | exact Hperm].
    + destruct (find_dfe_at v off (dl_frees dls)) as [[f foff]|] eqn:Edf.
      * apply find_dfe_at_some in Edf; destruct Edf as [Hinf [Ev [Hrng Efoff]]]; subst v foff.
        destruct (Hdf f Hinf) as [_ [Hfo [wf [o1 [Hfw [Hpt1 Ho1]]]]]].
        rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
        destruct (find_wr_in _ _ _ Hfw) as [Hinw _].
        pose proof (Hwf wf Hinw) as Hreg; destruct Hreg as [H0 [Hle [Hbm [Hal Hrp]]]].
        assert (Hbound : Ptrofs.unsigned o0 + off <= u64_max) by (unfold list_item_size in *; lia).
        rewrite (Hofs Hbound).
        replace (Ptrofs.unsigned o0 + off) with (dwr_off wf + (off - dfe_off f)) by lia.
        eapply item_field_valid_access; [split; [exact H0 | split; [exact Hle | split; [exact Hbm | split; [exact Hal | exact Hrp]]]] | exact Hacc | exact Hperm].
      * destruct (find_dla v (dl_aliases dls)) as [a|] eqn:Eda.
        -- apply find_dla_some in Eda; destruct Eda as [Hina Ev]; subst v.
           destruct (Hda a Hina) as [_ [lid [wl [_ [Hfw [Hpt1 _]]]]]].
           rewrite Hpt0 in Hpt1; injection Hpt1 as -> ->.
           destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
           destruct (Hwl wl Hinw) as [[Hhdr _] _].
           destruct Hhdr as [H0 [Hle [Hbm [Hal Hrp]]]].
           assert (Hoff_ub : off <= 40)
             by (destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hacc; try discriminate;
                 [destruct sz, sg, vol; try discriminate; repeat rewrite orb_true_iff in Hacc;
                  destruct Hacc as [[E | E] | E]; apply Z.eqb_eq in E; lia
                 |destruct vol; try discriminate; repeat rewrite orb_true_iff in Hacc;
                  destruct Hacc as [[E | E] | E]; apply Z.eqb_eq in E; lia]).
           rewrite ptrofs_unsigned_repr_u64 in Hofs by (unfold list_hdr_size in *; lia).
           rewrite Hofs by (unfold list_hdr_size in *; lia).
           eapply list_field_valid_access; [split; [exact H0 | split; [exact Hle | split; [exact Hbm | split; [exact Hal | exact Hrp]]]] | exact Hacc | exact Hperm].
        -- destruct (find_dnv v (dl_nodes dls)) as [n|] eqn:Edn.
           ++ apply find_dnv_some in Edn; destruct Edn as [Hinn Ev]; subst v.
              destruct (Hdn n Hinn) as [_ [lid [wl [nd [_ [Hfw [Hinr [Hpt1 _]]]]]]]].
              rewrite Hpt0 in Hpt1; injection Hpt1 as -> ->.
              destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
              destruct (Hwl wl Hinw) as [Hgeom _].
              assert (Hin_ring : In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl))
                by (destruct (dnv_non_sent n); [right; exact Hinr | exact Hinr]).
              pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ nd Hgeom Hin_ring) as Hreg.
              destruct nd as [nb no]; simpl in *; destruct Hreg as [H0 [Hle [Hbm [Hal Hrp]]]].
              assert (Hoff_ub : off <= 24)
                by (destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hacc; try discriminate;
                    [destruct sz, sg, vol; try discriminate; rewrite orb_true_iff in Hacc; destruct Hacc as [E | E]; apply Z.eqb_eq in E; lia
                    |destruct vol; try discriminate; rewrite orb_true_iff in Hacc; destruct Hacc as [E | E]; apply Z.eqb_eq in E; lia]).
              rewrite ptrofs_unsigned_repr_u64 in Hofs by (unfold list_item_size in *; lia).
              rewrite Hofs by (unfold list_item_size in *; lia).
              eapply item_field_valid_access; [split; [exact H0 | split; [exact Hle | split; [exact Hbm | split; [exact Hal | exact Hrp]]]] | exact Hacc | exact Hperm].
           ++ assert (Hnode_hit : exists nd wl,
                        In wl (dw_lists w) /\
                        In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) /\
                        Maps.PTree.get (pos_of_z v) le = Some (Vptr (fst nd) (Ptrofs.repr (snd nd))) /\
                        item_field_valid off elem_ty = true).
              { destruct (dl_phase dls); try discriminate.
                - destruct (z_in_list v p_vars || z_in_list v n_vars) eqn:Ein; [|discriminate].
                  destruct Hph as [wl [wf [k [Hfw [_ [_ [Hk [Hpvs [Hnvs _]]]]]]]]].
                  destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
                  rewrite orb_true_iff in Ein; destruct Ein as [Ep | En]; apply z_in_list_true_iff in Ep + apply z_in_list_true_iff in En.
                  + destruct (Hpvs v Ep) as [_ Hptv]; eexists _, wl; split; [exact Hinw | split; [|split; [exact Hptv | exact Hacc]]]; apply nth_In; exact Hk.
                  + destruct (Hnvs v En) as [_ Hptv]; eexists _, wl; split; [exact Hinw | split; [|split; [exact Hptv | exact Hacc]]];
                    unfold ring_next; apply nth_In; apply ring_next_idx_lt; simpl; lia.
                - destruct (z_in_list v item_vars || z_in_list v p_vars || z_in_list v n_vars) eqn:Ein; [|discriminate].
                  destruct Hph as [wl [k [Hfw [Hk [Hivs [Hpvs [Hnvs _]]]]]]].
                  destruct (find_wl_in _ _ _ Hfw) as [Hinw _].
                  repeat rewrite orb_true_iff in Ein; destruct Ein as [[Ei | Ep] | En].
                  + apply z_in_list_true_iff in Ei; destruct (Hivs v Ei) as [_ Hptv];
                    eexists _, wl; split; [exact Hinw | split; [|split; [exact Hptv | exact Hacc]]]; apply nth_In; lia.
                  + apply z_in_list_true_iff in Ep; destruct (Hpvs v Ep) as [_ Hptv];
                    eexists _, wl; split; [exact Hinw | split; [|split; [exact Hptv | exact Hacc]]]; unfold ring_prev; apply nth_In; apply ring_prev_idx_lt; simpl; lia.
                  + apply z_in_list_true_iff in En; destruct (Hnvs v En) as [_ Hptv];
                    eexists _, wl; split; [exact Hinw | split; [|split; [exact Hptv | exact Hacc]]]; unfold ring_next; apply nth_In; apply ring_next_idx_lt; simpl; lia. }
              destruct Hnode_hit as [[nb no] [wl [Hinw [Hinr [Hpt1 Hifv]]]]].
              simpl in Hpt1; rewrite Hpt0 in Hpt1; injection Hpt1 as -> ->.
              destruct (Hwl wl Hinw) as [Hgeom _].
              pose proof (valid_dlist_ring_item_valid _ _ _ _ _ _ (nb, no) Hgeom Hinr) as [H0 [Hle [Hbm [Hal Hrp]]]].
              assert (Hoff_ub : off <= 24)
                by (destruct elem_ty as [|sz sg vol| | |et vol| | | |]; simpl in Hifv; try discriminate;
                    [destruct sz, sg, vol; try discriminate; rewrite orb_true_iff in Hifv; destruct Hifv as [E | E]; apply Z.eqb_eq in E; lia
                    |destruct vol; try discriminate; rewrite orb_true_iff in Hifv; destruct Hifv as [E | E]; apply Z.eqb_eq in E; lia]).
              rewrite ptrofs_unsigned_repr_u64 in Hofs by (unfold list_item_size in *; lia).
              rewrite Hofs by (unfold list_item_size in *; lia).
              eapply item_field_valid_access; [split; [exact H0 | split; [exact Hle | split; [exact Hbm | split; [exact Hal | exact Hrp]]]] | exact Hifv | exact Hperm].
Qed.

Theorem dlist_load_u32_bounds_sound : forall ge e0 le m bs dls ptr elem_ty b ofs vl lo hi,
  gamma_dlist_state bs le m dls ->
  dlist_load_u32_bounds dls ptr elem_ty = Some (lo, hi) ->
  Clight.eval_expr ge e0 le m (to_clight_expr ptr) (Vptr b ofs) ->
  Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some vl ->
  exists n_i, vl = Vint n_i /\ lo <= Int.unsigned n_i <= hi.
Proof.
  intros ge e0 le m bs dls ptr elem_ty b ofs vl lo hi [w Hw] Hbnd Hev Hld.
  destruct Hw as [Hdisj [Hwl [_ [_ [Hph [Hdl _]]]]]].
  unfold dlist_load_u32_bounds in Hbnd.
  destruct elem_ty as [|sz sg vol| | | | | | |]; try discriminate; destruct sz, sg, vol; try discriminate.
  destruct (ptr_var_const_offset ptr) as [[v off]|] eqn:Eptr; [|discriminate].
  destruct (find_dle_at v off (dl_lists dls)) as [[e foff]|] eqn:Ede; [|discriminate].
  destruct foff; try discriminate.
  apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng E0]]]; subst v.
  destruct (Hdl e Hine) as [_ [Heo [wl [o1 [Hfw [Hpt1 [Ho1 [Hhi1 [Hhi2 _]]]]]]]]].
  destruct (ptr_var_const_offset_eval ge e0 le m ptr (dle_var e) off b ofs Eptr Hev) as [o0 [Hpt0 Hofs]].
  rewrite Hpt0 in Hpt1; injection Hpt1 as Eb Eo; subst b o1.
  destruct (find_wl_in _ _ _ Hfw) as [Hinw Hidw].
  destruct (Hwl wl Hinw) as [[Hhdr [_ [_ [_ [_ [Hlen _]]]]]] Hlnks].
  destruct Hhdr as [H0 [Hle [Hbm _]]].
  assert (Hofs_eq : Ptrofs.unsigned ofs = dwl_off wl + list_off_num)
    by (unfold list_off_num, list_hdr_size in *; rewrite Hofs by lia; lia).
  simpl in Hld; rewrite Hofs_eq in Hld.
  destruct (dl_phase dls) eqn:Eph.
  - injection Hbnd as <- <-.
    destruct (Hlnks ltac:(discriminate)) as [_ [[n_i [Hldn Hnu]] _]].
    rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
  - injection Hbnd as <- <-.
    destruct (Hlnks ltac:(discriminate)) as [_ [[n_i [Hldn Hnu]] _]].
    rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
  - destruct w_num.
    + destruct (Z.eqb lid (dle_id e)) eqn:Elid; injection Hbnd as <- <-.
      * apply Z.eqb_eq in Elid.
        destruct Hph as [wl0 [_ [_ [Hfw0 [_ [Hhi0 [_ [_ [_ [_ [[n_i [Hldn Hnu]] _]]]]]]]]]]].
        destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
        assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
      * apply Z.eqb_neq in Elid.
        destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn Hnu]] _]].
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
    + injection Hbnd as <- <-.
      destruct (Z.eq_dec lid (dwl_id wl)) as [Heql | Hnel].
      * destruct Hph as [wl0 [_ [_ [Hfw0 [_ [Hhi0 [_ [_ [_ [_ [[n_i [Hldn Hnu]] _]]]]]]]]]]].
        destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
        assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
      * destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn Hnu]] _]].
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
  - destruct w_num.
    + injection Hbnd as <- <-.
      destruct (Z.eq_dec lid (dwl_id wl)) as [Heql | Hnel].
      * destruct Hph as [wl0 [k [Hfw0 [Hk [_ [_ [_ [_ [[n_i [Hldn Hnu]] _]]]]]]]]].
        destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
        assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | cbv zeta in Hk; simpl in Hk; change (@length (block * Z) (dwl_xs wl)) with (@length node_addr (dwl_xs wl)) in Hk; lia].
      * destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn Hnu]] _]].
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
    + destruct (Z.eqb lid (dle_id e)) eqn:Elid; injection Hbnd as <- <-.
      * apply Z.eqb_eq in Elid.
        destruct Hph as [wl0 [k [Hfw0 [Hk [_ [_ [_ [_ [[n_i [Hldn Hnu]] _]]]]]]]]].
        destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
        assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | cbv zeta in Hk; simpl in Hk; change (@length (block * Z) (dwl_xs wl)) with (@length node_addr (dwl_xs wl)) in Hk; lia].
      * apply Z.eqb_neq in Elid.
        destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n_i [Hldn Hnu]] _]].
        rewrite Hldn in Hld; injection Hld as <-; exists n_i; split; [reflexivity | lia].
Qed.

(* ========================================================================= *)
(* 3. Variable kill and lattice entailment soundness                         *)
(* ========================================================================= *)

Lemma kill_dlist_var_world_sound : forall bs le m dls w dst v,
  dst > 0 ->
  gamma_dlist_world bs le m dls w ->
  gamma_dlist_world bs (Maps.PTree.set (pos_of_z dst) v le) m (kill_dlist_var dst dls) w.
Proof.
  intros bs le m dls w dst v Hdst [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]].
  unfold gamma_dlist_world, kill_dlist_var; simpl.
  assert (Hph_id : phase_active_lid (match dl_phase dls with
    | DPNone => DPNone
    | DPInit r a b c d => DPInit r a b c d
    | DPInsert l f pvs nvs a b c d e =>
        DPInsert l f (filter (fun x => negb (Z.eqb x dst)) pvs) (filter (fun x => negb (Z.eqb x dst)) nvs) a b c d e
    | DPRemove l ivs pvs nvs a b c d e =>
        DPRemove l (filter (fun x => negb (Z.eqb x dst)) ivs) (filter (fun x => negb (Z.eqb x dst)) pvs)
                 (filter (fun x => negb (Z.eqb x dst)) nvs) a b c d e
    end) = phase_active_lid (dl_phase dls)) by (destruct (dl_phase dls); reflexivity).
  split; [exact Hdisj | split; [rewrite Hph_id; exact Hwl | split; [exact Hwr | split; [exact Hwf | split]]]].
  - destruct (dl_phase dls); try exact Hph.
    + destruct Hph as [wl [wf [k [H1 [H2 [H3 [H4 [Hpvs [Hnvs Hrest]]]]]]]]].
      exists wl, wf, k; split; [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | split; [|split; [|exact Hrest]]]]]].
      * intros x Hin; apply filter_In in Hin; destruct Hin as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
        destruct (Hpvs x Hinx) as [Hx Hpt]; split; [exact Hx | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt].
      * intros x Hin; apply filter_In in Hin; destruct Hin as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
        destruct (Hnvs x Hinx) as [Hx Hpt]; split; [exact Hx | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt].
    + destruct Hph as [wl [k [H1 [H2 [Hivs [Hpvs [Hnvs Hrest]]]]]]].
      exists wl, k; split; [exact H1 | split; [exact H2 | split; [|split; [|split; [|exact Hrest]]]]].
      * intros x Hin; apply filter_In in Hin; destruct Hin as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
        destruct (Hivs x Hinx) as [Hx Hpt]; split; [exact Hx | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt].
      * intros x Hin; apply filter_In in Hin; destruct Hin as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
        destruct (Hpvs x Hinx) as [Hx Hpt]; split; [exact Hx | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt].
      * intros x Hin; apply filter_In in Hin; destruct Hin as [Hinx Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
        destruct (Hnvs x Hinx) as [Hx Hpt]; split; [exact Hx | rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt].
  - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
    + intros e Hin; apply filter_In in Hin; destruct Hin as [Hine Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hdl e Hine) as [Hv [Ho [wl [o [Hfw [Hpt Hrest]]]]]].
      split; [exact Hv | split; [exact Ho | exists wl, o; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hfw | split; [exact Hpt | exact Hrest]]]].
    + intros a Hin; apply filter_In in Hin; destruct Hin as [Hina Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hda a Hina) as [Hv [lid [wl [Hinl [Hfw [Hpt Hne2]]]]]].
      split; [exact Hv|]; exists lid, wl; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hinl | split; [exact Hfw | split; [exact Hpt | exact Hne2]]].
    + intros r Hin; apply filter_In in Hin; destruct Hin as [Hinr Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hdr r Hinr) as [Hv [Ho [wr [o [Hfw [Hpt Ho']]]]]].
      split; [exact Hv | split; [exact Ho | exists wr, o; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hfw | split; [exact Hpt | exact Ho']]]].
    + intros f Hin; apply filter_In in Hin; destruct Hin as [Hinf Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hdf f Hinf) as [Hv [Ho [wf [o [Hfw [Hpt Ho']]]]]].
      split; [exact Hv | split; [exact Ho | exists wf, o; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hfw | split; [exact Hpt | exact Ho']]]].
    + intros nv Hin; apply filter_In in Hin; destruct Hin as [Hinn Hne]; apply andb_true_iff in Hne;
      destruct Hne as [Hne1 Hne2]; apply negb_true_iff, Z.eqb_neq in Hne1; apply negb_true_iff, Z.eqb_neq in Hne2.
      destruct (Hdn nv Hinn) as [Hv [lid [wl [nd [Hinl [Hfw [Hinr [Hpt1 Hpt2]]]]]]]].
      split; [exact Hv|]; exists lid, wl, nd; split; [exact Hinl | split; [exact Hfw | split; [exact Hinr | split]]].
      * rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt1.
      * intro Hav; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact (Hpt2 Hav).
    + intros lid pv nv Hin; apply filter_In in Hin; destruct Hin as [Hina Hne]; apply andb_true_iff in Hne;
      destruct Hne as [Hne1 Hne2]; apply negb_true_iff, Z.eqb_neq in Hne1; apply negb_true_iff, Z.eqb_neq in Hne2.
      destruct (Hadj lid pv nv Hina) as [Hp [Hn [wl [k [Hfw [Hk [Hptp Hptn]]]]]]].
      split; [exact Hp | split; [exact Hn | exists wl, k; split; [exact Hfw | split; [exact Hk | split]]]];
      rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); assumption.
    + intros x lid Hin; apply filter_In in Hin; destruct Hin as [Hini Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hidx x lid Hini) as [Hx [wl [idx_nd [Hfw [Hld Hpt]]]]].
      split; [exact Hx|]; exists wl, idx_nd; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hfw | split; [exact Hld | exact Hpt]].
    + intros x lid delta Hin; apply filter_In in Hin; destruct Hin as [Hini Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hnum x lid delta Hini) as [Hx [Hdlta [wl [n_i [Hfw [Hld [Hbd Hpt]]]]]]].
      split; [exact Hx|]; split; [exact Hdlta|]; exists wl, n_i; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hfw | split; [exact Hld | split; [exact Hbd | exact Hpt]]].
    + intros x av Hin; apply filter_In in Hin; destruct Hin as [Hini Hne]; apply andb_true_iff in Hne;
      destruct Hne as [Hne1 Hne2]; apply negb_true_iff, Z.eqb_neq in Hne1; apply negb_true_iff, Z.eqb_neq in Hne2.
      destruct (Hnuma x av Hini) as [Hx [Hav [lid [wl [n_i [Hfw [Hpt1 [Hld Hpt2]]]]]]]].
      split; [exact Hx | split; [exact Hav | exists lid, wl, n_i; split; [exact Hfw | split; [|split; [exact Hld |]]]]].
      * rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt1.
      * rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt2.
    + intros x lo hi Hin; apply filter_In in Hin; destruct Hin as [Hinf Hne]; apply negb_true_iff, Z.eqb_neq in Hne.
      destruct (Hfrm x lo hi Hinf) as [Hx [Hlohi [b [Hpt Hrest]]]].
      split; [exact Hx|]; split; [exact Hlohi|]; exists b; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hpt | exact Hrest].
Qed.

Theorem dlist_state_le_sound : forall bs le m d1 d2,
  dlist_state_le d1 d2 = true ->
  gamma_dlist_state bs le m d1 ->
  gamma_dlist_state bs le m d2.
Proof.
  intros bs le m d1 d2 Hle [w [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]]].
  unfold dlist_state_le in Hle; repeat rewrite andb_true_iff in Hle.
  destruct Hle as [[[[[[[[[[Hple Hll] Hal] Hrl] Hfl] Hnl] Hadjl] Hidxl] Hnuml] Hnumal] Hfrml].
  exists w; unfold gamma_dlist_world.
  assert (Hph_eq : phase_active_lid (dl_phase d2) = phase_active_lid (dl_phase d1)).
  { destruct (dl_phase d1), (dl_phase d2); simpl in Hple; try discriminate; try reflexivity.
    - repeat rewrite andb_true_iff in Hple; destruct Hple as [[[[[[[[El _] _] _] _] _] _] _] _];
      apply Z.eqb_eq in El; simpl; rewrite El; reflexivity.
    - repeat rewrite andb_true_iff in Hple; destruct Hple as [[[[[[[[El _] _] _] _] _] _] _] _];
      apply Z.eqb_eq in El; simpl; rewrite El; reflexivity. }
  split; [exact Hdisj | split; [rewrite Hph_eq; exact Hwl | split; [exact Hwr | split; [exact Hwf | split]]]].
  - destruct (dl_phase d1), (dl_phase d2); simpl in Hple; try discriminate; try exact Hph.
    + repeat rewrite andb_true_iff in Hple; destruct Hple as [[[[Er Ea] Eb] Ec] Ed]; apply Z.eqb_eq in Er; subst.
      destruct Hph as [wr [Hfw [Ha [Hb [Hc Hd]]]]]; exists wr; repeat split; try exact Hfw;
      [intro H; apply Ha; rewrite H in Ea; destruct b_idx; simpl in Ea; congruence
      |intro H; apply Hb; rewrite H in Eb; destruct b_nxt; simpl in Eb; congruence
      |intro H; apply Hc; rewrite H in Ec; destruct b_prv; simpl in Ec; congruence
      |intro H; apply Hd; rewrite H in Ed; destruct b_num; simpl in Ed; congruence].
    + repeat rewrite andb_true_iff in Hple; destruct Hple as [[[[[[[[El Ef] Hp] Hn] Ha] Hb] Hc] Hd] He].
      apply Z.eqb_eq in El; apply Z.eqb_eq in Ef; apply Bool.eqb_prop in Hc; apply Bool.eqb_prop in Hd; apply Bool.eqb_prop in He; subst.
      destruct Hph as [wl [wf [k [H1 [H2 [H3 [H4 [Hpvs [Hnvs [H5 [H6 [H7 [H8 H9]]]]]]]]]]]]].
      exists wl, wf, k; split; [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | split; [|split; [|split; [exact H5 | split; [exact H6 | split; [|split; [|exact H9]]]]]]]]]].
      * intros x Hx; apply Hpvs; eapply subset_z_sound; eassumption.
      * intros x Hx; apply Hnvs; eapply subset_z_sound; eassumption.
      * intro H; apply H7; rewrite H in Ha; destruct w_new_nxt; simpl in Ha; congruence.
      * intro H; apply H8; rewrite H in Hb; destruct w_new_prv; simpl in Hb; congruence.
    + repeat rewrite andb_true_iff in Hple; destruct Hple as [[[[[[[[El Hi] Hp] Hn] Ha] Hb] Hc] Hd] He].
      apply Z.eqb_eq in El; apply Bool.eqb_prop in Ha; apply Bool.eqb_prop in Hb; apply Bool.eqb_prop in He; subst.
      destruct Hph as [wl [k [H1 [H2 [Hivs [Hpvs [Hnvs [[idx_nd [Hi1 [Hi2 Hi3]]] [H6 [H7 H8]]]]]]]]]].
      exists wl, k; split; [exact H1 | split; [exact H2 | split; [|split; [|split; [|split; [|split; [exact H6 | split; [|exact H8]]]]]]]].
      * intros x Hx; apply Hivs; eapply subset_z_sound; eassumption.
      * intros x Hx; apply Hpvs; eapply subset_z_sound; eassumption.
      * intros x Hx; apply Hnvs; eapply subset_z_sound; eassumption.
      * exists idx_nd; repeat split; try assumption; intro H; apply Hi2; rewrite H in Hc; destruct idx_safe; simpl in Hc; congruence.
      * intro H; apply H7; rewrite H in Hd; destruct item_cleared; simpl in Hd; congruence.
  - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
    + intros e2 Hin; rewrite forallb_forall in Hll; specialize (Hll e2 Hin); rewrite existsb_exists in Hll.
      destruct Hll as [e1 [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[[[[E1 E2] E3] Hhi1] Hhi2] Hne].
      apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; apply Z.eqb_eq in E3; apply Z.leb_le in Hhi1; apply Z.leb_le in Hhi2.
      destruct (Hdl e1 Hin1) as [Hv [Ho [wl [o [Hfw [Hpt [Ho1 [Hhi0 [_ Hne1]]]]]]]]].
      rewrite <- E1, <- E2, <- E3; repeat split; try assumption; exists wl, o; repeat split; try assumption; try lia.
      intro H; apply Hne1; rewrite H in Hne; destruct (dle_nonempty e1); simpl in Hne; congruence.
    + intros a2 Hin; rewrite forallb_forall in Hal; specialize (Hal a2 Hin); rewrite existsb_exists in Hal.
      destruct Hal as [a1 [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[Ev Hsub] Hne].
      apply Z.eqb_eq in Ev; destruct (Hda a1 Hin1) as [Hv [lid [wl [Hinl [Hfw [Hpt Hne1]]]]]].
      rewrite <- Ev; split; [exact Hv|]; exists lid, wl; repeat split; try assumption.
      * eapply subset_z_sound; eassumption.
      * intro H; apply Hne1; rewrite H in Hne; destruct (dla_nonempty a1); simpl in Hne; congruence.
    + intros r2 Hin; rewrite forallb_forall in Hrl; specialize (Hrl r2 Hin); rewrite existsb_exists in Hrl.
      destruct Hrl as [r1 [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[E1 E2] E3].
      apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; apply Z.eqb_eq in E3.
      destruct (Hdr r1 Hin1) as [Hv [Ho [wr [o [Hfw [Hpt Ho1]]]]]].
      rewrite <- E1, <- E2, <- E3; repeat split; try assumption; exists wr, o; repeat split; assumption.
    + intros f2 Hin; rewrite forallb_forall in Hfl; specialize (Hfl f2 Hin); rewrite existsb_exists in Hfl.
      destruct Hfl as [f1 [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[E1 E2] E3].
      apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; apply Z.eqb_eq in E3.
      destruct (Hdf f1 Hin1) as [Hv [Ho [wf [o [Hfw [Hpt Ho1]]]]]].
      rewrite <- E1, <- E2, <- E3; repeat split; try assumption; exists wf, o; repeat split; assumption.
    + intros n2 Hin; rewrite forallb_forall in Hnl; specialize (Hnl n2 Hin); rewrite existsb_exists in Hnl.
      destruct Hnl as [n1 [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[[Ev Hsub] Hns] Hav].
      apply Z.eqb_eq in Ev; destruct (Hdn n1 Hin1) as [Hv [lid [wl [nd [Hinl [Hfw [Hinr [Hpt1 Hpt2]]]]]]]].
      rewrite <- Ev; split; [exact Hv|]; exists lid, wl, nd; repeat split; try assumption.
      * eapply subset_z_sound; eassumption.
      * destruct (dnv_non_sent n2), (dnv_non_sent n1); simpl in Hns; try discriminate; try exact Hinr; right; exact Hinr.
      * intro Hpos; rewrite orb_true_iff in Hav; destruct Hav as [E0 | Eeq];
        [apply Z.eqb_eq in E0; lia | apply Z.eqb_eq in Eeq; rewrite <- Eeq; apply Hpt2; lia].
    + intros lid pv nv Hin; rewrite forallb_forall in Hadjl; specialize (Hadjl (lid, pv, nv) Hin); rewrite existsb_exists in Hadjl.
      destruct Hadjl as [[[l1 p1] n1] [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[E1 E2] E3].
      apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; apply Z.eqb_eq in E3; subst; exact (Hadj _ _ _ Hin1).
    + intros x lid Hin; rewrite forallb_forall in Hidxl; specialize (Hidxl (x, lid) Hin); rewrite existsb_exists in Hidxl.
      destruct Hidxl as [[v1 l1] [Hin1 Hc]]; rewrite andb_true_iff in Hc; destruct Hc as [E1 E2].
      apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; subst; exact (Hidx _ _ Hin1).
    + intros x lid d Hin; rewrite forallb_forall in Hnuml; specialize (Hnuml (x, lid, d) Hin); rewrite existsb_exists in Hnuml.
      destruct Hnuml as [[[v1 l1] dl1] [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[E1 E2] E3].
      apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; apply Z.eqb_eq in E3; subst; exact (Hnum _ _ _ Hin1).
    + intros x av Hin; rewrite forallb_forall in Hnumal; specialize (Hnumal (x, av) Hin); rewrite existsb_exists in Hnumal.
      destruct Hnumal as [[v1 a1] [Hin1 Hc]]; rewrite andb_true_iff in Hc; destruct Hc as [E1 E2].
      apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; subst; exact (Hnuma _ _ Hin1).
    + intros x lo hi Hin; rewrite forallb_forall in Hfrml; specialize (Hfrml (x, lo, hi) Hin); rewrite existsb_exists in Hfrml.
      destruct Hfrml as [[[v1 lo1] hi1] [Hin1 Hc]]; repeat rewrite andb_true_iff in Hc; destruct Hc as [[[Ev Hlo] Hhi] Hord].
      apply Z.eqb_eq in Ev; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi; apply Z.leb_le in Hord; subst.
      destruct (Hfrm _ _ _ Hin1) as [Hv1 [Hlo1 [b [Hpt [Fl [Fr Ff]]]]]].
      split; [exact Hv1|]; split; [lia|]; exists b; split; [exact Hpt | split; [|split]].
      * intros wl0 Hinw; destruct (Fl wl0 Hinw) as [Hh Hxs]; split;
        [eapply region_disj_sub; [exact Hh | lia | lia | lia | lia]
        |intros nd Hnd; eapply region_disj_sub; [exact (Hxs nd Hnd) | lia | lia | lia | lia]].
      * intros wr0 Hinw; eapply region_disj_sub; [exact (Fr wr0 Hinw) | lia | lia | lia | lia].
      * intros wf0 Hinw; eapply region_disj_sub; [exact (Ff wf0 Hinw) | lia | lia | lia | lia].
Qed.

(* ========================================================================= *)
(* 4. Set, load, branch-cmp, and alloc transfer soundness                    *)
(* ========================================================================= *)

Lemma ptr_var_const_offset_eval_total : forall ge e0 le m e v d b0 o0 rv,
  ptr_var_const_offset e = Some (v, d) ->
  Maps.PTree.get (pos_of_z v) le = Some (Vptr b0 o0) ->
  Clight.eval_expr ge e0 le m (to_clight_expr e) rv ->
  Ptrofs.unsigned o0 + d <= u64_max ->
  rv = Vptr b0 (Ptrofs.repr (Ptrofs.unsigned o0 + d)).
Proof.
  intros ge e0 le m; induction e; intros v0 d b0 o0 rv Hptr Hpt Hev Hmax; simpl in Hptr; try discriminate.
  - destruct ty; try discriminate; destruct vol; try discriminate.
    destruct (Z.gtb tid 0) eqn:Hp; [|discriminate]; injection Hptr as <- <-.
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with H : Maps.PTree.get (pos_of_z tid) le = Some rv |- _ =>
      rewrite Hpt in H; injection H as <-; f_equal; rewrite Z.add_0_r, Ptrofs.repr_unsigned; reflexivity end.
  - destruct op; try discriminate; destruct e2; try discriminate.
    destruct ty0 as [|sz sg vol0| | | | | | |]; try discriminate; destruct sz, sg, vol0; try discriminate.
    destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (btype_eqb (clight_typeof e1) (BTpointer et false) &&
              Z.leb 0 v && Z.leb v i32_max && Z.ltb 0 (btype_elem_size et) && Z.leb (btype_elem_size et) u64_max) eqn:Egd; [|discriminate].
    repeat rewrite andb_true_iff in Egd; destruct Egd as [[[[Htp Hk0] Hkm] Hesz] Hesz_max].
    apply btype_eqb_eq in Htp; apply Z.leb_le in Hk0; apply Z.leb_le in Hkm; apply Z.ltb_lt in Hesz; apply Z.leb_le in Hesz_max.
    destruct (ptr_var_const_offset e1) as [[v1 o1]|] eqn:Ee1; [|discriminate].
    destruct (Z.leb 0 (o1 + v * btype_elem_size et) && Z.leb (o1 + v * btype_elem_size et) u64_max) eqn:Ebd; [|discriminate].
    injection Hptr as <- <-.
    pose proof (ptr_var_const_offset_bounds e1 v1 o1 Ee1) as [_ Ho1_rng].
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr e1) ?v1_,
      Hev2 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?v2_,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some rv |- _ =>
        inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
        assert (Hv1_eq : v1_ = Vptr b0 (Ptrofs.repr (Ptrofs.unsigned o0 + o1)))
          by (eapply IHe1; [exact eq_refl | exact Hpt | exact Hev1 | nia]);
        subst v1_;
        rewrite to_clight_expr_typeof, Htp in Hsem;
        simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add in Hsem;
        cbn [to_ctype] in Hsem; unfold Cop.sem_add_ptr_int in Hsem; simpl in Hsem;
        cbv beta iota zeta in Hsem; injection Hsem as <-; f_equal;
        assert (Hesz_eq : Ctypes.sizeof ge (to_ctype et) = btype_elem_size et)
          by (apply ctype_sizeof_elem_eq; lia);
        rewrite Hesz_eq;
        pose proof (Ptrofs.unsigned_range o0);
        unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_ints;
        rewrite Int.signed_repr by (unfold Int.min_signed, Int.max_signed, i32_max in *; change Int.half_modulus with 2147483648; lia);
        rewrite (Ptrofs.unsigned_repr (Ptrofs.unsigned o0 + o1)) by (unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616; nia);
        rewrite (Ptrofs.unsigned_repr (btype_elem_size et)) by (unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616; lia);
        rewrite (Ptrofs.unsigned_repr v) by (unfold Ptrofs.max_unsigned, u64_max, i32_max in *; change Ptrofs.modulus with 18446744073709551616; lia);
        rewrite (Ptrofs.unsigned_repr (btype_elem_size et * v)) by (unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616; nia);
        f_equal; lia
    end.
  - destruct ty; try discriminate; destruct vol; try discriminate.
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr e) ?v1_,
      Hsc : Cop.sem_cast ?v1_ _ _ _ = Some rv |- _ =>
        assert (Hv1_eq : v1_ = Vptr b0 (Ptrofs.repr (Ptrofs.unsigned o0 + d)))
          by (eapply IHe; [exact Hptr | exact Hpt | exact Hev1 | exact Hmax]);
        subst v1_;
        cbn [to_ctype] in Hsc; unfold Cop.sem_cast, Cop.classify_cast in Hsc;
        destruct (Clight.typeof (to_clight_expr e)) as [| | | | | | | |]; simpl in Hsc;
        change Archi.ptr64 with true in Hsc; simpl in Hsc;
        try discriminate; injection Hsc as <-; reflexivity
    end.
Qed.

Theorem dlist_transfer_set_sound : forall ge e0 le m bs dls dst rhs rv,
  dst > 0 ->
  gamma_dlist_state bs le m dls ->
  Clight.eval_expr ge e0 le m (to_clight_expr rhs) rv ->
  gamma_dlist_state bs (Maps.PTree.set (pos_of_z dst) rv le) m (dlist_transfer_set dls dst rhs).
Proof.
  intros ge e0 le m bs dls dst rhs rv Hdst [w Hw] Hev.
  pose proof (kill_dlist_var_world_sound bs le m dls w dst rv Hdst Hw) as Hk.
  destruct Hw as [Hdisj [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn [Hadj [Hidx [Hnum [Hnuma Hfrm]]]]]]]]]]]]]].
  destruct Hk as [_ [HwlK [_ [_ [HphK [HdlK [HdaK [HdrK [HdfK [HdnK [HadjK [HidxK [HnumK [HnumaK HfrmK]]]]]]]]]]]]]].
  exists w; unfold dlist_transfer_set.
  destruct (Z.leb dst 0) eqn:Edst; [apply Z.leb_le in Edst; lia|].
  destruct (ptr_var_const_offset rhs) as [[v off]|] eqn:Eptr.
  - destruct (Z.eqb v dst) eqn:Evd.
    + unfold gamma_dlist_world; repeat (split; [assumption|]); exact HfrmK.
    + apply Z.eqb_neq in Evd.
      pose proof (ptr_var_const_offset_bounds rhs v off Eptr) as [Hvpos Hoff_rng].
      assert (Hph_id : phase_active_lid (if Z.eqb off 0 then
        match dl_phase (kill_dlist_var dst dls) with
        | DPInsert l f pvs nvs a b c d e =>
            DPInsert l f (if z_in_list v pvs then dst :: pvs else pvs)
                         (if z_in_list v nvs then dst :: nvs else nvs) a b c d e
        | DPRemove l ivs pvs nvs a b c d e =>
            DPRemove l (if z_in_list v ivs then dst :: ivs else ivs)
                       (if z_in_list v pvs then dst :: pvs else pvs)
                       (if z_in_list v nvs then dst :: nvs else nvs) a b c d e
        | ph0 => ph0
        end else dl_phase (kill_dlist_var dst dls)) = phase_active_lid (dl_phase (kill_dlist_var dst dls)))
        by (destruct (Z.eqb off 0); [destruct (dl_phase (kill_dlist_var dst dls)) |]; reflexivity).
      unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
      split; [exact Hdisj | split; [rewrite Hph_id; exact HwlK | split; [exact Hwr | split; [exact Hwf | split]]]].
      * destruct (Z.eqb off 0) eqn:Eo0; [|exact HphK]; apply Z.eqb_eq in Eo0; subst off.
        destruct (dl_phase (kill_dlist_var dst dls)) eqn:EphK; try exact HphK.
        -- destruct HphK as [wl [wf [k [H1 [H2 [H3 [H4 [Hpvs [Hnvs Hrest]]]]]]]]].
           exists wl, wf, k; split; [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | split; [|split; [|exact Hrest]]]]]].
           ++ intros x Hx; destruct (z_in_list v p_vars) eqn:Evp; [|exact (Hpvs x Hx)].
              destruct Hx as [<- | Hx]; [|exact (Hpvs x Hx)].
              apply z_in_list_true_iff in Evp; destruct (Hpvs v Evp) as [Hv' Hptv].
              rewrite Maps.PTree.gso in Hptv by (apply pos_of_z_neq; lia).
              pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs v 0 _ _ rv Eptr Hptv Hev
                            ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hrv.
              rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hrv; subst rv.
              split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
           ++ intros x Hx; destruct (z_in_list v n_vars) eqn:Evn; [|exact (Hnvs x Hx)].
              destruct Hx as [<- | Hx]; [|exact (Hnvs x Hx)].
              apply z_in_list_true_iff in Evn; destruct (Hnvs v Evn) as [Hv' Hptv].
              rewrite Maps.PTree.gso in Hptv by (apply pos_of_z_neq; lia).
              pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs v 0 _ _ rv Eptr Hptv Hev
                            ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k)))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hrv.
              rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hrv; subst rv.
              split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
        -- destruct HphK as [wl [k [H1 [H2 [Hivs [Hpvs [Hnvs Hrest]]]]]]].
           exists wl, k; split; [exact H1 | split; [exact H2 | split; [|split; [|split; [|exact Hrest]]]]].
           ++ intros x Hx; destruct (z_in_list v item_vars) eqn:Evi; [|exact (Hivs x Hx)].
              destruct Hx as [<- | Hx]; [|exact (Hivs x Hx)].
              apply z_in_list_true_iff in Evi; destruct (Hivs v Evi) as [_ Hptv].
              rewrite Maps.PTree.gso in Hptv by (apply pos_of_z_neq; lia).
              pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs v 0 _ _ rv Eptr Hptv Hev
                            ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hrv.
              rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hrv; subst rv.
              split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
           ++ intros x Hx; destruct (z_in_list v p_vars) eqn:Evp; [|exact (Hpvs x Hx)].
              destruct Hx as [<- | Hx]; [|exact (Hpvs x Hx)].
              apply z_in_list_true_iff in Evp; destruct (Hpvs v Evp) as [_ Hptv].
              rewrite Maps.PTree.gso in Hptv by (apply pos_of_z_neq; lia).
              pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs v 0 _ _ rv Eptr Hptv Hev
                            ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (ring_prev ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k)))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hrv.
              rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hrv; subst rv.
              split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
           ++ intros x Hx; destruct (z_in_list v n_vars) eqn:Evn; [|exact (Hnvs x Hx)].
              destruct Hx as [<- | Hx]; [|exact (Hnvs x Hx)].
              apply z_in_list_true_iff in Evn; destruct (Hnvs v Evn) as [_ Hptv].
              rewrite Maps.PTree.gso in Hptv by (apply pos_of_z_neq; lia).
              pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs v 0 _ _ rv Eptr Hptv Hev
                            ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k)))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hrv.
              rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hrv; subst rv.
              split; [exact Hdst | rewrite Maps.PTree.gss; reflexivity].
      * split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]].
        -- intros e Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HdlK e Hold)].
           destruct (find_dle_at v off (dl_lists dls)) as [[ed0 foff]|] eqn:Ede; [|contradiction].
           destruct foff; try contradiction; destruct Hnew as [<- | []].
           apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng E0]]]; subst v.
           destruct (Hdl ed0 Hine) as [_ [_ [wl [o [Hfw [Hpt [Ho [Hh1 [Hh2 Hne]]]]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[Hhdr _] _].
           destruct Hhdr as [H0 [Hle [Hbm _]]].
           assert (Hrv : rv = Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))).
           { replace (dwl_off wl) with (Ptrofs.unsigned o + off) by lia.
             eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | unfold list_hdr_size in *; lia]. }
           subst rv; simpl; split; [exact Hdst | split; [lia|]].
           exists wl, (Ptrofs.repr (dwl_off wl)); rewrite Maps.PTree.gss; repeat split; try assumption.
           rewrite ptrofs_unsigned_repr_u64 by (unfold list_hdr_size in *; lia); lia.
        -- intros a Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HdaK a Hold)].
           destruct (find_dle_at v off (dl_lists dls)) as [[ed0 foff]|] eqn:Ede.
           ++ destruct foff.
              ** destruct Hnew as [<- | []].
                 apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng E0]]]; subst v.
                 destruct (Hdl ed0 Hine) as [_ [_ [wl [o [Hfw [Hpt [Ho [_ [_ Hne]]]]]]]]].
                 destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[Hhdr _] _].
                 destruct Hhdr as [H0 [Hle [Hbm _]]].
                 assert (Hrv : rv = Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl)))
                   by (replace (dwl_off wl) with (Ptrofs.unsigned o + off) by lia;
                       eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | unfold list_hdr_size in *; lia]).
                 subst rv; simpl; split; [exact Hdst|]; exists (dle_id ed0), wl; rewrite Maps.PTree.gss;
                 split; [left; reflexivity | split; [exact Hfw | split; [reflexivity | exact Hne]]].
              ** destruct (Z.eqb off 0) eqn:Eo0; [|contradiction]; apply Z.eqb_eq in Eo0; subst off.
                 destruct (find_dla v (dl_aliases dls)) as [a0|] eqn:Eda; [|contradiction].
                 destruct Hnew as [<- | []]; apply find_dla_some in Eda; destruct Eda as [Hina Ev]; subst v.
                 destruct (Hda a0 Hina) as [_ [lid [wl [Hinl [Hfw [Hpt Hne]]]]]].
                 assert (Hrv : rv = Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))).
                 { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs (dla_var a0) 0 _ _ rv Eptr Hpt Hev
                                 ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (dwl_off wl))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
                   rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
                 subst rv; simpl; split; [exact Hdst|]; exists lid, wl; rewrite Maps.PTree.gss; repeat split; assumption.
              ** destruct (Z.eqb off 0) eqn:Eo0; [|contradiction]; apply Z.eqb_eq in Eo0; subst off.
                 destruct (find_dla v (dl_aliases dls)) as [a0|] eqn:Eda; [|contradiction].
                 destruct Hnew as [<- | []]; apply find_dla_some in Eda; destruct Eda as [Hina Ev]; subst v.
                 destruct (Hda a0 Hina) as [_ [lid [wl [Hinl [Hfw [Hpt Hne]]]]]].
                 assert (Hrv : rv = Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))).
                 { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs (dla_var a0) 0 _ _ rv Eptr Hpt Hev
                                 ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (dwl_off wl))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
                   rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
                 subst rv; simpl; split; [exact Hdst|]; exists lid, wl; rewrite Maps.PTree.gss; repeat split; assumption.
           ++ destruct (Z.eqb off 0) eqn:Eo0; [|contradiction]; apply Z.eqb_eq in Eo0; subst off.
              destruct (find_dla v (dl_aliases dls)) as [a0|] eqn:Eda; [|contradiction].
              destruct Hnew as [<- | []]; apply find_dla_some in Eda; destruct Eda as [Hina Ev]; subst v.
              destruct (Hda a0 Hina) as [_ [lid [wl [Hinl [Hfw [Hpt Hne]]]]]].
              assert (Hrv : rv = Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))).
              { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs (dla_var a0) 0 _ _ rv Eptr Hpt Hev
                              ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (dwl_off wl))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
                rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
              subst rv; simpl; split; [exact Hdst|]; exists lid, wl; rewrite Maps.PTree.gss; repeat split; assumption.
        -- intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HdrK r Hold)].
           destruct (find_dre_at v off (dl_raws dls)) as [[r0 foff]|] eqn:Edr; [|contradiction].
           destruct foff; try contradiction; destruct Hnew as [<- | []].
           apply find_dre_at_some in Edr; destruct Edr as [Hinr [Ev [Hrng E0]]]; subst v.
           destruct (Hdr r0 Hinr) as [_ [_ [wr [o [Hfw [Hpt Ho]]]]]].
           destruct (find_wr_in _ _ _ Hfw) as [Hinw _]; destruct (Hwr wr Hinw) as [H0 [Hle [Hbm _]]].
           assert (Hrv : rv = Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr)))
             by (replace (dwr_off wr) with (Ptrofs.unsigned o + off) by lia;
                 eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | unfold list_hdr_size in *; lia]).
           subst rv; simpl; split; [exact Hdst | split; [lia|]].
           exists wr, (Ptrofs.repr (dwr_off wr)); rewrite Maps.PTree.gss; split; [exact Hfw | split; [reflexivity|]].
           rewrite ptrofs_unsigned_repr_u64 by (unfold list_hdr_size in *; lia); lia.
        -- intros f Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HdfK f Hold)].
           destruct (find_dfe_at v off (dl_frees dls)) as [[f0 foff]|] eqn:Edf; [|contradiction].
           destruct foff; try contradiction; destruct Hnew as [<- | []].
           apply find_dfe_at_some in Edf; destruct Edf as [Hinf [Ev [Hrng E0]]]; subst v.
           destruct (Hdf f0 Hinf) as [_ [_ [wf [o [Hfw [Hpt Ho]]]]]].
           destruct (find_wr_in _ _ _ Hfw) as [Hinw _]; destruct (Hwf wf Hinw) as [H0 [Hle [Hbm _]]].
           assert (Hrv : rv = Vptr (dwr_b wf) (Ptrofs.repr (dwr_off wf)))
             by (replace (dwr_off wf) with (Ptrofs.unsigned o + off) by lia;
                 eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | unfold list_item_size in *; lia]).
           subst rv; simpl; split; [exact Hdst | split; [lia|]].
           exists wf, (Ptrofs.repr (dwr_off wf)); rewrite Maps.PTree.gss; split; [exact Hfw | split; [reflexivity|]].
           rewrite ptrofs_unsigned_repr_u64 by (unfold list_item_size in *; lia); lia.
        -- intros nv Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HdnK nv Hold)].
           assert (Hcase_alias_or_node :
             In nv (if Z.eqb off 16 then
                      match find_dla v (dl_aliases dls) with
                      | Some a => [mk_dl_node_var dst (dla_lids a) false (dla_var a)]
                      | None => nil
                      end
                    else if Z.eqb off 0 then
                      match find_dnv v (dl_nodes dls) with
                      | Some n => [mk_dl_node_var dst (dnv_lids n) (dnv_non_sent n)
                                     (if Z.eqb (dnv_alias_var n) dst then 0 else dnv_alias_var n)]
                      | None => nil
                      end
                    else nil) ->
             dnv_var nv > 0 /\ exists lid wl nd,
               In lid (dnv_lids nv) /\ find_wl lid (dw_lists w) = Some wl /\
               (if dnv_non_sent nv then In nd (dwl_xs wl)
                else In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) /\
               Maps.PTree.get (pos_of_z (dnv_var nv)) (Maps.PTree.set (pos_of_z dst) rv le) =
                 Some (Vptr (fst nd) (Ptrofs.repr (snd nd))) /\
               (dnv_alias_var nv > 0 ->
                  Maps.PTree.get (pos_of_z (dnv_alias_var nv)) (Maps.PTree.set (pos_of_z dst) rv le) =
                    Some (Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))))).
           { intros Hna.
             destruct (Z.eqb off 16) eqn:Eo16.
             - apply Z.eqb_eq in Eo16; subst off.
               destruct (find_dla v (dl_aliases dls)) as [a0|] eqn:Eda; [|contradiction].
               destruct Hna as [<- | []]; apply find_dla_some in Eda; destruct Eda as [Hina Ev]; subst v.
               destruct (Hda a0 Hina) as [Ha0 [lid [wl [Hinl [Hfw [Hpt _]]]]]].
               destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[[H0 [Hle [Hbm _]]] _] _].
               assert (Hrv : rv = Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl + list_off_sent))).
               { unfold list_off_sent, list_hdr_size in *.
                 pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs (dla_var a0) 16 _ _ rv Eptr Hpt Hev
                               ltac:(rewrite ptrofs_unsigned_repr_u64 by lia; lia)) as Hr.
                 rewrite ptrofs_unsigned_repr_u64 in Hr by lia; exact Hr. }
               subst rv; simpl; split; [exact Hdst|]; exists lid, wl, (dwl_b wl, dwl_off wl + list_off_sent).
               rewrite Maps.PTree.gss; split; [exact Hinl | split; [exact Hfw | split; [left; reflexivity | split; [reflexivity|]]]].
               intros _; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpt.
             - destruct (Z.eqb off 0) eqn:Eo0; [|contradiction]; apply Z.eqb_eq in Eo0; subst off.
               destruct (find_dnv v (dl_nodes dls)) as [n0|] eqn:Edn; [|contradiction].
               destruct Hna as [<- | []]; apply find_dnv_some in Edn; destruct Edn as [Hinn Ev]; subst v.
               destruct (Hdn n0 Hinn) as [_ [lid [wl [nd [Hinl [Hfw [Hinr [Hpt1 Hpt2]]]]]]]].
               assert (Hrv : rv = Vptr (fst nd) (Ptrofs.repr (snd nd))).
               { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs (dnv_var n0) 0 _ _ rv Eptr Hpt1 Hev
                               ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd nd))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
                 rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
               subst rv; simpl; split; [exact Hdst|]; exists lid, wl, nd; rewrite Maps.PTree.gss;
               split; [exact Hinl | split; [exact Hfw | split; [exact Hinr | split; [reflexivity|]]]].
               destruct (Z.eqb (dnv_alias_var n0) dst) eqn:Eav; [lia|].
               apply Z.eqb_neq in Eav; intro Hav; rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact (Hpt2 Hav). }
           destruct (find_dle_at v off (dl_lists dls)) as [[ed0 foff]|] eqn:Ede; [|exact (Hcase_alias_or_node Hnew)].
           destruct (Z.eq_dec foff 16) as [-> | Hne16]; [|destruct foff as [|p|p]; try (exact (Hcase_alias_or_node Hnew));
             destruct p; try (exact (Hcase_alias_or_node Hnew)); destruct p; try (exact (Hcase_alias_or_node Hnew));
             destruct p; try (exact (Hcase_alias_or_node Hnew)); destruct p; try (exact (Hcase_alias_or_node Hnew));
             destruct p; try (exact (Hcase_alias_or_node Hnew)); congruence].
           destruct Hnew as [<- | []].
           apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng E16]]]; subst v.
           destruct (Hdl ed0 Hine) as [_ [_ [wl [o [Hfw [Hpt [Ho _]]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[[H0 [Hle [Hbm _]]] _] _].
           assert (Hrv : rv = Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl + list_off_sent))).
           { unfold list_off_sent, list_hdr_size in *.
             replace (dwl_off wl + 16) with (Ptrofs.unsigned o + off) by lia.
             eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | lia]. }
           subst rv; simpl; split; [exact Hdst|]; exists (dle_id ed0), wl, (dwl_b wl, dwl_off wl + list_off_sent);
           rewrite Maps.PTree.gss; split; [left; reflexivity | split; [exact Hfw | split; [left; reflexivity | split; [reflexivity | lia]]]].
        -- intros lid pv nv Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HadjK lid pv nv Hold)].
           destruct (Z.eqb off 0) eqn:Eo0; [|contradiction]; apply Z.eqb_eq in Eo0; subst off.
           apply in_flat_map in Hnew; destruct Hnew as [[[l0 p0] n0] [Hin0 Hemit]].
           apply in_app_iff in Hemit; destruct Hemit as [He1 | He2].
           ++ destruct (Z.eqb p0 v && negb (Z.eqb n0 dst)) eqn:Ec; [|contradiction].
              apply andb_true_iff in Ec; destruct Ec as [Ep Hn]; apply Z.eqb_eq in Ep; apply negb_true_iff, Z.eqb_neq in Hn; subst p0.
              destruct He1 as [Heq | []]; injection Heq as <- <- <-.
              destruct (Hadj l0 v n0 Hin0) as [Hv0 [Hn0 [wl [k [Hfw [Hk [Hptv Hptn]]]]]]].
              assert (Hrv : rv = Vptr (fst (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)))
                                      (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))).
              { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs v 0 _ _ rv Eptr Hptv Hev
                              ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent))))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
                rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
              subst rv; split; [exact Hdst | split; [exact Hn0 | exists wl, k; split; [exact Hfw | split; [exact Hk|]]]].
              rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [reflexivity | exact Hptn].
           ++ destruct (Z.eqb n0 v && negb (Z.eqb p0 dst)) eqn:Ec; [|contradiction].
              apply andb_true_iff in Ec; destruct Ec as [En Hp]; apply Z.eqb_eq in En; apply negb_true_iff, Z.eqb_neq in Hp; subst n0.
              destruct He2 as [Heq | []]; injection Heq as <- <- <-.
              destruct (Hadj l0 p0 v Hin0) as [Hp0 [Hv0 [wl [k [Hfw [Hk [Hptp Hptv]]]]]]].
              assert (Hrv : rv = Vptr (fst (ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k))
                                      (Ptrofs.repr (snd (ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k)))).
              { pose proof (ptr_var_const_offset_eval_total ge e0 le m rhs v 0 _ _ rv Eptr Hptv Hev
                              ltac:(pose proof (Ptrofs.unsigned_range (Ptrofs.repr (snd (ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k)))); unfold Ptrofs.max_unsigned, u64_max in *; change Ptrofs.modulus with 18446744073709551616 in *; lia)) as Hr.
                rewrite Z.add_0_r, Ptrofs.repr_unsigned in Hr; exact Hr. }
              subst rv; split; [exact Hp0 | split; [exact Hdst | exists wl, k; split; [exact Hfw | split; [exact Hk|]]]].
              rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); split; [exact Hptp | reflexivity].
        -- exact HidxK.
        -- exact HnumK.
        -- exact HnumaK.
        -- exact HfrmK.
  - (* Non-pointer RHS: num_items +/- 1 *)
    unfold gamma_dlist_world; cbn [dl_lists dl_aliases dl_raws dl_frees dl_nodes dl_adj dl_idx_vars dl_num_vars dl_num_alias dl_frames dl_phase].
    split; [exact Hdisj | split; [exact HwlK | split; [exact Hwr | split; [exact Hwf | split; [exact HphK |]]]]].
    split; [exact HdlK | split; [exact HdaK | split; [exact HdrK | split; [exact HdfK | split; [exact HdnK |
    split; [exact HadjK | split; [exact HidxK | split; [|split; [exact HnumaK | exact HfrmK]]]]]]]]].
    intros x lid delta Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HnumK x lid delta Hold)].
    destruct rhs; try contradiction; destruct op; try contradiction.
    + destruct rhs1; try contradiction; destruct ty0 as [|sz1 sg1 v1| | | | | | |]; try contradiction; destruct sz1, sg1, v1; try contradiction.
      destruct rhs2; try contradiction; destruct v as [|p|p]; try contradiction; destruct p; try contradiction.
      destruct ty0 as [|sz2 sg2 v2| | | | | | |]; try contradiction; destruct sz2, sg2, v2; try contradiction.
      destruct ty as [|sz3 sg3 v3| | | | | | |]; try contradiction; destruct sz3, sg3, v3; try contradiction.
      apply in_flat_map in Hnew; destruct Hnew as [[[nv0 l0] d0] [Hin0 Hemit]].
      destruct (Z.eqb nv0 tid && Z.eqb d0 0 &&
                match dl_phase dls with DPInsert il _ _ _ _ _ _ _ true => negb (Z.eqb il l0) | _ => true end &&
                existsb (fun e => Z.eqb (dle_id e) l0 && Z.ltb (dle_hi e) u32_max) (dl_lists dls)) eqn:Ec; [|contradiction].
      repeat rewrite andb_true_iff in Ec; destruct Ec as [[[Env Ed0] Ewn] Hex].
      apply Z.eqb_eq in Env; apply Z.eqb_eq in Ed0; subst nv0 d0.
      apply existsb_exists in Hex; destruct Hex as [e1 [Hine1 He1]].
      apply andb_true_iff in He1; destruct He1 as [Eil Hhi1]; apply Z.eqb_eq in Eil; apply Z.ltb_lt in Hhi1.
      destruct Hemit as [Heq | []]; injection Heq as <- <- <-.
      destruct (Hnum tid l0 0 Hin0) as [Htid [_ [wl [n_i [Hfw [Hld [_ Hpt]]]]]]].
      destruct (Hdl e1 Hine1) as [_ [_ [wl1 [_ [Hfw1 [_ [_ [Hhi_le _]]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw Hidw]; destruct (find_wl_in _ _ _ Hfw1) as [Hinw1 Hidw1].
      assert (wl1 = wl) by (eapply (find_wl_unique _ l0); [exact (proj1 Hdisj) | exact Hinw1 | congruence | exact Hinw | exact Hidw]); subst wl1.
      destruct (Hwl wl Hinw) as [[_ [_ [_ [_ [_ [Hlen _]]]]]] Hlnks].
      assert (Hnu_lt : Int.unsigned n_i < u32_max).
      { destruct (dl_phase dls) eqn:Eph.
        - destruct (Hlnks ltac:(discriminate)) as [_ [[n0 [Hld0 Hn0]] _]]; rewrite Hld0 in Hld; injection Hld as <-; lia.
        - destruct (Hlnks ltac:(discriminate)) as [_ [[n0 [Hld0 Hn0]] _]]; rewrite Hld0 in Hld; injection Hld as <-; lia.
        - destruct (Z.eq_dec lid (dwl_id wl)) as [Elid | Hnel].
          + destruct Hph as [wl0 [_ [_ [Hfw0 [_ [Hhi0 [_ [_ [_ [_ [[n0 [Hld0 Hn0]] _]]]]]]]]]]].
            destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
            assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
            rewrite Hld0 in Hld; injection Hld as <-.
            destruct w_num; [apply negb_true_iff, Z.eqb_neq in Ewn; congruence | lia].
          + destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n0 [Hld0 Hn0]] _]]; rewrite Hld0 in Hld; injection Hld as <-; lia.
        - destruct (Z.eq_dec lid (dwl_id wl)) as [Elid | Hnel].
          + destruct Hph as [wl0 [k [Hfw0 [Hk [_ [_ [_ [_ [[n0 [Hld0 Hn0]] _]]]]]]]]].
            destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
            assert (wl0 = wl) by (eapply (find_wl_unique _ (dwl_id wl)); [exact (proj1 Hdisj) | exact Hinw0 | congruence | exact Hinw | reflexivity]); subst wl0.
            rewrite Hld0 in Hld; injection Hld as <-; destruct w_num; lia.
          + destruct (Hlnks ltac:(simpl; congruence)) as [_ [[n0 [Hld0 Hn0]] _]]; rewrite Hld0 in Hld; injection Hld as <-; lia. }
      rewrite Z.add_0_r, Int.repr_unsigned in Hpt.
      simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      lazymatch goal with
      | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v1_,
        Hev2 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?v2_,
        Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some rv |- _ =>
          inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
          inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
          lazymatch goal with Hpt' : Maps.PTree.get (pos_of_z tid) le = Some v1_ |- _ =>
            rewrite Hpt in Hpt'; injection Hpt' as <- end;
          simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add in Hsem; simpl in Hsem;
          injection Hsem as <-;
          split; [exact Hdst | split; [lia | exists wl, n_i; split; [exact Hfw | split; [exact Hld | split; [pose proof (Int.unsigned_range n_i); lia|]]]]];
          rewrite Maps.PTree.gss; f_equal; f_equal; unfold Int.add;
          rewrite (Int.unsigned_repr 1) by (unfold Int.max_unsigned; change Int.modulus with 4294967296; lia); reflexivity
      end.
    + destruct rhs1; try contradiction; destruct ty0 as [|sz1 sg1 v1| | | | | | |]; try contradiction; destruct sz1, sg1, v1; try contradiction.
      destruct rhs2; try contradiction; destruct v as [|p|p]; try contradiction; destruct p; try contradiction.
      destruct ty0 as [|sz2 sg2 v2| | | | | | |]; try contradiction; destruct sz2, sg2, v2; try contradiction.
      destruct ty as [|sz3 sg3 v3| | | | | | |]; try contradiction; destruct sz3, sg3, v3; try contradiction.
      apply in_flat_map in Hnew; destruct Hnew as [[[nv0 l0] d0] [Hin0 Hemit]].
      destruct (Z.eqb nv0 tid && Z.eqb d0 0 &&
                match dl_phase dls with DPRemove rlid _ _ _ _ _ _ _ false => Z.eqb rlid l0 | _ => false end) eqn:Ec; [|contradiction].
      repeat rewrite andb_true_iff in Ec; destruct Ec as [[Env Ed0] Erp].
      apply Z.eqb_eq in Env; apply Z.eqb_eq in Ed0; subst nv0 d0.
      destruct (dl_phase dls) eqn:Eph; try discriminate; destruct w_num; try discriminate; apply Z.eqb_eq in Erp; subst l0.
      destruct Hemit as [Heq | []]; injection Heq as <- <- <-.
      destruct (Hnum tid lid0 0 Hin0) as [Htid [_ [wl [n_i [Hfw [Hld [_ Hpt]]]]]]].
      destruct Hph as [wl0 [k [Hfw0 [Hk [_ [_ [_ [_ [[n0 [Hld0 Hn0]] _]]]]]]]]].
      destruct (find_wl_in _ _ _ Hfw) as [Hinw Hidw]; destruct (find_wl_in _ _ _ Hfw0) as [Hinw0 Hidw0].
      assert (wl0 = wl) by (eapply (find_wl_unique _ lid0); [exact (proj1 Hdisj) | exact Hinw0 | exact Hidw0 | exact Hinw | exact Hidw]); subst wl0.
      rewrite Hld0 in Hld; injection Hld as <-.
      cbv zeta in Hk; simpl in Hk; change (@length (block * Z) (dwl_xs wl)) with (@length node_addr (dwl_xs wl)) in Hk.
      rewrite Z.add_0_r, Int.repr_unsigned in Hpt.
      simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      lazymatch goal with
      | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v1_,
        Hev2 : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?v2_,
        Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some rv |- _ =>
          inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
          inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
          lazymatch goal with Hpt' : Maps.PTree.get (pos_of_z tid) le = Some v1_ |- _ =>
            rewrite Hpt in Hpt'; injection Hpt' as <- end;
          simpl in Hsem; unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.classify_sub in Hsem; simpl in Hsem;
          injection Hsem as <-;
          pose proof (Int.unsigned_range n0);
          split; [exact Hdst | split; [lia | exists wl, n0; split; [exact Hfw | split; [exact Hld0 | split; [change Int.modulus with 4294967296 in *; unfold u32_max in *; lia|]]]]];
          rewrite Maps.PTree.gss; f_equal; f_equal; unfold Int.sub;
          rewrite (Int.unsigned_repr 1) by (unfold Int.max_unsigned; change Int.modulus with 4294967296; lia);
          f_equal; lia
      end.
Qed.
