(** * CertifiedEvaRelTransferSound: Direct CompCert 3.18 soundness proofs for
      `rel_transfer_set`, `rel_transfer_load`, `rel_transfer_store`, and
      `rel_transfer_alloc`. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory Events.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaBinopSound CertifiedEvaShiftSound
  CertifiedEvaExprSound CertifiedEvaMemSound
  CertifiedEvaRelState CertifiedEvaRelTransfer.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Helper lemmas for CISet pointer & integer transfers                    *)
(* ========================================================================= *)

Lemma shift_rem_rels_sound : forall bs le rels dst pid k b ofs ofs',
  dst > 0 -> pid > 0 -> Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) ->
  Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs + k -> Ptrofs.unsigned ofs' <= bs b ->
  gamma_ptr_rels bs le rels ->
  gamma_ptr_rels bs (Maps.PTree.set (pos_of_z dst) (Vptr b ofs') le) (shift_rem_rels dst pid k rels).
Proof.
  intros bs le rels dst pid k b ofs ofs' Hdst Hpid Hptp Hofs' Hle' Hgr r Hin.
  unfold shift_rem_rels in Hin; apply in_flat_map in Hin; destruct Hin as [r0 [Hin0 Hemit]]; destruct r0 as [p c v vir bias | | | |]; try contradiction.
  destruct (Z.eqb p pid && negb (Z.eqb v dst)) eqn:Em; [|contradiction]; apply andb_true_iff in Em; destruct Em as [Ep Hnv]; apply Z.eqb_eq in Ep; apply negb_true_iff, Z.eqb_neq in Hnv; subst p.
  destruct Hemit as [<- | []]; destruct (Hgr _ Hin0) as [_ [Hv [vp [vv [zv [Hpp [Hpv [Hev Hdisj]]]]]]]]; rewrite Hptp in Hpp; injection Hpp as <-.
  destruct Hdisj as [Habs | [b0 [ofs0 [Heq [_ Hrem]]]]]; [discriminate|]; injection Heq as <- <-.
  repeat split; try assumption; exists (Vptr b ofs'), vv, zv; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; right; exists b, ofs'; repeat split; [exact Hle' | lia].
Qed.

Lemma derive_rem_from_subdef_sound : forall bs le rels dst pid vid vir k b ofs ofs' vv zv,
  dst > 0 -> pid > 0 -> Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) ->
  Maps.PTree.get (pos_of_z vid) le = Some vv -> eval_int_repr vir vv zv ->
  Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs + zv + k -> Ptrofs.unsigned ofs' <= bs b ->
  gamma_ptr_rels bs le rels ->
  gamma_ptr_rels bs (Maps.PTree.set (pos_of_z dst) (Vptr b ofs') le) (derive_rem_from_subdef dst pid vid vir k rels).
Proof.
  intros bs le rels dst pid vid vir k b ofs ofs' vv zv Hdst Hpid Hptp Hptv Hevv Hofs' Hle' Hgr r Hin.
  unfold derive_rem_from_subdef in Hin; apply in_flat_map in Hin; destruct Hin as [r1 [Hin1 Hrest]].
  destruct r1 as [p c len_id len_ir bias | | | |]; try contradiction.
  destruct (Z.eqb p pid && Z.eqb c 1) eqn:Em1; [|contradiction].
  apply andb_true_iff in Em1; destruct Em1 as [Ep Ec]; apply Z.eqb_eq in Ep; apply Z.eqb_eq in Ec; subst p c.
  apply in_flat_map in Hrest; destruct Hrest as [r2 [Hin2 Hemit]].
  destruct r2 as [| |av_id av_ir a_id a_ir b_id b_ir sub_c | |]; try contradiction.
  destruct (Z.eqb a_id len_id && int_repr_eqb a_ir len_ir && Z.eqb b_id vid && int_repr_eqb b_ir vir && negb (Z.eqb av_id dst)) eqn:Em2; [|contradiction].
  repeat rewrite andb_true_iff in Em2; destruct Em2 as [[[[Ea Eair] Eb] Ebir] Hnav].
  apply Z.eqb_eq in Ea; apply int_repr_eqb_eq in Eair; apply Z.eqb_eq in Eb; apply int_repr_eqb_eq in Ebir; apply negb_true_iff, Z.eqb_neq in Hnav; subst.
  destruct (Hgr _ Hin1) as [_ [Hlen [vp [vlen [zlen [Hpp [Hplen [Helen Hdisj]]]]]]]].
  destruct (Hgr _ Hin2) as [Hav [_ [_ [vav [vlen' [vv' [zav [zlen' [zv' [Hpav [Hplen' [Hpv' [Heav [Helen' [Hevv' Heqsub]]]]]]]]]]]]]]].
  rewrite Hptp in Hpp; injection Hpp as <-; rewrite Hplen in Hplen'; injection Hplen' as <-; rewrite Hptv in Hpv'; injection Hpv' as <-.
  assert (zlen = zlen') by (eapply eval_int_repr_det; eassumption); assert (zv = zv') by (eapply eval_int_repr_det; eassumption); subst zlen' zv'.
  destruct Hdisj as [Habs | [b0 [ofs0 [Heq [_ Hrem]]]]]; [discriminate|]; injection Heq as <- <-.
  destruct Hemit as [<- | Hemit2].
  - repeat split; try assumption; exists (Vptr b ofs'), vav, zav.
    rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption.
    right; exists b, ofs'; repeat split; [exact Hle' | lia].
  - apply in_flat_map in Hemit2; destruct Hemit2 as [r3 [Hin3 Hemit3]]; destruct r3 as [|l lir rr rir d | | |]; try contradiction.
    destruct (Z.eqb rr av_id && int_repr_eqb rir av_ir && negb (Z.eqb l dst)) eqn:Em3; [|contradiction].
    repeat rewrite andb_true_iff in Em3; destruct Em3 as [[Err Erir] Hnl]; apply Z.eqb_eq in Err; apply int_repr_eqb_eq in Erir; apply negb_true_iff, Z.eqb_neq in Hnl; subst rr rir.
    destruct Hemit3 as [<- | []]; destruct (Hgr _ Hin3) as [Hl [_ [vl [vav' [zl [zav' [Hpl [Hpav' [Hel [Heav' Hd]]]]]]]]]].
    rewrite Hpav in Hpav'; injection Hpav' as <-; assert (zav = zav') by (eapply eval_int_repr_det; eassumption); subst zav'.
    repeat split; try assumption; exists (Vptr b ofs'), vl, zl.
    rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption.
    right; exists b, ofs'; repeat split; [exact Hle' | lia].
Qed.

Lemma shift_diff_rels_sound : forall bs le rels dst a ir k va vd za,
  dst > 0 -> a > 0 ->
  Maps.PTree.get (pos_of_z a) le = Some va ->
  eval_int_repr ir va za ->
  eval_int_repr ir vd (za + k) ->
  gamma_ptr_rels bs le rels ->
  gamma_ptr_rels bs (Maps.PTree.set (pos_of_z dst) vd le)
    (shift_diff_rels dst a ir k rels).
Proof.
  intros bs le rels dst a ir k va vd za Hdst Ha Hpa Hea Hed Hgr r Hin.
  unfold shift_diff_rels in Hin; apply in_flat_map in Hin; destruct Hin as [r0 [Hin0 Hemit]].
  destruct r0 as [|l lir r_ rir d | | |]; try contradiction.
  apply in_app_iff in Hemit; destruct Hemit as [H1 | H2].
  - destruct (Z.eqb l a && int_repr_eqb lir ir && negb (Z.eqb r_ dst)) eqn:Em; [|contradiction].
    repeat rewrite andb_true_iff in Em; destruct Em as [[El Elir] Hnr].
    apply Z.eqb_eq in El; apply int_repr_eqb_eq in Elir; apply negb_true_iff, Z.eqb_neq in Hnr; subst.
    destruct H1 as [<- | []].
    destruct (Hgr _ Hin0) as [_ [Hr [vl [vr [zl [zr [Hpl [Hpr [Hel [Her Hle]]]]]]]]]].
    rewrite Hpa in Hpl; injection Hpl as <-.
    assert (za = zl) by (eapply eval_int_repr_det; eassumption); subst zl.
    repeat split; try assumption; exists vd, vr, (za + k), zr.
    rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia).
    repeat split; try assumption; lia.
  - destruct (Z.eqb r_ a && int_repr_eqb rir ir && negb (Z.eqb l dst)) eqn:Em; [|contradiction].
    repeat rewrite andb_true_iff in Em; destruct Em as [[Er Erir] Hnl].
    apply Z.eqb_eq in Er; apply int_repr_eqb_eq in Erir; apply negb_true_iff, Z.eqb_neq in Hnl; subst.
    destruct H2 as [<- | []].
    destruct (Hgr _ Hin0) as [Hl [_ [vl [vr [zl [zr [Hpl [Hpr [Hel [Her Hle]]]]]]]]]].
    rewrite Hpa in Hpr; injection Hpr as <-.
    assert (za = zr) by (eapply eval_int_repr_det; eassumption); subst zr.
    repeat split; try assumption; exists vl, vd, zl, (za + k).
    rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia).
    repeat split; try assumption; lia.
Qed.

Lemma shift_rem_on_sub_sound : forall bs le rels dst a ir k va vd za,
  dst > 0 -> a > 0 ->
  Maps.PTree.get (pos_of_z a) le = Some va ->
  eval_int_repr ir va za ->
  eval_int_repr ir vd (za - k) ->
  gamma_ptr_rels bs le rels ->
  gamma_ptr_rels bs (Maps.PTree.set (pos_of_z dst) vd le)
    (shift_rem_on_sub dst a ir k rels).
Proof.
  intros bs le rels dst a ir k va vd za Hdst Ha Hpa Hea Hed Hgr r Hin.
  unfold shift_rem_on_sub in Hin; apply in_flat_map in Hin; destruct Hin as [r0 [Hin0 Hemit]].
  destruct r0 as [p c v vir b | | | |]; try contradiction.
  destruct (Z.eqb v a && int_repr_eqb vir ir && Z.leb 0 c && negb (Z.eqb p dst)) eqn:Em; [|contradiction].
  repeat rewrite andb_true_iff in Em; destruct Em as [[[Ev Evir] Hc0] Hnp].
  apply Z.eqb_eq in Ev; apply int_repr_eqb_eq in Evir;
  apply Z.leb_le in Hc0; apply negb_true_iff, Z.eqb_neq in Hnp; subst.
  destruct Hemit as [<- | []].
  destruct (Hgr _ Hin0) as [Hp [_ [vp [vv [zv [Hpp [Hpv [Hev Hdisj]]]]]]]].
  rewrite Hpa in Hpv; injection Hpv as <-.
  assert (za = zv) by (eapply eval_int_repr_det; eassumption); subst zv.
  repeat split; try assumption; exists vp, vd, (za - k).
  rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia).
  repeat split; try assumption.
  destruct Hdisj as [-> | [bl [ofs [-> [Hle Hrem]]]]]; [left; reflexivity|].
  right; exists bl, ofs; repeat split; [exact Hle | nia].
Qed.

Lemma int_add_const_exact_sound : forall mb bs ae le ir a k va za,
  a > 0 ->
  gamma_env mb bs ae le ->
  Maps.PTree.get (pos_of_z a) le = Some va ->
  eval_int_repr ir va za ->
  int_add_const_exact ae ir a k = true ->
  match ir with
  | IRI32 => i32_min <= za + k <= i32_max
  | IRU32 => 0 <= za + k <= u32_max
  | IRI64 => i64_min <= za + k <= i64_max
  | IRU64 => 0 <= za + k <= u64_max
  end.
Proof.
  intros mb bs ae le ir a k va za Ha Hge Hpa Hea Hex.
  unfold int_add_const_exact in Hex.
  destruct (av_bounds_for_repr ir (ae_get ae a)) as [[lo hi]|] eqn:Eba;
    [|destruct ir; try rewrite Eba in Hex; discriminate].
  assert (Hnt : ae_get ae a <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate).
  destruct (Hge a Ha Hnt) as [va' [Hpa' Hgva]].
  rewrite Hpa in Hpa'; injection Hpa' as <-.
  destruct (av_bounds_for_repr_sound mb bs ir _ va lo hi Eba Hgva) as [za' [Hea' Hrng]].
  assert (za = za') by (eapply eval_int_repr_det; eassumption); subst za'.
  destruct ir; rewrite Eba in Hex; apply andb_true_iff in Hex; destruct Hex as [H1 H2];
    apply Z.leb_le in H1; apply Z.leb_le in H2; lia.
Qed.

Lemma rel_i32_inc_safe_sound : forall mb bs ae rels le a k va za,
  a > 0 ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  Maps.PTree.get (pos_of_z a) le = Some va ->
  eval_int_repr IRI32 va za ->
  rel_i32_inc_safe ae rels a k = true ->
  i32_min <= za + k <= i32_max.
Proof.
  intros mb bs ae rels le a k va za Ha Hge Hgr Hpa Hea Hinc.
  unfold rel_i32_inc_safe in Hinc.
  destruct (ae_get ae a) as [|lo hi| | | | | | | | | | | |] eqn:Eae; try discriminate.
  repeat rewrite andb_true_iff in Hinc; destruct Hinc as [[[[Hlo Hlh] Hk0] Hkmax] Hex].
  apply Z.leb_le in Hlo; apply Z.leb_le in Hlh; apply Z.leb_le in Hk0; apply Z.leb_le in Hkmax.
  apply existsb_exists in Hex; destruct Hex as [r [Hinr Hr]].
  destruct r as [|l lir y yir d | | |]; try discriminate; destruct lir; try discriminate.
  destruct (Z.eqb l a) eqn:El; [|discriminate]; apply Z.eqb_eq in El; subst l.
  destruct (av_bounds_for_repr yir (ae_get ae y)) as [[ylo yhi]|] eqn:Eby; [|discriminate].
  apply Z.leb_le in Hr.
  destruct (Hgr _ Hinr) as [_ [Hy [vl [vy [zl [zy [Hpl [Hpy [Hel [Hey Hdiff]]]]]]]]]].
  rewrite Hpa in Hpl; injection Hpl as <-.
  assert (za = zl) by (eapply eval_int_repr_det; eassumption); subst zl.
  assert (Hnty : ae_get ae y <> AVTop) by (intro Ht; rewrite Ht in Eby; destruct yir; discriminate).
  destruct (Hge y Hy Hnty) as [vy' [Hpy' Hgvy]]; rewrite Hpy in Hpy'; injection Hpy' as <-.
  destruct (av_bounds_for_repr_sound mb bs yir _ vy ylo yhi Eby Hgvy) as [zy' [Hey' Hyrng]].
  assert (zy = zy') by (eapply eval_int_repr_det; eassumption); subst zy'.
  destruct (Hge a Ha ltac:(rewrite Eae; discriminate)) as [va' [Hpa' Hgva]]; rewrite Hpa in Hpa'; injection Hpa' as <-.
  rewrite Eae in Hgva; destruct Hgva as [n1 [-> Hrng1]].
  simpl in Hea; subst za; lia.
Qed.

Lemma gamma_rel_bundle_ext_le : forall bs le1 le2 m rb,
  (forall k, Maps.PTree.get k le1 = Maps.PTree.get k le2) ->
  gamma_rel_bundle bs le1 m rb ->
  gamma_rel_bundle bs le2 m rb.
Proof.
  intros bs le1 le2 m rb Heq [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]].
  unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]].
  - intros r Hin; specialize (Hr r Hin); destruct r; simpl in Hr |- *.
    + destruct Hr as [G1 [G2 [vp [vv [zv [G3 [G4 [G5 G6]]]]]]]]; repeat split; try assumption; exists vp, vv, zv; rewrite <- !Heq; repeat split; assumption.
    + destruct Hr as [G1 [G2 [vl [vr [zl [zr [G3 [G4 [G5 [G6 G7]]]]]]]]]]; repeat split; try assumption; exists vl, vr, zl, zr; rewrite <- !Heq; repeat split; assumption.
    + destruct Hr as [G1 [G2 [G3 [vd [va [vb [zd [za [zb [G4 [G5 [G6 [G7 [G8 [G9 G10]]]]]]]]]]]]]]]; repeat split; try assumption; exists vd, va, vb, zd, za, zb; rewrite <- !Heq; repeat split; assumption.
    + destruct Hr as [G1 [G2 [G3 [vd [va [vb [zd [za [zb [G4 [G5 [G6 [G7 [G8 [G9 G10]]]]]]]]]]]]]]]; repeat split; try assumption; exists vd, va, vb, zd, za, zb; rewrite <- !Heq; repeat split; assumption.
    + destruct Hr as [G1 [G2 [G3 [vn [vo [zn [zo [G4 [G5 [G6 [G7 G8]]]]]]]]]]]; repeat split; try assumption; exists vn, vo, zn, zo; rewrite <- !Heq; repeat split; assumption.
  - intros p Hin; destruct (Hc p Hin) as [Hp [b [ofs [Hp1 Hcs]]]];
      split; [exact Hp|]; exists b, ofs; rewrite <- Heq; split; assumption.
  - intros p bnd Hin; destruct (Hcb p bnd Hin) as [Hp [Hb [b [Hp1 Hrest]]]];
      repeat split; try assumption; exists b; rewrite <- Heq; split; assumption.
  - intros a Hin; destruct (Hca a Hin) as [Ht [Hp [vt [zt [b [ofs [vb [Hp1 [He1 [Hp2 [Hld Hi]]]]]]]]]]];
      repeat split; try assumption; exists vt, zt, b, ofs, vb; rewrite <- !Heq; repeat (try assumption; split).
  - intros cp Hin; destruct (Hcp cp Hin) as [Hd [Hs [Hi [Hl [bd [bsrc [vi [zi [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]]]]]]]]];
      repeat split; try assumption; exists bd, bsrc, vi, zi; rewrite <- !Heq; repeat split; assumption.
  - intros a Hin; destruct (Hbi a Hin) as [Ht [Hs [Hi [vt [bsrc [vi [zi [vb [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]]]]]]]]];
      repeat split; try assumption; exists vt, bsrc, vi, zi, vb; rewrite <- !Heq; repeat split; assumption.
  - intros p1 p2 Hin; destruct (Hdb p1 p2 Hin) as [H1 [H2 H3]];
      repeat split; try assumption; intros b1 o1 b2 o2 G1 G2; rewrite <- !Heq in G1, G2; eapply H3; eassumption.
Qed.

Lemma ptr_var_is_vptr : forall mb bs ae le m cstrs pid v,
  pid > 0 ->
  gamma_env mb bs ae le ->
  gamma_cstrs bs le m cstrs ->
  (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs) = true ->
  Maps.PTree.get (pos_of_z pid) le = Some v ->
  exists b ofs, v = Vptr b ofs /\ Ptrofs.unsigned ofs <= bs b.
Proof.
  intros mb bs ae le m cstrs pid v Hpid Hge Hgc Hsrc Hpt.
  apply orb_true_iff in Hsrc; destruct Hsrc as [Hnn | Hcs].
  - assert (Hnt : ae_get ae pid <> AVTop) by (intro Ht; rewrite Ht in Hnn; discriminate).
    destruct (Hge pid Hpid Hnt) as [v' [Hpt' Hgv]].
    rewrite Hpt in Hpt'; injection Hpt' as <-.
    destruct (av_is_nonnull_ptr_sound mb bs _ v Hnn Hgv) as [b [ofs [Hv [_ [Hle _]]]]].
    exists b, ofs; split; assumption.
  - apply existsb_exists in Hcs; destruct Hcs as [p0 [Hin Heq]]; apply Z.eqb_eq in Heq; subst p0.
    destruct (Hgc pid Hin) as [_ [b [ofs [Hpt' [_ [Hlt _]]]]]].
    rewrite Hpt in Hpt'; injection Hpt' as ->.
    exists b, ofs; split; [reflexivity | lia].
Qed.

Lemma eval_ptr_add_exact : forall ge e le m mb bs ae rels cstrs aliases p idx et b ofs vidx v_out ir lo hi,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  gamma_cstrs bs le m cstrs ->
  gamma_cstr_aliases le m aliases ->
  clight_typeof p = BTpointer et false ->
  btype_elem_size et = 1 ->
  rel_expr_ub_free ae rels cstrs aliases (KEBinop BAdd p idx (BTpointer et false)) = true ->
  expr_int_bounds ae idx = Some (ir, lo, hi) ->
  0 <= lo ->
  Clight.eval_expr ge e le m (to_clight_expr p) (Vptr b ofs) ->
  Clight.eval_expr ge e le m (to_clight_expr idx) vidx ->
  Cop.sem_binary_operation ge Cop.Oadd (Vptr b ofs) (to_ctype (BTpointer et false))
    vidx (to_ctype (clight_typeof idx)) m = Some v_out ->
  exists z ofs',
    eval_int_repr ir vidx z /\ lo <= z <= hi /\
    v_out = Vptr b ofs' /\
    Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs + z /\
    Ptrofs.unsigned ofs' <= bs b.
Proof.
  intros ge e le m mb bs ae rels cstrs aliases p idx et b ofs vidx v_out ir lo hi
    Hmok Hge Hgr Hgc Hga Htp He1 Hub Eidx Hlo Hevp Hev2 Hsem.
  pose proof (expr_int_bounds_sound ge e le m mb bs ae idx vidx ir lo hi (proj1 Hmok) Hge Eidx Hev2)
    as [z [Hevz [Hrng [Hbt2 Hsm2]]]].
  assert (Hbound : Ptrofs.unsigned ofs + z <= bs b).
  { unfold rel_expr_ub_free in Hub; apply orb_true_iff in Hub; destruct Hub as [Habs | Hrel].
    - cbn [abs_expr_ub_free] in Habs; repeat rewrite andb_true_iff in Habs;
      destruct Habs as [[[[[_ _] _] Hubp] Hubi] Hpu];
      pose proof (abs_eval_expr_sound ge e le m mb bs ae p (Vptr b ofs) (proj1 Hmok) Hge Hubp Hevp) as Hgp;
      pose proof (abs_eval_expr_sound ge e le m mb bs ae idx vidx (proj1 Hmok) Hge Hubi Hev2) as Hgi;
      unfold abs_ptr_arith_ub_free in Hpu; rewrite He1 in Hpu; simpl in Hpu;
      destruct (abs_eval_expr ae p) as [| | | | |bid ol oh sz|ol oh rem al| | | | | | |];
        simpl in Hpu, Hgp; try contradiction; try discriminate;
      destruct (abs_eval_expr ae idx) as [|l2 h2|l2 h2|l2 h2|l2 h2| | | | | | | | |] eqn:Eai;
        simpl in Hpu, Hgi; try contradiction; try discriminate;
      repeat rewrite andb_true_iff in Hpu;
      repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end;
      destruct Hgi as [ni [Hv2eq Hrngi]]; subst vidx;
      destruct ir; simpl in Hevz; try contradiction; subst z;
      try (destruct Hgp as [ofs0 [Heq0 [_ [Hbs0 Hro0]]]]; injection Heq0 as Hb0 <-; subst b; lia);
      try (destruct Hgp as [b0 [ofs0 [Heq0 [_ [Hro0 [Hrem0 _]]]]]]; injection Heq0 as <- <-; lia);
      unfold expr_int_bounds in Eidx; rewrite Hubi, Eai in Eidx;
      destruct (clight_typeof idx) as [|sz_i sg_i v_i|sg_i v_i| | | | | |]; try discriminate;
      try (destruct sz_i, sg_i, v_i); try (destruct sg_i, v_i); simpl in Eidx;
      repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c eqn:? ; try discriminate end;
      discriminate.
    - destruct (rel_ptr_expr_info ae rels cstrs (KEBinop BAdd p idx (BTpointer et false))) as [[rem al]|] eqn:Einfo.
      + simpl in Einfo; rewrite Htp, He1, btype_eqb_refl, Eidx in Einfo;
        replace (Z.leb 0 lo) with true in Einfo by (symmetry; apply Z.leb_le; exact Hlo);
        simpl in Einfo;
        set (rem_diff :=
          match strip_ptr_casts_var p, unwrap_int_temp idx with
          | Some pid, Some (vid, vir) =>
              if av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs then
                rel_ptr_add_var_rem_lb_all rels rels pid vid vir
              else 0
          | _, _ => 0
          end) in Einfo;
        destruct (rel_ptr_expr_info ae rels cstrs p) as [[rem_p al_p]|] eqn:Erp;
        [ destruct (Z.leb (hi * 1) rem_p) eqn:Ehi;
          [ apply Z.leb_le in Ehi;
            destruct (rel_ptr_expr_info_sound ge e le m mb bs ae rels cstrs p (Vptr b ofs) rem_p al_p
                        Hmok Hge Hgr Hgc Erp Hevp) as [b0 [ofs0 [Heq0 [_ [Hremp _]]]]];
            injection Heq0 as <- <-; lia
          | destruct (Z.ltb 0 rem_diff) eqn:Edp; [|discriminate]; apply Z.ltb_lt in Edp;
            subst rem_diff;
            destruct (strip_ptr_casts_var p) as [pid|] eqn:Esp; [|lia];
            destruct (unwrap_int_temp idx) as [[vid vir]|] eqn:Eunw; [|lia];
            destruct (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs) eqn:Hsrc; [|lia];
            destruct (strip_ptr_casts_var_eval ge e le m p (Vptr b ofs) pid Esp Hevp) as [Hpid Hptp];
            destruct (unwrap_int_temp_eval ge e le m mb bs ae idx vidx vid vir ir lo hi
                        (proj1 Hmok) Hge Eunw Eidx Hlo Hev2) as [vv [z' [Hptv [Hevir' [Hevir2 _]]]]];
            assert (z = z') by (eapply eval_int_repr_det; eassumption); subst z';
            pose proof (rel_ptr_add_var_rem_lb_all_sound bs le rels rels pid vid vir b ofs vv z
                          Hgr (fun _ h => h) Hptp Hptv Hevir' ltac:(lia) ltac:(lia)); lia ]
        | destruct (Z.ltb 0 rem_diff) eqn:Edp; [|discriminate]; apply Z.ltb_lt in Edp;
          subst rem_diff;
          destruct (strip_ptr_casts_var p) as [pid|] eqn:Esp; [|lia];
          destruct (unwrap_int_temp idx) as [[vid vir]|] eqn:Eunw; [|lia];
          destruct (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) cstrs) eqn:Hsrc; [|lia];
          destruct (strip_ptr_casts_var_eval ge e le m p (Vptr b ofs) pid Esp Hevp) as [Hpid Hptp];
          destruct (unwrap_int_temp_eval ge e le m mb bs ae idx vidx vid vir ir lo hi
                      (proj1 Hmok) Hge Eunw Eidx Hlo Hev2) as [vv [z' [Hptv [Hevir' [Hevir2 _]]]]];
          assert (z = z') by (eapply eval_int_repr_det; eassumption); subst z';
          pose proof (rel_ptr_add_var_rem_lb_all_sound bs le rels rels pid vid vir b ofs vv z
                        Hgr (fun _ h => h) Hptp Hptv Hevir' ltac:(lia) ltac:(lia)); lia ].
      + cbv iota in Hrel;
        repeat rewrite andb_true_iff in Hrel; destruct Hrel as [[_ _] Hcs_chk];
        destruct (strip_ptr_casts_var p) as [pid|] eqn:Esp; [|discriminate];
        rewrite Eidx in Hcs_chk;
        repeat rewrite andb_true_iff in Hcs_chk; destruct Hcs_chk as [[[Hlo1 Hhi1] Hinc] Hnn];
        apply Z.eqb_eq in Hlo1; apply Z.eqb_eq in Hhi1; subst lo hi;
        apply existsb_exists in Hinc; destruct Hinc as [p0 [Hinp Heqp]]; apply Z.eqb_eq in Heqp; subst p0;
        destruct (strip_ptr_casts_var_eval ge e le m p (Vptr b ofs) pid Esp Hevp) as [Hpid Hptp];
        destruct (Hgc pid Hinp) as [_ [b0 [ofs0 [Hptc [_ [_ [_ [k [Hk [_ Hld0]]]]]]]]]];
        rewrite Hptp in Hptc; injection Hptc as <- <-;
        pose proof (cstr_known_non_nul_sound mb bs ae rels aliases le m pid b ofs Hge Hgr Hga Hnn Hptp) as Hne0;
        assert (Ptrofs.unsigned ofs <> k) by (intro Heq; rewrite Heq in Hne0; contradiction);
        lia. }
  pose proof (proj1 Hmok b) as Hbm.
  destruct (cop_sem_add_ptr_int_exact ge et (clight_typeof idx) b ofs vidx ir z 1 m
              He1 ltac:(lia) Hevz Hbt2 Hsm2 ltac:(lia) ltac:(lia)) as [ofs' [Hsem' Hofs']].
  rewrite Hsem' in Hsem; injection Hsem as <-.
  exists z, ofs'; repeat split; try assumption; try lia.
Qed.

Lemma const_int_of_expr_typeof : forall e ir k,
  const_int_of_expr e = Some (ir, k) ->
  clight_typeof e = match ir with
                    | IRI32 => BTint BI32 BSigned false
                    | IRU32 => BTint BI32 BUnsigned false
                    | IRI64 => BTlong BSigned false
                    | IRU64 => BTlong BUnsigned false
                    end.
Proof.
  intros e ir k H.
  destruct e; simpl in H; try discriminate;
    destruct ty as [|sz sg vol|sg vol| | | | | |]; try discriminate;
    try (destruct sz, sg, vol; try discriminate);
    try (destruct sg, vol; try discriminate);
    destruct (_ && _); try discriminate; injection H as <- _; reflexivity.
Qed.

Theorem rel_transfer_set_sound : forall ge e le m mb bs ae rb dst rhs v,
  mem_bounds_ok bs m ->
  dst > 0 ->
  gamma_env mb bs ae le ->
  gamma_rel_bundle bs le m rb ->
  Clight.eval_expr ge e le m (to_clight_expr rhs) v ->
  gamma_rel_bundle bs (Maps.PTree.set (pos_of_z dst) v le) m (rel_transfer_set ae rb dst rhs).
Proof.
  intros ge e le m mb bs ae rb dst rhs v Hmok Hdst Hge Hrb Hev.
  pose proof (kill_rel_bundle_sound bs le m rb dst v Hdst Hrb) as Hkill.
  destruct Hrb as [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]].
  destruct Hkill as [HrK [HcK [HcbK [HcaK [HcpK [HbiK HdbK]]]]]].
  assert (HndK : forall a b_, In (a, b_) (rb_dbs (kill_rel_bundle dst rb)) -> a <> dst /\ b_ <> dst).
  { intros a b_ Hin; simpl in Hin; apply filter_In in Hin; destruct Hin as [_ Hnm];
    apply negb_true_iff, orb_false_iff in Hnm; destruct Hnm as [H1 H2];
    apply Z.eqb_neq in H1; apply Z.eqb_neq in H2; split; assumption. }
  assert (Hbase_ok : gamma_rel_bundle bs (Maps.PTree.set (pos_of_z dst) v le) m (kill_rel_bundle dst rb))
    by (unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption).
  unfold rel_transfer_set.
  destruct (strip_ptr_casts_var rhs) as [src|] eqn:Esp.
  - (* Case 1: pointer copy/cast *)
    destruct (strip_ptr_casts_var_eval ge e le m rhs v src Esp Hev) as [Hsrc Hpts].
    destruct (Z.eqb dst src) eqn:Eeq.
    + apply Z.eqb_eq in Eeq; subst src.
      eapply gamma_rel_bundle_ext_le with (le1 := le); [|unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption].
      intro k; destruct (Pos.eq_dec k (pos_of_z dst)) as [-> | Hne];
        [rewrite Maps.PTree.gss; exact Hpts | rewrite Maps.PTree.gso by exact Hne; reflexivity].
    + apply Z.eqb_neq in Eeq.
      unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
      * intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HrK r Hold)].
        eapply copy_rels_for_var_sound; eassumption.
      * intros p Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HcK p Hold)].
        destruct (existsb (Z.eqb src) (rb_cstrs rb)) eqn:Ecs; [|contradiction].
        apply existsb_exists in Ecs; destruct Ecs as [p0 [Hinp0 Heq0]]; apply Z.eqb_eq in Heq0; subst p0.
        destruct Hnew as [<- | []].
        destruct (Hc src Hinp0) as [_ [b [ofs [Hpt0 Hcs]]]].
        rewrite Hpts in Hpt0; injection Hpt0 as ->.
        split; [exact Hdst|]; exists b, ofs; rewrite Maps.PTree.gss; split; [reflexivity | exact Hcs].
      * intros p bnd Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HcbK p bnd Hold)].
        apply in_flat_map in Hnew; destruct Hnew as [[p0 bnd0] [Hinp0 Hemit]].
        destruct (Z.eqb p0 src) eqn:Ep0; [|contradiction]; apply Z.eqb_eq in Ep0; subst p0.
        destruct Hemit as [Heq | []]; injection Heq as Hp_eq Hb_eq; subst p bnd.
        destruct (Hcb src bnd0 Hinp0) as [_ [Hbnd [b [Hpt0 Hrest]]]].
        rewrite Hpts in Hpt0; injection Hpt0 as ->.
        repeat split; try assumption; exists b; rewrite Maps.PTree.gss; split; [reflexivity | exact Hrest].
      * intros p1 p2 Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HdbK p1 p2 Hold)].
        destruct v as [| | | | |b ofs];
          [ .. | eapply copy_dbs_same_block_sound; [exact Hdst | exact Hsrc | exact Hpts | exact HdbK | exact HndK | exact Hnew]];
          unfold copy_dbs_for_var in Hnew; apply in_flat_map in Hnew; destruct Hnew as [[a b_] [Hin0 Hc0]];
          destruct (HdbK a b_ Hin0) as [Ha [Hb _]];
          (destruct (Z.eqb a src) eqn:Ea;
            [ destruct Hc0 as [Heq | []]; injection Heq as <- <-;
              repeat split; try assumption; intros b1 o1 b2 o2 Hp1 _; rewrite Maps.PTree.gss in Hp1; discriminate
            | destruct (Z.eqb b_ src) eqn:Eb; [|contradiction];
              destruct Hc0 as [Heq | []]; injection Heq as <- <-;
              repeat split; try assumption; intros b1 o1 b2 o2 _ Hp2; rewrite Maps.PTree.gss in Hp2; discriminate ]).
  - destruct rhs; try exact Hbase_ok.
    + (* Case 2: Integer variable copy `dst = src` *)
      destruct (btype_int_repr ty) as [ir|] eqn:Eir; [|exact Hbase_ok].
      destruct (Z.gtb tid 0) eqn:Hsrc; [|exact Hbase_ok]; apply Z.gtb_gt in Hsrc.
      assert (Hpts : Maps.PTree.get (pos_of_z tid) le = Some v).
      { inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption. }
      destruct (Z.eqb dst tid) eqn:Eeq.
      * apply Z.eqb_eq in Eeq; subst tid.
        eapply gamma_rel_bundle_ext_le with (le1 := le); [|unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption].
        intro k; destruct (Pos.eq_dec k (pos_of_z dst)) as [-> | Hne];
          [rewrite Maps.PTree.gss; exact Hpts | rewrite Maps.PTree.gso by exact Hne; reflexivity].
      * apply Z.eqb_neq in Eeq.
        unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
        intros r Hin; apply in_app_iff in Hin; destruct Hin as [Heq_r | Hrest].
        -- destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[lo hi]|] eqn:Eb; [|contradiction].
           assert (Hnt : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eb; destruct ir; discriminate).
           destruct (Hge tid Hsrc Hnt) as [v' [Hpt' Hgv']]; rewrite Hpts in Hpt'; injection Hpt' as <-.
           destruct (av_bounds_for_repr_sound mb bs ir _ v lo hi Eb Hgv') as [zv [Hezv _]].
           destruct Heq_r as [<- | [<- | []]]; repeat split; try assumption;
             exists v, v, zv, zv;
             rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia);
             repeat split; try assumption; lia.
        -- apply in_app_iff in Hrest; destruct Hrest as [Hcp_r | Hold]; [|exact (HrK r Hold)].
           eapply copy_rels_for_var_sound; eassumption.
    + (* Case 3-5: KEBinop *)
      destruct op; try exact Hbase_ok.
      * (* BAdd *)
        destruct ty as [|sz sg vol|sg vol| |et vol| | | |]; try exact Hbase_ok.
        -- (* Signed/unsigned 32-bit int add *)
           destruct vol; [destruct sg; exact Hbase_ok|].
           set (ir := match sg with BSigned => IRI32 | BUnsigned => IRU32 end).
           replace (btype_int_repr (BTint sz sg false)) with (Some ir) by (destruct sg; reflexivity).
           destruct rhs1; try exact Hbase_ok.
           destruct (const_int_of_expr rhs2) as [[ir2 k]|] eqn:Eci.
           ++ destruct (Z.gtb tid 0 && btype_eqb ty (BTint sz sg false) && int_repr_eqb ir ir2 &&
                        (int_add_const_exact ae ir tid k || (int_repr_eqb ir IRI32 && rel_i32_inc_safe ae (rb_rels rb) tid k))) eqn:Egd;
                [|exact Hbase_ok].
              repeat rewrite andb_true_iff in Egd; destruct Egd as [[[Htid Ety] Eir] Hex].
              apply Z.gtb_gt in Htid; apply btype_eqb_eq in Ety; apply int_repr_eqb_eq in Eir; subst ty ir2.
              inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
              lazymatch goal with
              | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
                Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?v2,
                Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
                  inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
                  lazymatch goal with Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1 |- _ =>
                    pose proof (const_int_of_expr_sound ge e le m rhs2 ir k v2 Eci Hev2) as Hev2k;
                    assert (Hza : exists za, eval_int_repr ir v1 za /\
                      match ir with IRI32 => i32_min <= za + k <= i32_max | IRU32 => 0 <= za + k <= u32_max
                                  | IRI64 => i64_min <= za + k <= i64_max | IRU64 => 0 <= za + k <= u64_max end);
                    [ apply orb_true_iff in Hex; destruct Hex as [Hx1 | Hx2];
                      [ unfold int_add_const_exact in Hx1;
                        destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[lo hi]|] eqn:Eba; [|destruct ir; try rewrite Eba in *; discriminate];
                        assert (Hnt : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                        destruct (Hge tid Htid Hnt) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                        destruct (av_bounds_for_repr_sound mb bs ir _ v1 lo hi Eba Hgv1) as [za [Heza Hrng]];
                        exists za; split; [exact Heza|];
                        destruct ir; rewrite Eba in Hx1; apply andb_true_iff in Hx1; destruct Hx1 as [A B]; apply Z.leb_le in A; apply Z.leb_le in B; lia
                      | apply andb_true_iff in Hx2; destruct Hx2 as [Eir32 Hinc]; apply int_repr_eqb_eq in Eir32;
                        unfold ir in Eir32; destruct sg; try discriminate;
                        unfold rel_i32_inc_safe in Hinc; destruct (ae_get ae tid) as [|lo hi| | | | | | | | | | | |] eqn:Eae; try discriminate;
                        destruct (Hge tid Htid ltac:(rewrite Eae; discriminate)) as [v1' [Hp1' Hgv1]];
                        rewrite Hpt1 in Hp1'; injection Hp1' as <-; rewrite Eae in Hgv1; destruct Hgv1 as [n1 [-> _]];
                        exists (Int.signed n1); split; [reflexivity|];
                        eapply rel_i32_inc_safe_sound; try eassumption; try reflexivity;
                        unfold rel_i32_inc_safe; rewrite Eae; exact Hinc ]
                    | destruct Hza as [za [Heza Hrng]];
                      rewrite !to_clight_expr_typeof in Hsem; cbn [clight_typeof] in Hsem;
                      assert (Hty2 : clight_typeof rhs2 = BTint BI32 sg false)
                        by (rewrite (const_int_of_expr_typeof _ _ _ Eci); unfold ir; destruct sg; reflexivity);
                      assert (Hsz32_or : Cop.sem_binary_operation ge Cop.Oadd v1 (to_ctype (BTint sz sg false)) v2 (to_ctype (BTint BI32 sg false)) m = Some v ->
                                         eval_int_repr ir v (za + k));
                      [ intro Hsem'; destruct sz, sg;
                        destruct v1 as [|n1| | | |]; destruct v2 as [|n2| | | |]; simpl in Heza, Hev2k; try contradiction; subst za k;
                        cbn [to_ctype to_intsize to_signedness to_attr] in Hsem';
                        cbv [Cop.sem_binary_operation Cop.sem_add Cop.classify_add Cop.sem_binarith Cop.binarith_type
                             Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem';
                        change Archi.ptr64 with true in Hsem'; cbv beta iota in Hsem'; injection Hsem' as <-;
                        simpl; first [ rewrite Int.add_signed, Int.signed_repr | unfold Int.add; rewrite Int.unsigned_repr ];
                        try reflexivity;
                        unfold i32_min, i32_max, u32_max, Int.min_signed, Int.max_signed, Int.max_unsigned,
                               Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia
                      | rewrite Hty2 in Hsem; specialize (Hsz32_or Hsem);
                        unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                        [ intros r Hin; apply in_app_iff in Hin; destruct Hin as [Heqs | Hrest];
                          [ destruct (negb (Z.eqb dst tid)) eqn:Hne; [|contradiction];
                            apply negb_true_iff, Z.eqb_neq in Hne;
                            destruct Heqs as [<- | [<- | []]]; repeat split; try assumption;
                            [ exists v, v1, (za + k), za; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; lia
                            | exists v1, v, za, (za + k); rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; lia ]
                          | apply in_app_iff in Hrest; destruct Hrest as [Hsh | Hold]; [|exact (HrK r Hold)];
                            eapply shift_diff_rels_sound; eassumption ]
                        | intros cp Hin; apply in_app_iff in Hin; destruct Hin as [Hnewcp | Hold]; [|exact (HcpK cp Hold)];
                          destruct (Z.eqb dst tid && Z.eqb k 1) eqn:Einc; [|contradiction];
                          apply andb_true_iff in Einc; destruct Einc as [Edt Ek1];
                          apply Z.eqb_eq in Edt; apply Z.eqb_eq in Ek1; subst tid k;
                          unfold advance_cps_on_inc in Hnewcp; apply in_flat_map in Hnewcp; destruct Hnewcp as [cp0 [Hincp0 Hemit]];
                          destruct (Z.eqb (cpe_idx cp0) dst && int_repr_eqb (cpe_ir cp0) ir &&
                                    negb (Z.eqb (cpe_dst cp0) dst) && negb (Z.eqb (cpe_src cp0) dst)) eqn:Em; [|contradiction];
                          repeat rewrite andb_true_iff in Em; destruct Em as [[[Ei Eir0] Hnd1] Hnd2];
                          apply Z.eqb_eq in Ei; apply int_repr_eqb_eq in Eir0;
                          apply negb_true_iff, Z.eqb_neq in Hnd1; apply negb_true_iff, Z.eqb_neq in Hnd2;
                          destruct Hemit as [<- | []];
                          destruct (Hcp cp0 Hincp0) as [Hd0 [Hs0 [Hi0 [Hl0 [bd [bsrc [vi [zi [Hpd [Hps [Hpi [Hevi [Hneqb [Hlen Hcopy]]]]]]]]]]]]]];
                          rewrite Ei, Eir0 in *; rewrite Hpt1 in Hpi; injection Hpi as <-;
                          assert (za = zi) by (eapply eval_int_repr_det; eassumption); subst zi;
                          repeat split; try assumption; exists bd, bsrc, v, (za + 1);
                          simpl; rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                          repeat split; try assumption; intros j Hj; apply Hcopy; lia ] ] ]
                  end
              end.
           ++ (* dst = a + b (two temps) *)
              destruct rhs2; try exact Hbase_ok.
              destruct (Z.gtb tid 0 && Z.gtb tid0 0 && btype_eqb ty (BTint sz sg false) &&
                        btype_eqb ty0 (BTint sz sg false) && negb (Z.eqb tid dst) && negb (Z.eqb tid0 dst)) eqn:Egd;
                [|exact Hbase_ok].
              repeat rewrite andb_true_iff in Egd; destruct Egd as [[[[[Ht1 Ht2] Et1] Et2] Hn1] Hn2].
              apply Z.gtb_gt in Ht1; apply Z.gtb_gt in Ht2; apply btype_eqb_eq in Et1; apply btype_eqb_eq in Et2;
              apply negb_true_iff, Z.eqb_neq in Hn1; apply negb_true_iff, Z.eqb_neq in Hn2; subst ty ty0.
              destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[la ha]|] eqn:Eba; [|exact Hbase_ok].
              destruct (av_bounds_for_repr ir (ae_get ae tid0)) as [[lb hb]|] eqn:Ebb; [|exact Hbase_ok].
              destruct (match ir with
                        | IRI32 => Z.leb i32_min (la + lb) && Z.leb (ha + hb) i32_max
                        | IRU32 => Z.leb 0 (la + lb) && Z.leb (ha + hb) u32_max
                        | IRI64 => Z.leb i64_min (la + lb) && Z.leb (ha + hb) i64_max
                        | IRU64 => Z.leb 0 (la + lb) && Z.leb (ha + hb) u64_max
                        end) eqn:Eex; [|exact Hbase_ok].
              inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
              lazymatch goal with
              | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
                Hev2 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid0) _) ?v2,
                Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
                  inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
                  inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
                  lazymatch goal with
                  | Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1,
                    Hpt2 : Maps.PTree.get (pos_of_z tid0) le = Some v2 |- _ =>
                      assert (Hnt1 : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                      assert (Hnt2 : ae_get ae tid0 <> AVTop) by (intro Ht; rewrite Ht in Ebb; destruct ir; discriminate);
                      destruct (Hge tid Ht1 Hnt1) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                      destruct (Hge tid0 Ht2 Hnt2) as [v2' [Hp2' Hgv2]]; rewrite Hpt2 in Hp2'; injection Hp2' as <-;
                      destruct (av_bounds_for_repr_sound mb bs ir _ v1 la ha Eba Hgv1) as [za [Heza Hrga]];
                      destruct (av_bounds_for_repr_sound mb bs ir _ v2 lb hb Ebb Hgv2) as [zb [Hezb Hrgb]];
                      assert (Hvsum : eval_int_repr ir v (za + zb));
                      [ first [ eapply (eval_binop_int_exact _ BAdd (BTint sz sg false)) | eapply (eval_binop_int_exact _ BAdd (BTlong sg false)) ]; [|left; reflexivity | exact Heza | exact Hezb | | exact Hsem];
                        [ unfold ir; destruct sg; reflexivity
                        | destruct ir; apply andb_true_iff in Eex; destruct Eex as [A B]; apply Z.leb_le in A; apply Z.leb_le in B; lia ]
                      | unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                        intros r Hin; destruct Hin as [<- | Hrest];
                        [ repeat split; try assumption; exists v, v1, v2, (za + zb), za, zb;
                          rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                          repeat split; try assumption; lia
                        | apply in_app_iff in Hrest; destruct Hrest as [Hsh | Hold]; [|exact (HrK r Hold)];
                          apply in_flat_map in Hsh; destruct Hsh as [r0 [Hin0 Hemit]];
                          destruct r0 as [|l lir orig oir k | | |]; try contradiction;
                          destruct (Z.eqb l tid && int_repr_eqb lir ir && int_repr_eqb oir ir && negb (Z.eqb orig dst) &&
                                    match rel_diff_ub (rb_rels rb) orig ir tid ir with Some d2 => Z.eqb (k + d2) 0 | None => false end) eqn:Em;
                            [|contradiction];
                          repeat rewrite andb_true_iff in Em; destruct Em as [[[[El Elir] Eoir] Hnorg] Ed2];
                          apply Z.eqb_eq in El; apply int_repr_eqb_eq in Elir; apply int_repr_eqb_eq in Eoir;
                          apply negb_true_iff, Z.eqb_neq in Hnorg; subst l lir oir;
                          destruct (rel_diff_ub (rb_rels rb) orig ir tid ir) as [d2|] eqn:Edu; [|discriminate];
                          apply Z.eqb_eq in Ed2; destruct Hemit as [<- | []];
                          destruct (Hr _ Hin0) as [_ [Horg [vl0 [vorg [zl0 [zorg [Hpl0 [Hporg [Hel0 [Heorg Hle1]]]]]]]]]];
                          rewrite Hpt1 in Hpl0; injection Hpl0 as <-;
                          assert (za = zl0) by (eapply eval_int_repr_det; eassumption); subst zl0;
                          pose proof (rel_diff_ub_sound bs le (rb_rels rb) orig ir tid ir d2 vorg v1 zorg za Hr Edu Hporg Hpt1 Heorg Heza) as Hle2;
                          repeat split; try assumption; exists v, vorg, v2, (za + zb), zorg, zb;
                          rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                          repeat split; try assumption; lia ] ]
                  end
              end.
        -- (* Signed/unsigned 64-bit long add *)
           destruct vol; [destruct sg; exact Hbase_ok|].
           set (ir := match sg with BSigned => IRI64 | BUnsigned => IRU64 end).
           replace (btype_int_repr (BTlong sg false)) with (Some ir) by (destruct sg; reflexivity).
           destruct rhs1; try exact Hbase_ok.
           destruct (const_int_of_expr rhs2) as [[ir2 k]|] eqn:Eci.
           ++ destruct (Z.gtb tid 0 && btype_eqb ty (BTlong sg false) && int_repr_eqb ir ir2 &&
                        (int_add_const_exact ae ir tid k || (int_repr_eqb ir IRI32 && rel_i32_inc_safe ae (rb_rels rb) tid k))) eqn:Egd;
                [|exact Hbase_ok].
              repeat rewrite andb_true_iff in Egd; destruct Egd as [[[Htid Ety] Eir] Hex].
              apply Z.gtb_gt in Htid; apply btype_eqb_eq in Ety; apply int_repr_eqb_eq in Eir; subst ty ir2.
              assert (Hex1 : int_add_const_exact ae ir tid k = true)
                by (apply orb_true_iff in Hex; destruct Hex as [H1 | H2]; [exact H1 | unfold ir in H2; destruct sg; discriminate]).
              inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
              lazymatch goal with
              | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
                Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?v2,
                Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
                  inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
                  lazymatch goal with Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1 |- _ =>
                    pose proof (const_int_of_expr_sound ge e le m rhs2 ir k v2 Eci Hev2) as Hev2k;
                    unfold int_add_const_exact in Hex1;
                    destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[lo hi]|] eqn:Eba; [|destruct ir; try rewrite Eba in *; discriminate];
                    assert (Hnt : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                    destruct (Hge tid Htid Hnt) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                    destruct (av_bounds_for_repr_sound mb bs ir _ v1 lo hi Eba Hgv1) as [za [Heza Hrng]];
                    assert (Hty2 : clight_typeof rhs2 = BTlong sg false)
                      by (rewrite (const_int_of_expr_typeof _ _ _ Eci); unfold ir; destruct sg; reflexivity);
                    rewrite !to_clight_expr_typeof, Hty2 in Hsem; cbn [clight_typeof] in Hsem;
                    assert (Hvsum : eval_int_repr ir v (za + k));
                    [ eapply (eval_binop_int_exact _ BAdd (BTlong sg false)); [|left; reflexivity | exact Heza | exact Hev2k | | exact Hsem];
                      [ unfold ir; destruct sg; reflexivity
                      | destruct ir; rewrite Eba in Hex1; apply andb_true_iff in Hex1; destruct Hex1 as [A B]; apply Z.leb_le in A; apply Z.leb_le in B; lia ]
                    | unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                      [ intros r Hin; apply in_app_iff in Hin; destruct Hin as [Heqs | Hrest];
                        [ destruct (negb (Z.eqb dst tid)) eqn:Hne; [|contradiction];
                          apply negb_true_iff, Z.eqb_neq in Hne;
                          destruct Heqs as [<- | [<- | []]]; repeat split; try assumption;
                          [ exists v, v1, (za + k), za; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; lia
                          | exists v1, v, za, (za + k); rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; lia ]
                        | apply in_app_iff in Hrest; destruct Hrest as [Hsh | Hold]; [|exact (HrK r Hold)];
                          eapply shift_diff_rels_sound; eassumption ]
                      | intros cp Hin; apply in_app_iff in Hin; destruct Hin as [Hnewcp | Hold]; [|exact (HcpK cp Hold)];
                        destruct (Z.eqb dst tid && Z.eqb k 1) eqn:Einc; [|contradiction];
                        apply andb_true_iff in Einc; destruct Einc as [Edt Ek1];
                        apply Z.eqb_eq in Edt; apply Z.eqb_eq in Ek1; subst tid k;
                        unfold advance_cps_on_inc in Hnewcp; apply in_flat_map in Hnewcp; destruct Hnewcp as [cp0 [Hincp0 Hemit]];
                        destruct (Z.eqb (cpe_idx cp0) dst && int_repr_eqb (cpe_ir cp0) ir &&
                                  negb (Z.eqb (cpe_dst cp0) dst) && negb (Z.eqb (cpe_src cp0) dst)) eqn:Em; [|contradiction];
                        repeat rewrite andb_true_iff in Em; destruct Em as [[[Ei Eir0] Hnd1] Hnd2];
                        apply Z.eqb_eq in Ei; apply int_repr_eqb_eq in Eir0;
                        apply negb_true_iff, Z.eqb_neq in Hnd1; apply negb_true_iff, Z.eqb_neq in Hnd2;
                        destruct Hemit as [<- | []];
                        destruct (Hcp cp0 Hincp0) as [Hd0 [Hs0 [Hi0 [Hl0 [bd [bsrc [vi [zi [Hpd [Hps [Hpi [Hevi [Hneqb [Hlen Hcopy]]]]]]]]]]]]]];
                        rewrite Ei, Eir0 in *; rewrite Hpt1 in Hpi; injection Hpi as <-;
                        assert (za = zi) by (eapply eval_int_repr_det; eassumption); subst zi;
                        repeat split; try assumption; exists bd, bsrc, v, (za + 1);
                        simpl; rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                        repeat split; try assumption; intros j Hj; apply Hcopy; lia ] ]
                  end
              end.
           ++ (* dst = a + b (two 64-bit temps) *)
              destruct rhs2; try exact Hbase_ok.
              destruct (Z.gtb tid 0 && Z.gtb tid0 0 && btype_eqb ty (BTlong sg false) &&
                        btype_eqb ty0 (BTlong sg false) && negb (Z.eqb tid dst) && negb (Z.eqb tid0 dst)) eqn:Egd;
                [|exact Hbase_ok].
              repeat rewrite andb_true_iff in Egd; destruct Egd as [[[[[Ht1 Ht2] Et1] Et2] Hn1] Hn2].
              apply Z.gtb_gt in Ht1; apply Z.gtb_gt in Ht2; apply btype_eqb_eq in Et1; apply btype_eqb_eq in Et2;
              apply negb_true_iff, Z.eqb_neq in Hn1; apply negb_true_iff, Z.eqb_neq in Hn2; subst ty ty0.
              destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[la ha]|] eqn:Eba; [|exact Hbase_ok].
              destruct (av_bounds_for_repr ir (ae_get ae tid0)) as [[lb hb]|] eqn:Ebb; [|exact Hbase_ok].
              destruct (match ir with
                        | IRI32 => Z.leb i32_min (la + lb) && Z.leb (ha + hb) i32_max
                        | IRU32 => Z.leb 0 (la + lb) && Z.leb (ha + hb) u32_max
                        | IRI64 => Z.leb i64_min (la + lb) && Z.leb (ha + hb) i64_max
                        | IRU64 => Z.leb 0 (la + lb) && Z.leb (ha + hb) u64_max
                        end) eqn:Eex; [|exact Hbase_ok].
              inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
              lazymatch goal with
              | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
                Hev2 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid0) _) ?v2,
                Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
                  inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
                  inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
                  lazymatch goal with
                  | Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1,
                    Hpt2 : Maps.PTree.get (pos_of_z tid0) le = Some v2 |- _ =>
                      assert (Hnt1 : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                      assert (Hnt2 : ae_get ae tid0 <> AVTop) by (intro Ht; rewrite Ht in Ebb; destruct ir; discriminate);
                      destruct (Hge tid Ht1 Hnt1) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                      destruct (Hge tid0 Ht2 Hnt2) as [v2' [Hp2' Hgv2]]; rewrite Hpt2 in Hp2'; injection Hp2' as <-;
                      destruct (av_bounds_for_repr_sound mb bs ir _ v1 la ha Eba Hgv1) as [za [Heza Hrga]];
                      destruct (av_bounds_for_repr_sound mb bs ir _ v2 lb hb Ebb Hgv2) as [zb [Hezb Hrgb]];
                      assert (Hvsum : eval_int_repr ir v (za + zb));
                      [ first [ eapply (eval_binop_int_exact _ BAdd (BTint sz sg false)) | eapply (eval_binop_int_exact _ BAdd (BTlong sg false)) ]; [|left; reflexivity | exact Heza | exact Hezb | | exact Hsem];
                        [ unfold ir; destruct sg; reflexivity
                        | destruct ir; apply andb_true_iff in Eex; destruct Eex as [A B]; apply Z.leb_le in A; apply Z.leb_le in B; lia ]
                      | unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                        intros r Hin; destruct Hin as [<- | Hrest];
                        [ repeat split; try assumption; exists v, v1, v2, (za + zb), za, zb;
                          rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                          repeat split; try assumption; lia
                        | apply in_app_iff in Hrest; destruct Hrest as [Hsh | Hold]; [|exact (HrK r Hold)];
                          apply in_flat_map in Hsh; destruct Hsh as [r0 [Hin0 Hemit]];
                          destruct r0 as [|l lir orig oir k | | |]; try contradiction;
                          destruct (Z.eqb l tid && int_repr_eqb lir ir && int_repr_eqb oir ir && negb (Z.eqb orig dst) &&
                                    match rel_diff_ub (rb_rels rb) orig ir tid ir with Some d2 => Z.eqb (k + d2) 0 | None => false end) eqn:Em;
                            [|contradiction];
                          repeat rewrite andb_true_iff in Em; destruct Em as [[[[El Elir] Eoir] Hnorg] Ed2];
                          apply Z.eqb_eq in El; apply int_repr_eqb_eq in Elir; apply int_repr_eqb_eq in Eoir;
                          apply negb_true_iff, Z.eqb_neq in Hnorg; subst l lir oir;
                          destruct (rel_diff_ub (rb_rels rb) orig ir tid ir) as [d2|] eqn:Edu; [|discriminate];
                          apply Z.eqb_eq in Ed2; destruct Hemit as [<- | []];
                          destruct (Hr _ Hin0) as [_ [Horg [vl0 [vorg [zl0 [zorg [Hpl0 [Hporg [Hel0 [Heorg Hle1]]]]]]]]]];
                          rewrite Hpt1 in Hpl0; injection Hpl0 as <-;
                          assert (za = zl0) by (eapply eval_int_repr_det; eassumption); subst zl0;
                          pose proof (rel_diff_ub_sound bs le (rb_rels rb) orig ir tid ir d2 vorg v1 zorg za Hr Edu Hporg Hpt1 Heorg Heza) as Hle2;
                          repeat split; try assumption; exists v, vorg, v2, (za + zb), zorg, zb;
                          rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                          repeat split; try assumption; lia ] ]
                  end
              end.
        -- (* Pointer addition `dst = p + idx` or `dst = (p + idx) + k` *)
           destruct vol; [exact Hbase_ok|].
           destruct (btype_eqb (clight_typeof rhs1) (BTpointer et false) &&
                     Z.eqb (btype_elem_size et) 1 &&
                     rel_expr_ub_free ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb) (KEBinop BAdd rhs1 rhs2 (BTpointer et false))) eqn:Egd;
             [|exact Hbase_ok].
           repeat rewrite andb_true_iff in Egd; destruct Egd as [[Htp He1] Hub].
           apply btype_eqb_eq in Htp; apply Z.eqb_eq in He1.
           destruct (strip_ptr_casts_var rhs1) as [pid|] eqn:Esp1;
           destruct (expr_int_bounds ae rhs2) as [[[ir lo] hi]|] eqn:Eidx; try exact Hbase_ok.
           ++ destruct (Z.eqb lo hi && Z.ltb 0 lo &&
                        (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) (rb_cstrs rb))) eqn:Ecst.
              ** repeat rewrite andb_true_iff in Ecst; destruct Ecst as [[Eeq Hlo] Hsrc].
                 apply Z.eqb_eq in Eeq; apply Z.ltb_lt in Hlo; subst hi.
                 inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
                 lazymatch goal with
                 | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs1) ?v1,
                   Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?v2,
                   Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
                   rewrite !to_clight_expr_typeof, Htp in Hsem;
                   destruct (strip_ptr_casts_var_eval ge e le m rhs1 v1 pid Esp1 Hev1) as [Hpid Hptp];
                   destruct (ptr_var_is_vptr mb bs ae le m (rb_cstrs rb) pid v1 Hpid Hge Hc Hsrc Hptp) as [b [ofs [Hv1 _]]]; subst v1;
                   destruct (eval_ptr_add_exact ge e le m mb bs ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb)
                               rhs1 rhs2 et b ofs v2 v ir lo lo Hmok Hge Hr Hc Hca Htp He1 Hub Eidx ltac:(lia) Hev1 Hev2 Hsem)
                     as [z [ofs' [_ [Hrng [Hv_eq [Hofs' Hle']]]]]];
                   assert (z = lo) by lia; subst z v;
                   unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                   [ intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hsh | Hold]; [|exact (HrK r Hold)];
                     eapply shift_rem_rels_sound; eassumption
                   | intros p Hin; apply in_app_iff in Hin; destruct Hin as [Hnc | Hold]; [|exact (HcK p Hold)];
                     destruct (Z.eqb lo 1 && existsb (Z.eqb pid) (rb_cstrs rb) &&
                               cstr_known_non_nul ae (rb_rels rb) (rb_cals rb) pid) eqn:Enc; [|contradiction];
                     repeat rewrite andb_true_iff in Enc; destruct Enc as [[E1 Hinc] Hnn];
                     apply Z.eqb_eq in E1; subst lo;
                     apply existsb_exists in Hinc; destruct Hinc as [p0 [Hinp Heqp]]; apply Z.eqb_eq in Heqp; subst p0;
                     destruct Hnc as [<- | []];
                     destruct (Hc pid Hinp) as [_ [b0 [ofs0 [Hptc [H0 [Hlt [Hbm [k [Hk [Hva Hld0]]]]]]]]]];
                     rewrite Hptp in Hptc; injection Hptc as <- <-;
                     pose proof (cstr_known_non_nul_sound mb bs ae (rb_rels rb) (rb_cals rb) le m pid b ofs Hge Hr Hca Hnn Hptp) as Hne0;
                     assert (Hlt_k : Ptrofs.unsigned ofs < k)
                       by (assert (Ptrofs.unsigned ofs <> k) by (intro Heq; rewrite Heq in Hne0; contradiction); lia);
                     split; [exact Hdst|]; exists b, ofs'; rewrite Maps.PTree.gss; split; [reflexivity|];
                     unfold cstr_nul_terminated; repeat split; try lia;
                     exists k; split; [lia | split; [intros j0 Hj0; apply Hva; lia | exact Hld0]]
                   | intros p1 p2 Hin; apply in_app_iff in Hin; destruct Hin as [Hnd | Hold]; [|exact (HdbK p1 p2 Hold)];
                     eapply copy_dbs_same_block_sound; [exact Hdst | exact Hpid | exact Hptp | exact HdbK | exact HndK | exact Hnd] ]
                 end.
              ** destruct (unwrap_int_temp rhs2) as [[vid vir]|] eqn:Eunw; [|exact Hbase_ok].
                 destruct (Z.leb 0 lo && (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) (rb_cstrs rb))) eqn:Evr;
                   [|exact Hbase_ok].
                 apply andb_true_iff in Evr; destruct Evr as [Hlo Hsrc]; apply Z.leb_le in Hlo.
                 inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
                 lazymatch goal with
                 | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs1) ?v1,
                   Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?v2,
                   Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
                   rewrite !to_clight_expr_typeof, Htp in Hsem;
                   destruct (strip_ptr_casts_var_eval ge e le m rhs1 v1 pid Esp1 Hev1) as [Hpid Hptp];
                   destruct (ptr_var_is_vptr mb bs ae le m (rb_cstrs rb) pid v1 Hpid Hge Hc Hsrc Hptp) as [b [ofs [Hv1 _]]]; subst v1;
                   destruct (eval_ptr_add_exact ge e le m mb bs ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb)
                               rhs1 rhs2 et b ofs v2 v ir lo hi Hmok Hge Hr Hc Hca Htp He1 Hub Eidx Hlo Hev1 Hev2 Hsem)
                     as [z [ofs' [Hevz [_ [Hv_eq [Hofs' Hle']]]]]]; subst v;
                   destruct (unwrap_int_temp_eval ge e le m mb bs ae rhs2 v2 vid vir ir lo hi
                               (proj1 Hmok) Hge Eunw Eidx Hlo Hev2) as [vv [z' [Hptv [Hevir' [Hevir2 _]]]]];
                   assert (z = z') by (eapply eval_int_repr_det; eassumption); subst z';
                   unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                   [ intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hder | Hold]; [|exact (HrK r Hold)];
                     eapply derive_rem_from_subdef_sound; try eassumption; lia
                   | intros p1 p2 Hin; apply in_app_iff in Hin; destruct Hin as [Hnd | Hold]; [|exact (HdbK p1 p2 Hold)];
                     eapply copy_dbs_same_block_sound; [exact Hdst | exact Hpid | exact Hptp | exact HdbK | exact HndK | exact Hnd] ]
                 end.
           ++ (* Nested `(pid + vid) + k` *)
              destruct rhs1; try exact Hbase_ok; destruct op; try exact Hbase_ok.
              destruct ty as [| | | |et0 vol0| | | |]; try exact Hbase_ok; destruct vol0; [exact Hbase_ok|].
              destruct (btype_eqb (clight_typeof rhs1_1) (BTpointer et0 false) &&
                        Z.eqb (btype_elem_size et0) 1 && Z.eqb lo hi && Z.leb 0 lo) eqn:Egd0; [|exact Hbase_ok].
              repeat rewrite andb_true_iff in Egd0; destruct Egd0 as [[[Htp0 He0] Eeq2] Hlo2].
              apply btype_eqb_eq in Htp0; apply Z.eqb_eq in He0; apply Z.eqb_eq in Eeq2; apply Z.leb_le in Hlo2; subst hi.
              destruct (strip_ptr_casts_var rhs1_1) as [pid|] eqn:Esp0; [|exact Hbase_ok].
              destruct (unwrap_int_temp rhs1_2) as [[vid vir]|] eqn:Eunw0; [|exact Hbase_ok].
              destruct (expr_int_bounds ae rhs1_2) as [[[ir0 lo0] hi0]|] eqn:Eidx0; [|exact Hbase_ok].
              destruct (Z.leb 0 lo0 && (av_is_nonnull_ptr (ae_get ae pid) || existsb (Z.eqb pid) (rb_cstrs rb))) eqn:Esrc0;
                [|exact Hbase_ok].
              apply andb_true_iff in Esrc0; destruct Esrc0 as [Hlo0 Hsrc0]; apply Z.leb_le in Hlo0.
              inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
              lazymatch goal with
              | Hev_mid : Clight.eval_expr _ _ _ _ (Clight.Ebinop Cop.Oadd (to_clight_expr rhs1_1) (to_clight_expr rhs1_2) _) ?vmid,
                Hev_r2 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?vr2,
                Hsem_outer : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
                change (Clight.Ebinop Cop.Oadd (to_clight_expr rhs1_1) (to_clight_expr rhs1_2) (to_ctype (BTpointer et0 false)))
                  with (to_clight_expr (KEBinop BAdd rhs1_1 rhs1_2 (BTpointer et0 false))) in Hev_mid, Hsem_outer;
                cbn [clight_typeof] in Htp; injection Htp as ->;
                rewrite !to_clight_expr_typeof in Hsem_outer; cbn [clight_typeof] in Hsem_outer;
                assert (Hmid_ub : rel_expr_ub_free ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb)
                          (KEBinop BAdd rhs1_1 rhs1_2 (BTpointer et false)) = true);
                [ unfold rel_expr_ub_free in Hub |- *; apply orb_true_iff in Hub; apply orb_true_iff; destruct Hub as [Habs | Hrel];
                  [ left; remember (KEBinop BAdd rhs1_1 rhs1_2 (BTpointer et false)) as inner_e;
                    cbn [abs_expr_ub_free] in Habs; repeat rewrite andb_true_iff in Habs; tauto
                  | remember (KEBinop BAdd rhs1_1 rhs1_2 (BTpointer et false)) as inner_e;
                    destruct (rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) (KEBinop BAdd inner_e rhs2 (BTpointer et false))) eqn:Einfo;
                    [ right; cbn [rel_ptr_expr_info] in Einfo;
                      replace (clight_typeof inner_e) with (BTpointer et false) in Einfo by (subst inner_e; reflexivity);
                      replace (strip_ptr_casts_var inner_e) with (@None Z) in Einfo by (subst inner_e; reflexivity);
                      rewrite He1, btype_eqb_refl, Eidx in Einfo;
                      replace (Z.leb 0 lo) with true in Einfo by (symmetry; apply Z.leb_le; exact Hlo2); simpl in Einfo;
                      destruct (rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) inner_e); [reflexivity | discriminate]
                    | cbv iota in Hrel; repeat rewrite andb_true_iff in Hrel; destruct Hrel as [_ Hrel];
                      replace (strip_ptr_casts_var inner_e) with (@None Z) in Hrel by (subst inner_e; reflexivity); discriminate ] ]
                | inversion Hev_mid; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
                  lazymatch goal with
                  | Hev_p0 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs1_1) ?vp0,
                    Hev_idx0 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs1_2) ?vidx0,
                    Hsem_inner : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some vmid |- _ =>
                    rewrite !to_clight_expr_typeof, Htp0 in Hsem_inner;
                    destruct (strip_ptr_casts_var_eval ge e le m rhs1_1 vp0 pid Esp0 Hev_p0) as [Hpid Hptp];
                    destruct (ptr_var_is_vptr mb bs ae le m (rb_cstrs rb) pid vp0 Hpid Hge Hc Hsrc0 Hptp) as [b [ofs [Hv0 _]]]; subst vp0;
                    destruct (eval_ptr_add_exact ge e le m mb bs ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb)
                                rhs1_1 rhs1_2 et b ofs vidx0 vmid ir0 lo0 hi0 Hmok Hge Hr Hc Hca Htp0 He0 Hmid_ub Eidx0 Hlo0 Hev_p0 Hev_idx0 Hsem_inner)
                      as [z0 [ofs1 [Hevz0 [_ [Hvmid [Hofs1 _]]]]]]; subst vmid;
                    destruct (eval_ptr_add_exact ge e le m mb bs ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb)
                                (KEBinop BAdd rhs1_1 rhs1_2 (BTpointer et false)) rhs2 et b ofs1 vr2 v ir lo lo Hmok Hge Hr Hc Hca eq_refl He1 Hub Eidx Hlo2 Hev_mid Hev_r2 Hsem_outer)
                      as [z2 [ofs2 [_ [Hrng2 [Hv_eq [Hofs2 Hle2]]]]]];
                    assert (z2 = lo) by lia; subst z2 v;
                    destruct (unwrap_int_temp_eval ge e le m mb bs ae rhs1_2 vidx0 vid vir ir0 lo0 hi0
                                (proj1 Hmok) Hge Eunw0 Eidx0 Hlo0 Hev_idx0) as [vv [z0' [Hptv [Hevir' [Hevir2 _]]]]];
                    assert (z0 = z0') by (eapply eval_int_repr_det; eassumption); subst z0';
                    unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                    [ intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hder | Hold]; [|exact (HrK r Hold)];
                      eapply derive_rem_from_subdef_sound; try eassumption; lia
                    | intros p1 p2 Hin; apply in_app_iff in Hin; destruct Hin as [Hnd | Hold]; [|exact (HdbK p1 p2 Hold)];
                      eapply copy_dbs_same_block_sound; [exact Hdst | exact Hpid | exact Hptp | exact HdbK | exact HndK | exact Hnd] ]
                  end ]
              end.
      * (* BSub *)
        destruct ty as [|sz sg vol|sg vol| | | | | |]; try exact Hbase_ok; destruct vol; [destruct sg; exact Hbase_ok | | destruct sg; exact Hbase_ok |];
        [ set (ir := match sg with BSigned => IRI32 | BUnsigned => IRU32 end);
          replace (btype_int_repr (BTint sz sg false)) with (Some ir) by (destruct sg; reflexivity)
        | set (ir := match sg with BSigned => IRI64 | BUnsigned => IRU64 end);
          replace (btype_int_repr (BTlong sg false)) with (Some ir) by (destruct sg; reflexivity) ];
        destruct rhs1; try exact Hbase_ok;
        destruct (const_int_of_expr rhs2) as [[ir2 k]|] eqn:Eci.
        -- (* 32-bit `dst = a - k` *)
           destruct (Z.gtb tid 0 && btype_eqb ty (BTint sz sg false) && int_repr_eqb ir ir2) eqn:Egd; [|exact Hbase_ok].
           repeat rewrite andb_true_iff in Egd; destruct Egd as [[Htid Ety] Eir].
           apply Z.gtb_gt in Htid; apply btype_eqb_eq in Ety; apply int_repr_eqb_eq in Eir; subst ty ir2.
           inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
           lazymatch goal with
           | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
             Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?v2,
             Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
               inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
               lazymatch goal with Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1 |- _ =>
                 pose proof (const_int_of_expr_sound ge e le m rhs2 ir k v2 Eci Hev2) as Hev2k;
                 assert (Hty2 : clight_typeof rhs2 = BTint BI32 sg false)
                   by (rewrite (const_int_of_expr_typeof _ _ _ Eci); unfold ir; destruct sg; reflexivity);
                 rewrite !to_clight_expr_typeof, Hty2 in Hsem; cbn [clight_typeof] in Hsem;
                 destruct (int_add_const_exact ae ir tid (-k)) eqn:Hex;
                 [ unfold int_add_const_exact in Hex;
                   destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[lo hi]|] eqn:Eba; [|destruct ir; try rewrite Eba in *; discriminate];
                   assert (Hnt : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                   destruct (Hge tid Htid Hnt) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                   destruct (av_bounds_for_repr_sound mb bs ir _ v1 lo hi Eba Hgv1) as [za [Heza Hrng]];
                   assert (Hvsub : eval_int_repr ir v (za - k));
                   [ destruct sz, sg; destruct v1 as [|n1| | | |]; destruct v2 as [|n2| | | |]; simpl in Heza, Hev2k; try contradiction; subst za k;
                     cbn [to_ctype to_intsize to_signedness to_attr] in Hsem;
                     cbv [Cop.sem_binary_operation Cop.sem_sub Cop.classify_sub Cop.sem_binarith Cop.binarith_type
                          Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
                     change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem; injection Hsem as <-;
                     unfold ir in *; rewrite Eba in Hex; apply andb_true_iff in Hex; destruct Hex as [A B]; apply Z.leb_le in A; apply Z.leb_le in B;
                     simpl; first [ rewrite Int.sub_signed, Int.signed_repr | unfold Int.sub; rewrite Int.unsigned_repr ];
                     try reflexivity;
                     unfold i32_min, i32_max, u32_max, Int.min_signed, Int.max_signed, Int.max_unsigned,
                            Int.half_modulus, Int.modulus, two_power_nat in *; simpl in *; lia
                   | unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                     intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hs1 | Hrest];
                     [ eapply shift_rem_on_sub_sound; eassumption
                     | apply in_app_iff in Hrest; destruct Hrest as [Hs2 | Hrest2];
                       [ eapply shift_diff_rels_sound; try eassumption; replace (za + - k) with (za - k) by lia; exact Hvsub
                       | apply in_app_iff in Hrest2; destruct Hrest2 as [Hs3 | Hold]; [|exact (HrK r Hold)];
                         apply in_flat_map in Hs3; destruct Hs3 as [r0 [Hin0 Hemit]];
                         destruct r0 as [| |d dir x xir y yir c | |]; try contradiction;
                         destruct (Z.eqb d tid && int_repr_eqb dir ir && negb (Z.eqb x dst) && negb (Z.eqb y dst)) eqn:Em; [|contradiction];
                         repeat rewrite andb_true_iff in Em; destruct Em as [[[Ed Edir] Hnx] Hny];
                         apply Z.eqb_eq in Ed; apply int_repr_eqb_eq in Edir;
                         apply negb_true_iff, Z.eqb_neq in Hnx; apply negb_true_iff, Z.eqb_neq in Hny; subst d dir;
                         destruct Hemit as [<- | []];
                         destruct (Hr _ Hin0) as [_ [Hx [Hy [vd0 [vx0 [vy0 [zd0 [zx0 [zy0 [Hpd0 [Hpx0 [Hpy0 [Hed0 [Hex0 [Hey0 Heq0]]]]]]]]]]]]]]];
                         rewrite Hpt1 in Hpd0; injection Hpd0 as <-;
                         assert (za = zd0) by (eapply eval_int_repr_det; eassumption); subst zd0;
                         repeat split; try assumption; exists v, vx0, vy0, (za - k), zx0, zy0;
                         rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                         repeat split; try assumption; lia ] ] ]
                 | destruct (Z.eqb dst tid && Z.eqb k 1) eqn:Edec; [|exact Hbase_ok];
                   apply andb_true_iff in Edec; destruct Edec as [Edt Ek1];
                   apply Z.eqb_eq in Edt; apply Z.eqb_eq in Ek1; subst tid k;
                   unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                   intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hdec | Hold]; [|exact (HrK r Hold)];
                   unfold make_dec_of_rels, ir in Hdec; destruct sg; [contradiction|];
                   apply in_flat_map in Hdec; destruct Hdec as [r0 [Hin0 Hemit]];
                   destruct r0 as [|l lir r_ rir d | | |]; try contradiction;
                   destruct (Z.eqb r_ dst && int_repr_eqb rir IRU32 && int_repr_eqb lir IRU32 &&
                             negb (Z.eqb l dst) && Z.leb d 0 && vars_equal_by_diff (rb_rels rb) l IRU32 dst IRU32) eqn:Em;
                     [|contradiction];
                   repeat rewrite andb_true_iff in Em; destruct Em as [[[[[Er Erir] Elir] Hnl] Hd0] Heqv];
                   apply Z.eqb_eq in Er; apply int_repr_eqb_eq in Erir; apply int_repr_eqb_eq in Elir;
                   apply negb_true_iff, Z.eqb_neq in Hnl; apply Z.leb_le in Hd0; subst r_ rir lir;
                   destruct Hemit as [<- | []];
                   destruct (Hr _ Hin0) as [Hl [_ [vl [vr [zl [zr [Hpl [Hpr [Hel [Her _]]]]]]]]]];
                   rewrite Hpt1 in Hpr; injection Hpr as <-;
                   unfold vars_equal_by_diff in Heqv;
                   destruct (rel_diff_ub (rb_rels rb) l IRU32 dst IRU32) as [d1|] eqn:Ed1; try discriminate;
                   destruct (rel_diff_ub (rb_rels rb) dst IRU32 l IRU32) as [d2|] eqn:Ed2; try discriminate;
                   apply andb_true_iff in Heqv; destruct Heqv as [Hdd1 Hdd2]; apply Z.leb_le in Hdd1; apply Z.leb_le in Hdd2;
                   pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hr Ed1 Hpl Hpt1 Hel Her);
                   pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hr Ed2 Hpt1 Hpl Her Hel);
                   assert (Hz_eq : zl = zr) by lia; subst zr;
                   assert (Hsub1 : exists z1 z', eval_int_repr IRU32 v1 z1 /\ eval_int_repr IRU32 v z' /\ (z1 > 0 -> z' = z1 - 1));
                   [ destruct sz; destruct v1 as [|n1| | | |]; destruct v2 as [|n2| | | |]; simpl in Her, Hev2k; try contradiction;
                     cbn [to_ctype to_intsize to_signedness to_attr] in Hsem;
                     cbv [Cop.sem_binary_operation Cop.sem_sub Cop.classify_sub Cop.sem_binarith Cop.binarith_type
                          Cop.sem_cast Cop.classify_cast Ctypes.typeconv Ctypes.remove_attributes Ctypes.change_attributes] in Hsem;
                     change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem; injection Hsem as <-;
                     (exists (Int.unsigned n1), (Int.unsigned (Int.sub n1 n2));
                     split; [reflexivity | split; [reflexivity | intro Hgt; unfold Int.sub; rewrite <- Hev2k, Int.unsigned_repr; [reflexivity|];
                       pose proof (Int.unsigned_range n1); unfold Int.max_unsigned, Int.modulus, two_power_nat in *; simpl in *; lia]])
                   | destruct Hsub1 as [z1 [z' [Hz1 [Hz' Himp]]]];
                     assert (z1 = zl) by (eapply eval_int_repr_det; eassumption); subst z1;
                     repeat split; try assumption; try (left; reflexivity);
                     exists v, vl, z', zl; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia);
                     repeat split; assumption ] ]
               end
           end.
        -- (* 32-bit `dst = a - b` *)
           destruct rhs2; try exact Hbase_ok.
           destruct (Z.gtb tid 0 && Z.gtb tid0 0 && btype_eqb ty (BTint sz sg false) && btype_eqb ty0 (BTint sz sg false) && negb (Z.eqb tid dst) && negb (Z.eqb tid0 dst)) eqn:Egd; [|exact Hbase_ok].
           repeat rewrite andb_true_iff in Egd; destruct Egd as [[[[[Ht1 Ht2] Et1] Et2] Hn1] Hn2].
           apply Z.gtb_gt in Ht1; apply Z.gtb_gt in Ht2; apply btype_eqb_eq in Et1; apply btype_eqb_eq in Et2; apply negb_true_iff, Z.eqb_neq in Hn1; apply negb_true_iff, Z.eqb_neq in Hn2; subst ty ty0.
           destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[la ha]|] eqn:Eba; [|exact Hbase_ok].
           destruct (av_bounds_for_repr ir (ae_get ae tid0)) as [[lb hb]|] eqn:Ebb; [|exact Hbase_ok].
           destruct (match ir with IRI32 => Z.leb i32_min (la - hb) && Z.leb (ha - lb) i32_max | IRU32 => Z.leb 0 (la - hb) && Z.leb (ha - lb) u32_max | IRI64 => Z.leb i64_min (la - hb) && Z.leb (ha - lb) i64_max | IRU64 => Z.leb 0 (la - hb) && Z.leb (ha - lb) u64_max end) eqn:Eex; [|exact Hbase_ok].
           inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
           lazymatch goal with
           | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
             Hev2 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid0) _) ?v2,
             Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
               inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
               inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
               lazymatch goal with Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1, Hpt2 : Maps.PTree.get (pos_of_z tid0) le = Some v2 |- _ =>
                   assert (Hnt1 : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                   assert (Hnt2 : ae_get ae tid0 <> AVTop) by (intro Ht; rewrite Ht in Ebb; destruct ir; discriminate);
                   destruct (Hge tid Ht1 Hnt1) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                   destruct (Hge tid0 Ht2 Hnt2) as [v2' [Hp2' Hgv2]]; rewrite Hpt2 in Hp2'; injection Hp2' as <-;
                   destruct (av_bounds_for_repr_sound mb bs ir _ v1 la ha Eba Hgv1) as [za [Heza Hrga]];
                   destruct (av_bounds_for_repr_sound mb bs ir _ v2 lb hb Ebb Hgv2) as [zb [Hezb Hrgb]];
                   assert (Hvsub : eval_int_repr ir v (za - zb))
                     by (first [ eapply (eval_binop_int_exact _ BSub (BTint sz sg false)) | eapply (eval_binop_int_exact _ BSub (BTlong sg false)) ]; [unfold ir; destruct sg; reflexivity | right; reflexivity | exact Heza | exact Hezb | destruct ir; apply andb_true_iff in Eex; destruct Eex as [A B]; apply Z.leb_le in A; apply Z.leb_le in B; lia | exact Hsem]);
                   unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                   intros r Hin; destruct Hin as [<- | Hold]; [|exact (HrK r Hold)];
                   repeat split; try assumption; exists v, v1, v2, (za - zb), za, zb;
                   rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; lia
               end
           end.
        -- (* 32-bit `dst = (a - b) - k` *)
           destruct op; try exact Hbase_ok; destruct rhs1_1; try exact Hbase_ok;
             destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try exact Hbase_ok; destruct sz1, sg1, vol1; try exact Hbase_ok;
             destruct rhs1_2; try exact Hbase_ok;
             destruct ty0 as [|sz2 sg2 vol2| | | | | | |]; try exact Hbase_ok; destruct sz2, sg2, vol2; try exact Hbase_ok;
             destruct ty as [|sz3 sg3 vol3| | | | | | |]; try exact Hbase_ok; destruct sz3, sg3, vol3; try exact Hbase_ok;
             destruct ir2; try exact Hbase_ok; destruct sz, sg; try exact Hbase_ok; cbn [btype_eqb bintsize_eqb bsignedness_eqb Bool.eqb andb].
           destruct (Z.gtb tid 0 && Z.gtb tid0 0 && negb (Z.eqb tid dst) && negb (Z.eqb tid0 dst)) eqn:Egd; [|exact Hbase_ok].
           repeat rewrite andb_true_iff in Egd; destruct Egd as [[[Ha Hb] Hna] Hnb]; apply Z.gtb_gt in Ha; apply Z.gtb_gt in Hb; apply negb_true_iff, Z.eqb_neq in Hna; apply negb_true_iff, Z.eqb_neq in Hnb.
           destruct (av_bounds_for_repr IRI32 (ae_get ae tid)) as [[la ha]|] eqn:Eba; [|exact Hbase_ok]; destruct (av_bounds_for_repr IRI32 (ae_get ae tid0)) as [[lb hb]|] eqn:Ebb; [|exact Hbase_ok].
           destruct (Z.leb i32_min (la - hb) && Z.leb (ha - lb) i32_max && Z.leb i32_min (la - hb - k) && Z.leb (ha - lb - k) i32_max) eqn:Eex; [|exact Hbase_ok].
           repeat rewrite andb_true_iff in Eex; destruct Eex as [[[Ex1 Ex2] Ex3] Ex4]; apply Z.leb_le in Ex1; apply Z.leb_le in Ex2; apply Z.leb_le in Ex3; apply Z.leb_le in Ex4.
           inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
           lazymatch goal with Hev_mid : Clight.eval_expr _ _ _ _ (Clight.Ebinop Cop.Osub _ _ _) ?vmid, Hev_k : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?vk, Hsem2 : Cop.sem_binary_operation _ Cop.Osub ?vmid _ ?vk _ _ = Some v |- _ =>
               inversion Hev_mid; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
               lazymatch goal with Heva : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?va, Hevb : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid0) _) ?vb0, Hsem1 : Cop.sem_binary_operation _ Cop.Osub ?va _ ?vb0 _ _ = Some vmid |- _ =>
                   assert (Hpa : Maps.PTree.get (pos_of_z tid) le = Some va) by (inversion Heva; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption);
                   assert (Hpb : Maps.PTree.get (pos_of_z tid0) le = Some vb0) by (inversion Hevb; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); assumption);
                   destruct (Hge tid Ha ltac:(intro Ht; rewrite Ht in Eba; discriminate)) as [va' [Hpa' Hgva]]; rewrite Hpa in Hpa'; injection Hpa' as <-;
                   destruct (Hge tid0 Hb ltac:(intro Ht; rewrite Ht in Ebb; discriminate)) as [vb' [Hpb' Hgvb]]; rewrite Hpb in Hpb'; injection Hpb' as <-;
                   destruct (av_bounds_for_repr_sound mb bs IRI32 _ va la ha Eba Hgva) as [za [Heza Hrga]]; destruct (av_bounds_for_repr_sound mb bs IRI32 _ vb0 lb hb Ebb Hgvb) as [zb [Hezb Hrgb]];
                   pose proof (const_int_of_expr_sound ge e le m rhs2 IRI32 k vk Eci Hev_k) as Hevk;
                   assert (Htyk : clight_typeof rhs2 = BTint BI32 BSigned false) by (rewrite (const_int_of_expr_typeof _ _ _ Eci); reflexivity); rewrite !to_clight_expr_typeof, Htyk in Hsem2;
                   assert (Hmid : eval_int_repr IRI32 vmid (za - zb)) by (eapply (eval_binop_int_exact _ BSub (BTint BI32 BSigned false)); [reflexivity | right; reflexivity | exact Heza | exact Hezb | lia | exact Hsem1]);
                   assert (Hfin : eval_int_repr IRI32 v (za - zb - k)) by (eapply (eval_binop_int_exact _ BSub (BTint BI32 BSigned false)); [reflexivity | right; reflexivity | exact Hmid | exact Hevk | lia | exact Hsem2]);
                   unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                   intros r Hin; destruct Hin as [<- | Hold]; [|exact (HrK r Hold)];
                   repeat split; try assumption; exists v, va, vb0, (za - zb - k), za, zb;
                   rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; lia
               end
           end.
        -- destruct op; try exact Hbase_ok; destruct rhs1_1; try exact Hbase_ok; destruct ty0 as [|[] [] []| | | | | | |]; try exact Hbase_ok; destruct rhs1_2; try exact Hbase_ok; destruct ty0 as [|[] [] []| | | | | | |]; try exact Hbase_ok; destruct ty as [|[] [] []| | | | | | |]; exact Hbase_ok.
        -- (* 64-bit `dst = a - k` *)
           destruct (Z.gtb tid 0 && btype_eqb ty (BTlong sg false) && int_repr_eqb ir ir2) eqn:Egd; [|exact Hbase_ok].
           repeat rewrite andb_true_iff in Egd; destruct Egd as [[Htid Ety] Eir].
           apply Z.gtb_gt in Htid; apply btype_eqb_eq in Ety; apply int_repr_eqb_eq in Eir; subst ty ir2.
           inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
           lazymatch goal with
           | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1,
             Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr rhs2) ?v2,
             Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
               inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
               lazymatch goal with Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1 |- _ =>
                 pose proof (const_int_of_expr_sound ge e le m rhs2 ir k v2 Eci Hev2) as Hev2k;
                 assert (Hty2 : clight_typeof rhs2 = BTlong sg false)
                   by (rewrite (const_int_of_expr_typeof _ _ _ Eci); unfold ir; destruct sg; reflexivity);
                 rewrite !to_clight_expr_typeof, Hty2 in Hsem; cbn [clight_typeof] in Hsem;
                 destruct (int_add_const_exact ae ir tid (-k)) eqn:Hex;
                 [ unfold int_add_const_exact in Hex;
                   destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[lo hi]|] eqn:Eba; [|destruct ir; try rewrite Eba in *; discriminate];
                   assert (Hnt : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                   destruct (Hge tid Htid Hnt) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                   destruct (av_bounds_for_repr_sound mb bs ir _ v1 lo hi Eba Hgv1) as [za [Heza Hrng]];
                   assert (Hvsub : eval_int_repr ir v (za - k));
                   [ eapply (eval_binop_int_exact _ BSub (BTlong sg false)); [|right; reflexivity | exact Heza | exact Hev2k | | exact Hsem];
                     [ unfold ir; destruct sg; reflexivity
                     | destruct ir; rewrite Eba in Hex; apply andb_true_iff in Hex; destruct Hex as [A B]; apply Z.leb_le in A; apply Z.leb_le in B; lia ]
                   | unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                     intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hs1 | Hrest];
                     [ eapply shift_rem_on_sub_sound; eassumption
                     | apply in_app_iff in Hrest; destruct Hrest as [Hs2 | Hrest2];
                       [ eapply shift_diff_rels_sound; try eassumption; replace (za + - k) with (za - k) by lia; exact Hvsub
                       | apply in_app_iff in Hrest2; destruct Hrest2 as [Hs3 | Hold]; [|exact (HrK r Hold)];
                         apply in_flat_map in Hs3; destruct Hs3 as [r0 [Hin0 Hemit]];
                         destruct r0 as [| |d dir x xir y yir c | |]; try contradiction;
                         destruct (Z.eqb d tid && int_repr_eqb dir ir && negb (Z.eqb x dst) && negb (Z.eqb y dst)) eqn:Em; [|contradiction];
                         repeat rewrite andb_true_iff in Em; destruct Em as [[[Ed Edir] Hnx] Hny];
                         apply Z.eqb_eq in Ed; apply int_repr_eqb_eq in Edir;
                         apply negb_true_iff, Z.eqb_neq in Hnx; apply negb_true_iff, Z.eqb_neq in Hny; subst d dir;
                         destruct Hemit as [<- | []];
                         destruct (Hr _ Hin0) as [_ [Hx [Hy [vd0 [vx0 [vy0 [zd0 [zx0 [zy0 [Hpd0 [Hpx0 [Hpy0 [Hed0 [Hex0 [Hey0 Heq0]]]]]]]]]]]]]]];
                         rewrite Hpt1 in Hpd0; injection Hpd0 as <-;
                         assert (za = zd0) by (eapply eval_int_repr_det; eassumption); subst zd0;
                         repeat split; try assumption; exists v, vx0, vy0, (za - k), zx0, zy0;
                         rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
                         repeat split; try assumption; lia ] ] ]
                 | destruct (Z.eqb dst tid && Z.eqb k 1) eqn:Edec; [|exact Hbase_ok];
                   apply andb_true_iff in Edec; destruct Edec as [Edt Ek1];
                   apply Z.eqb_eq in Edt; apply Z.eqb_eq in Ek1; subst tid k;
                   unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                   intros r Hin; apply in_app_iff in Hin; destruct Hin as [Hdec | Hold]; [|exact (HrK r Hold)];
                   unfold make_dec_of_rels, ir in Hdec; destruct sg; [contradiction|];
                   apply in_flat_map in Hdec; destruct Hdec as [r0 [Hin0 Hemit]];
                   destruct r0 as [|l lir r_ rir d | | |]; try contradiction;
                   destruct (Z.eqb r_ dst && int_repr_eqb rir IRU64 && int_repr_eqb lir IRU64 &&
                             negb (Z.eqb l dst) && Z.leb d 0 && vars_equal_by_diff (rb_rels rb) l IRU64 dst IRU64) eqn:Em;
                     [|contradiction];
                   repeat rewrite andb_true_iff in Em; destruct Em as [[[[[Er Erir] Elir] Hnl] Hd0] Heqv];
                   apply Z.eqb_eq in Er; apply int_repr_eqb_eq in Erir; apply int_repr_eqb_eq in Elir;
                   apply negb_true_iff, Z.eqb_neq in Hnl; apply Z.leb_le in Hd0; subst r_ rir lir;
                   destruct Hemit as [<- | []];
                   destruct (Hr _ Hin0) as [Hl [_ [vl [vr [zl [zr [Hpl [Hpr [Hel [Her _]]]]]]]]]];
                   rewrite Hpt1 in Hpr; injection Hpr as <-;
                   unfold vars_equal_by_diff in Heqv;
                   destruct (rel_diff_ub (rb_rels rb) l IRU64 dst IRU64) as [d1|] eqn:Ed1; try discriminate;
                   destruct (rel_diff_ub (rb_rels rb) dst IRU64 l IRU64) as [d2|] eqn:Ed2; try discriminate;
                   apply andb_true_iff in Heqv; destruct Heqv as [Hdd1 Hdd2]; apply Z.leb_le in Hdd1; apply Z.leb_le in Hdd2;
                   pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hr Ed1 Hpl Hpt1 Hel Her);
                   pose proof (rel_diff_ub_sound _ _ _ _ _ _ _ _ _ _ _ _ Hr Ed2 Hpt1 Hpl Her Hel);
                   assert (Hz_eq : zl = zr) by lia; subst zr;
                   destruct (eval_sub_u_dec1 ge (BTlong BUnsigned false) IRU64 v1 v2 v m eq_refl (or_intror eq_refl) Hev2k (ex_intro _ zl Her) Hsem)
                     as [z1 [z' [Hz1 [Hz' Himp]]]];
                   assert (z1 = zl) by (eapply eval_int_repr_det; eassumption); subst z1;
                   repeat split; try assumption; try (right; reflexivity);
                   exists v, vl, z', zl; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia);
                   repeat split; assumption ]
               end
           end.
        -- (* 64-bit `dst = a - b` *)
           destruct rhs2; try exact Hbase_ok.
           destruct (Z.gtb tid 0 && Z.gtb tid0 0 && btype_eqb ty (BTlong sg false) &&
                     btype_eqb ty0 (BTlong sg false) && negb (Z.eqb tid dst) && negb (Z.eqb tid0 dst)) eqn:Egd; [|exact Hbase_ok].
           repeat rewrite andb_true_iff in Egd; destruct Egd as [[[[[Ht1 Ht2] Et1] Et2] Hn1] Hn2].
           apply Z.gtb_gt in Ht1; apply Z.gtb_gt in Ht2; apply btype_eqb_eq in Et1; apply btype_eqb_eq in Et2;
           apply negb_true_iff, Z.eqb_neq in Hn1; apply negb_true_iff, Z.eqb_neq in Hn2; subst ty ty0.
           destruct (av_bounds_for_repr ir (ae_get ae tid)) as [[la ha]|] eqn:Eba; [|exact Hbase_ok].
           destruct (av_bounds_for_repr ir (ae_get ae tid0)) as [[lb hb]|] eqn:Ebb; [|exact Hbase_ok].
           destruct (match ir with IRI32 => Z.leb i32_min (la - hb) && Z.leb (ha - lb) i32_max | IRU32 => Z.leb 0 (la - hb) && Z.leb (ha - lb) u32_max | IRI64 => Z.leb i64_min (la - hb) && Z.leb (ha - lb) i64_max | IRU64 => Z.leb 0 (la - hb) && Z.leb (ha - lb) u64_max end) eqn:Eex; [|exact Hbase_ok].
           inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
           lazymatch goal with
           | Hev1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid) _) ?v1, Hev2 : Clight.eval_expr _ _ _ _ (Clight.Etempvar (pos_of_z tid0) _) ?v2, Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some v |- _ =>
               inversion Hev1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
               inversion Hev2; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
               lazymatch goal with Hpt1 : Maps.PTree.get (pos_of_z tid) le = Some v1, Hpt2 : Maps.PTree.get (pos_of_z tid0) le = Some v2 |- _ =>
                   assert (Hnt1 : ae_get ae tid <> AVTop) by (intro Ht; rewrite Ht in Eba; destruct ir; discriminate);
                   assert (Hnt2 : ae_get ae tid0 <> AVTop) by (intro Ht; rewrite Ht in Ebb; destruct ir; discriminate);
                   destruct (Hge tid Ht1 Hnt1) as [v1' [Hp1' Hgv1]]; rewrite Hpt1 in Hp1'; injection Hp1' as <-;
                   destruct (Hge tid0 Ht2 Hnt2) as [v2' [Hp2' Hgv2]]; rewrite Hpt2 in Hp2'; injection Hp2' as <-;
                   destruct (av_bounds_for_repr_sound mb bs ir _ v1 la ha Eba Hgv1) as [za [Heza Hrga]];
                   destruct (av_bounds_for_repr_sound mb bs ir _ v2 lb hb Ebb Hgv2) as [zb [Hezb Hrgb]];
                   assert (Hvsub : eval_int_repr ir v (za - zb))
                     by (first [ eapply (eval_binop_int_exact _ BSub (BTint sz sg false)) | eapply (eval_binop_int_exact _ BSub (BTlong sg false)) ]; [unfold ir; destruct sg; reflexivity | right; reflexivity | exact Heza | exact Hezb | destruct ir; apply andb_true_iff in Eex; destruct Eex as [A B]; apply Z.leb_le in A; apply Z.leb_le in B; lia | exact Hsem]);
                   unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption;
                   intros r Hin; destruct Hin as [<- | Hold]; [|exact (HrK r Hold)];
                   repeat split; try assumption; exists v, v1, v2, (za - zb), za, zb;
                   rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia); repeat split; try assumption; lia
               end
           end.
        -- destruct op; try exact Hbase_ok; destruct rhs1_1; try exact Hbase_ok; destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try exact Hbase_ok; destruct sz1, sg1, vol1; try exact Hbase_ok;
             destruct rhs1_2; try exact Hbase_ok; destruct ty0 as [|sz2 sg2 vol2| | | | | | |]; try exact Hbase_ok; destruct sz2, sg2, vol2; try exact Hbase_ok;
             destruct ty as [|sz3 sg3 vol3| | | | | | |]; try exact Hbase_ok; destruct sz3, sg3, vol3; try exact Hbase_ok; destruct ir2; cbn [btype_eqb bintsize_eqb bsignedness_eqb Bool.eqb andb]; exact Hbase_ok.
        -- destruct op; try exact Hbase_ok; destruct rhs1_1; try exact Hbase_ok; destruct ty0 as [|[] [] []| | | | | | |]; try exact Hbase_ok; destruct rhs1_2; try exact Hbase_ok; destruct ty0 as [|[] [] []| | | | | | |]; try exact Hbase_ok; destruct ty as [|[] [] []| | | | | | |]; exact Hbase_ok.
Qed.

(* ========================================================================= *)
(* 3. Soundness of `rel_transfer_load`, `rel_transfer_store`, `alloc`        *)
(* ========================================================================= *)

Lemma mem_load_i8_rel : forall m b ofs vl sg,
  Mem.load (chunk_of_btype (BTint BI8 sg false)) m b ofs = Some vl ->
  val_is_defined_for_btype (BTint BI8 sg false) vl ->
  exists vb,
    Mem.load Mint8unsigned m b ofs = Some (Vint vb) /\
    match sg with
    | BSigned => vl = Vint (Int.sign_ext 8 vb) /\ (Int.signed (Int.sign_ext 8 vb) <> 0 <-> vb <> Int.zero)
    | BUnsigned => vl = Vint (Int.zero_ext 8 vb) /\ (Int.unsigned (Int.zero_ext 8 vb) <> 0 <-> vb <> Int.zero)
    end.
Proof.
  intros m b ofs vl sg Hld Hdef.
  destruct sg; simpl in Hld.
  - apply Mem.load_loadbytes in Hld; destruct Hld as [bytes [Hlb Hvl]].
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen; simpl in Hlen.
    destruct bytes as [|mv [|? ?]]; try discriminate Hlen.
    subst vl; unfold decode_val in Hdef; destruct mv; try (simpl in Hdef; contradiction).
    pose proof (Mem.loadbytes_load Mint8unsigned m b ofs _ Hlb (Z.divide_1_l _)) as Hldu.
    unfold decode_val in Hldu |- *; simpl in Hldu |- *.
    eexists; split; [exact Hldu|]; split; [f_equal; symmetry; apply Int.sign_ext_zero_ext; lia|].
    split; intros Hne Heq; apply Hne;
      [rewrite Heq; reflexivity |].
    apply (f_equal Int.repr) in Heq; rewrite Int.repr_signed in Heq.
    apply (f_equal (Int.zero_ext 8)) in Heq; rewrite Int.zero_ext_sign_ext, Int.zero_ext_idem in Heq by lia; exact Heq.
  - pose proof Hld as Hld0; apply Mem.load_loadbytes in Hld0; destruct Hld0 as [bytes [Hlb Hvl]].
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen; simpl in Hlen.
    destruct bytes as [|mv [|? ?]]; try discriminate Hlen.
    subst vl; unfold decode_val in Hdef; destruct mv; try (simpl in Hdef; contradiction).
    unfold decode_val in Hld |- *; simpl in Hld |- *.
    eexists; split; [exact Hld|]; split; [f_equal; symmetry; apply Int.zero_ext_idem; lia|].
    split; intros Hne Heq; apply Hne; [rewrite Heq; reflexivity|].
    apply (f_equal Int.repr) in Heq; rewrite Int.repr_unsigned, Int.zero_ext_idem in Heq by lia; exact Heq.
Qed.

Theorem rel_transfer_load_sound : forall ge e le m mb bs ae rb dst ptr elem_ty b ofs vl,
  mem_bounds_ok bs m ->
  dst > 0 ->
  gamma_env mb bs ae le ->
  gamma_rel_bundle bs le m rb ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) (Vptr b ofs) ->
  Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some vl ->
  val_is_defined_for_btype elem_ty vl ->
  gamma_rel_bundle bs (Maps.PTree.set (pos_of_z dst) vl le) m
    (rel_transfer_load ae rb dst ptr elem_ty).
Proof.
  intros ge e le m mb bs ae rb dst ptr elem_ty b ofs vl Hmok Hdst Hge Hrb Hevp Hld Hdef.
  pose proof (kill_rel_bundle_sound bs le m rb dst vl Hdst Hrb) as Hkill.
  destruct Hkill as [HrK [HcK [HcbK [HcaK [HcpK [HbiK HdbK]]]]]].
  assert (Hbase_ok : gamma_rel_bundle bs (Maps.PTree.set (pos_of_z dst) vl le) m (kill_rel_bundle dst rb))
    by (unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption).
  unfold rel_transfer_load.
  destruct elem_ty as [|sz sg vol| | | | | | |]; try exact Hbase_ok.
  destruct sz; try exact Hbase_ok; destruct vol; [exact Hbase_ok|].
  destruct (mem_load_i8_rel m b (Ptrofs.unsigned ofs) vl sg Hld Hdef) as [vb [Hldu Hsg]].
  unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
  - intros a Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HcaK a Hold)].
    destruct (strip_ptr_casts_var ptr) as [pid|] eqn:Esp; [|contradiction].
    destruct (negb (Z.eqb pid dst)) eqn:Hne; [|contradiction].
    apply negb_true_iff, Z.eqb_neq in Hne.
    destruct Hnew as [<- | []].
    destruct (strip_ptr_casts_var_eval ge e le m ptr (Vptr b ofs) pid Esp Hevp) as [Hpid Hptp].
    destruct sg; destruct Hsg as [Hvl Himp]; subst vl;
      repeat split; try assumption;
      [ exists (Vint (Int.sign_ext 8 vb)), (Int.signed (Int.sign_ext 8 vb)), b, ofs, vb
      | exists (Vint (Int.zero_ext 8 vb)), (Int.unsigned (Int.zero_ext 8 vb)), b, ofs, vb ];
      simpl; rewrite Maps.PTree.gss, Maps.PTree.gso by (apply pos_of_z_neq; lia);
      repeat (try assumption; try reflexivity; try discriminate; split).
  - intros a Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HbiK a Hold)].
    destruct ptr; try contradiction; destruct op; try contradiction.
    destruct ty as [| | | |et vol| | | |]; try contradiction; destruct vol; [contradiction|].
    destruct (btype_eqb (clight_typeof ptr1) (BTpointer et false) && Z.eqb (btype_elem_size et) 1) eqn:He1; [|contradiction].
    apply andb_true_iff in He1; destruct He1 as [Htp1 He1]; apply btype_eqb_eq in Htp1; apply Z.eqb_eq in He1.
    destruct (strip_ptr_casts_var ptr1) as [sid|] eqn:Esp; [|contradiction].
    destruct (unwrap_int_temp ptr2) as [[iid iir]|] eqn:Eunw; [|contradiction].
    destruct (expr_int_bounds ae ptr2) as [[[ir lo] hi]|] eqn:Eidx; [|contradiction].
    destruct (Z.leb 0 lo && negb (Z.eqb sid dst) && negb (Z.eqb iid dst) &&
              match ae_get ae sid with AVPtr _ 0 0 _ | AVPtrBound 0 0 _ _ => true | _ => false end) eqn:Egd;
      [|contradiction].
    repeat rewrite andb_true_iff in Egd; destruct Egd as [[[Hlo Hns] Hni] Hsz0].
    apply Z.leb_le in Hlo; apply negb_true_iff, Z.eqb_neq in Hns; apply negb_true_iff, Z.eqb_neq in Hni.
    destruct Hnew as [<- | []].
    inversion Hevp; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr1) ?v1,
      Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr2) ?v2,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr b ofs) |- _ =>
        destruct (strip_ptr_casts_var_eval ge e le m ptr1 v1 sid Esp Hev1) as [Hsid Hpts];
        destruct (unwrap_int_temp_eval ge e le m mb bs ae ptr2 v2 iid iir ir lo hi
                    (proj1 Hmok) Hge Eunw Eidx Hlo Hev2) as [vi [zi [Hpti [Hevi [Hevi2 Hrngi]]]]];
        assert (Hii_pos : iid > 0)
          by (destruct ptr2; simpl in Eunw; try discriminate;
              [ destruct (Z.gtb tid 0) eqn:Ep; try discriminate; apply Z.gtb_gt in Ep; destruct (btype_int_repr _); try discriminate; congruence
              | destruct ptr2; simpl in Eunw; try discriminate; destruct (Z.gtb tid 0) eqn:Ep; try discriminate; apply Z.gtb_gt in Ep;
                destruct ty0 as [|s0 g0 v0| | | | | | |]; try discriminate; destruct s0, g0, v0; try discriminate;
                destruct ty as [| |g1 v1_| | | | | |]; try discriminate; destruct g1, v1_; try discriminate; congruence ]);
        assert (Hv1_0 : exists b0, v1 = Vptr b0 Ptrofs.zero);
        [ destruct (ae_get ae sid) eqn:Eas; try discriminate;
          destruct off_lo; try discriminate; destruct off_hi; try discriminate;
          destruct (Hge sid Hsid ltac:(rewrite Eas; discriminate)) as [v1' [Hp1' Hgv1]];
          rewrite Hpts in Hp1'; injection Hp1' as <-; rewrite Eas in Hgv1;
          [ destruct Hgv1 as [o0 [-> [_ [_ Hro]]]];
            assert (o0 = Ptrofs.zero) by (rewrite <- (Ptrofs.repr_unsigned o0); replace (Ptrofs.unsigned o0) with 0 by lia; reflexivity);
            subst o0; eexists; reflexivity
          | destruct Hgv1 as [b0 [o0 [-> [_ [Hro _]]]]];
            assert (o0 = Ptrofs.zero) by (rewrite <- (Ptrofs.repr_unsigned o0); replace (Ptrofs.unsigned o0) with 0 by lia; reflexivity);
            subst o0; eexists; reflexivity ]
        | destruct Hv1_0 as [b0 ->];
          pose proof (expr_int_bounds_sound ge e le m mb bs ae ptr2 v2 ir lo hi (proj1 Hmok) Hge Eidx Hev2)
            as [z2' [Hez2' [_ [Hbt2 Hsm2]]]];
          assert (zi = z2') by (eapply eval_int_repr_det; [exact Hevi2 | exact Hez2']); subst z2';
          assert (Hzi_max : Ptrofs.unsigned Ptrofs.zero + zi * 1 <= u64_max);
          [ change (Ptrofs.unsigned Ptrofs.zero) with 0;
            destruct ir, v2; simpl in Hevi2; try contradiction; subst zi;
            try pose proof (Int.signed_range i); try pose proof (Int.unsigned_range i);
            try pose proof (Int64.signed_range i); try pose proof (Int64.unsigned_range i);
            unfold u64_max, Int.max_signed, Int.max_unsigned, Int.half_modulus, Int.modulus,
                   Int64.max_signed, Int64.max_unsigned, Int64.half_modulus, Int64.modulus, two_power_nat in *; simpl in *; lia
          | rewrite !to_clight_expr_typeof, Htp1 in Hsem;
            destruct (cop_sem_add_ptr_int_exact ge et (clight_typeof ptr2) b0 Ptrofs.zero v2 ir zi 1 m
                        He1 ltac:(lia) Hevi2 Hbt2 Hsm2 ltac:(lia) Hzi_max) as [ofs' [Hsem' Hofs']];
            rewrite Hsem' in Hsem; injection Hsem as <- <-;
            change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hofs';
            replace (Ptrofs.unsigned ofs') with zi in Hldu by lia;
            repeat split; try assumption;
            exists vl, b0, vi, zi, vb;
            simpl; rewrite Maps.PTree.gss, !Maps.PTree.gso by (apply pos_of_z_neq; lia);
            repeat split; try assumption; try lia;
            destruct sg; destruct Hsg as [Hvl _]; [right | left]; exact Hvl ] ]
    end.
Qed.

Lemma store_base_var_same_block : forall ge e le m ptr b ofs sb,
  store_base_var ptr = Some sb ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) (Vptr b ofs) ->
  sb > 0 /\ exists osb, Maps.PTree.get (pos_of_z sb) le = Some (Vptr b osb).
Proof.
  intros ge e le m ptr b ofs sb Hsb Hev.
  unfold store_base_var in Hsb.
  destruct (strip_ptr_casts_var ptr) as [pid|] eqn:Esp.
  - injection Hsb as <-.
    destruct (strip_ptr_casts_var_eval ge e le m ptr (Vptr b ofs) pid Esp Hev) as [Hs Hp].
    split; [exact Hs | exists ofs; exact Hp].
  - destruct ptr; try discriminate; destruct op; try discriminate.
    destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (btype_eqb (clight_typeof ptr1) (BTpointer et false)) eqn:Etp; [|discriminate].
    apply btype_eqb_eq in Etp.
    inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr1) ?v1,
      Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr2) ?v2,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr b ofs) |- _ =>
        destruct (strip_ptr_casts_var_eval ge e le m ptr1 v1 sb Hsb Hev1) as [Hs Hp];
        rewrite !to_clight_expr_typeof, Etp in Hsem;
        assert (Hv1 : exists o1, v1 = Vptr b o1);
        [ cbn [to_ctype] in Hsem;
          unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add in Hsem;
          destruct (clight_typeof ptr2) as [|sz2 sg2 v2_|sg2 v2_| | | | | |]; try discriminate;
          try (destruct sz2, sg2, v2_); try (destruct sg2, v2_); simpl in Hsem;
          cbv [Cop.sem_add_ptr_int Cop.sem_add_ptr_long] in Hsem;
          destruct v1; destruct v2; simpl in Hsem; try discriminate;
          cbv beta iota zeta in Hsem; injection Hsem as <- _; eexists; reflexivity
        | destruct Hv1 as [o1 ->]; split; [exact Hs | exists o1; exact Hp] ]
    end.
Qed.

Lemma mem_store_i8_load_same : forall m b ofs vb v_wr sg m',
  (v_wr = Vint (Int.zero_ext 8 vb) \/ v_wr = Vint (Int.sign_ext 8 vb)) ->
  Mem.store (chunk_of_btype (BTint BI8 sg false)) m b ofs v_wr = Some m' ->
  Mem.load Mint8unsigned m' b ofs = Some (Vint (Int.zero_ext 8 vb)).
Proof.
  intros m b ofs vb v_wr sg m' Hv Hst; destruct sg; simpl in Hst.
  - pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hlds; destruct (Mem.load_loadbytes _ _ _ _ _ Hlds) as [bytes [Hlb Hdec]].
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen; simpl in Hlen; destruct bytes as [|b0 [|? ?]]; try discriminate.
    rewrite (Mem.loadbytes_load Mint8unsigned m' b ofs [b0] Hlb (Z.divide_1_l ofs)); unfold decode_val, Val.load_result in Hdec |- *; simpl in Hdec |- *.
    destruct b0 as [|bt|? ?]; destruct Hv as [-> | ->]; try discriminate;
      assert (Heq : Int.sign_ext 8 (Int.repr (decode_int [bt])) = Int.sign_ext 8 (Int.zero_ext 8 vb) \/ Int.sign_ext 8 (Int.repr (decode_int [bt])) = Int.sign_ext 8 (Int.sign_ext 8 vb)) by (try (left; congruence); right; congruence);
      destruct Heq as [Heq | Heq]; apply (f_equal (Int.zero_ext 8)) in Heq;
      rewrite !Int.zero_ext_sign_ext in Heq by lia; try rewrite Int.zero_ext_idem in Heq by lia; f_equal; f_equal; exact Heq.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); destruct Hv as [-> | ->]; simpl; f_equal; f_equal; [apply Int.zero_ext_idem | apply Int.zero_ext_sign_ext]; lia.
Qed.

Lemma unwrap_byte_temp_eval : forall ge e le m rhs tid vt vb v_wr,
  unwrap_byte_temp rhs = Some tid -> Maps.PTree.get (pos_of_z tid) le = Some vt ->
  (vt = Vint (Int.zero_ext 8 vb) \/ vt = Vint (Int.sign_ext 8 vb)) ->
  Clight.eval_expr ge e le m (to_clight_expr rhs) v_wr ->
  (v_wr = Vint (Int.zero_ext 8 vb) \/ v_wr = Vint (Int.sign_ext 8 vb)).
Proof.
  intros ge e le m rhs tid vt vb v_wr Hu Hpt Hext Hev; unfold unwrap_byte_temp in Hu; destruct rhs; try discriminate.
  - destruct ty as [|sz sg vol| | | | | | |]; try discriminate; destruct sz, vol; try discriminate; injection Hu as <-.
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end); congruence.
  - destruct rhs; try discriminate; destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try discriminate; destruct sz1, vol1; try discriminate.
    destruct ty as [|sz2 sg2 vol2| | | | | | |]; try discriminate; destruct sz2, vol2; try discriminate; injection Hu as <-.
    simpl in Hev; inversion Hev; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with H1 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v1, Hsc : Cop.sem_cast ?v1 _ _ _ = Some v_wr |- _ =>
      inversion H1; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
      rewrite Hpt in *; match goal with H : Some _ = Some _ |- _ => injection H as <- end;
      destruct sg1, sg2; destruct Hext as [-> | ->]; simpl in Hsc; injection Hsc as <-;
        first [left; f_equal; first [apply Int.zero_ext_idem | apply Int.zero_ext_sign_ext]; lia
              | right; f_equal; first [apply Int.sign_ext_zero_ext | apply Int.sign_ext_idem]; lia]
    end.
Qed.

Theorem rel_transfer_store_sound : forall ge e le m mb bs ae rb ptr rhs elem_ty b ofs v_wr m',
  mem_bounds_ok bs m -> gamma_env mb bs ae le -> gamma_rel_bundle bs le m rb ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) (Vptr b ofs) ->
  Clight.eval_expr ge e le m (to_clight_expr rhs) v_wr ->
  Mem.store (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' ->
  gamma_rel_bundle bs le m' (rel_transfer_store ae rb ptr rhs elem_ty).
Proof.
  intros ge e le m mb bs ae rb ptr rhs elem_ty b ofs v_wr m' Hmok Hge [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]] Hevp Hevr Hst.
  assert (Hdisj_blk : forall v b1 o1,
    match store_base_var ptr with Some sb => pair_distinct (rb_dbs rb) v sb | None => false end = true ->
    Maps.PTree.get (pos_of_z v) le = Some (Vptr b1 o1) -> b1 <> b).
  { intros v b1 o1 Hpd Hpt1; destruct (store_base_var ptr) as [sb|] eqn:Esb; [|discriminate].
    destruct (store_base_var_same_block ge e le m ptr b ofs sb Esb Hevp) as [_ [osb Hptsb]]; eapply pair_distinct_sound; eassumption. }
  unfold rel_transfer_store, gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
  - intros p Hin; apply filter_In in Hin; destruct Hin as [Hinp Hdisj].
    destruct (Hc p Hinp) as [Hp [bp [op [Hptp [H0 [Hlt [Hbm [k [Hk [Hva Hld]]]]]]]]]].
    pose proof (Hdisj_blk p bp op Hdisj Hptp) as Hneq.
    split; [exact Hp|]; exists bp, op; split; [exact Hptp|].
    unfold cstr_nul_terminated; split; [exact H0 | split; [exact Hlt | split; [exact Hbm | exists k; split; [exact Hk | split]]]].
    + intros jj Hjj; eapply Mem.store_valid_access_1; [exact Hst | exact (Hva jj Hjj)].
    + erewrite Mem.load_store_other; [exact Hld | exact Hst | left; exact Hneq].
  - intros p bnd Hin; apply filter_In in Hin; destruct Hin as [Hinp Hdisj].
    destruct (Hcb p bnd Hinp) as [Hp [Hbnd [bp [Hptp [Hbm [k [Hk [Hkb Hld]]]]]]]].
    pose proof (Hdisj_blk p bp Ptrofs.zero Hdisj Hptp) as Hneq.
    repeat split; try assumption; exists bp; repeat split; try assumption; exists k; repeat split; try assumption; try lia.
    erewrite Mem.load_store_other; [exact Hld | exact Hst | left; exact Hneq].
  - intros a Hin; apply filter_In in Hin; destruct Hin as [Hina Hdisj].
    destruct (Hca a Hina) as [Ht [Hp [vt [zt [bp [op [vb [Hp1 [He1 [Hp2 [Hld Hi]]]]]]]]]]].
    pose proof (Hdisj_blk (cba_ptr a) bp op Hdisj Hp2) as Hneq.
    repeat split; try assumption; exists vt, zt, bp, op, vb; split; [exact Hp1 | split; [exact He1 | split; [exact Hp2 | split; [|exact Hi]]]].
    erewrite Mem.load_store_other; [exact Hld | exact Hst | left; exact Hneq].
  - intros cp Hin; apply in_app_iff in Hin; destruct Hin as [Hstep | Hkept].
    + destruct elem_ty as [|sz sg vol| | | | | | |]; try contradiction; destruct sz; try contradiction; destruct vol; [contradiction|].
      destruct ptr; try contradiction; destruct op; try contradiction.
      destruct ty as [| | | |et vol| | | |]; try contradiction; destruct vol; [contradiction|].
      destruct (unwrap_byte_temp rhs) as [tid|] eqn:Ebt; [|contradiction].
      destruct (btype_eqb (clight_typeof ptr1) (BTpointer et false) && Z.eqb (btype_elem_size et) 1) eqn:He1; [|contradiction].
      apply andb_true_iff in He1; destruct He1 as [Htp1 He1]; apply btype_eqb_eq in Htp1; apply Z.eqb_eq in He1.
      destruct (strip_ptr_casts_var ptr1) as [did|] eqn:Esp; [|contradiction].
      destruct (unwrap_int_temp ptr2) as [[iid iir]|] eqn:Eunw; [|contradiction].
      destruct (expr_int_bounds ae ptr2) as [[[ir lo] hi]|] eqn:Eidx; [|contradiction].
      destruct (Z.leb 0 lo && match ae_get ae did with AVPtr _ 0 0 _ | AVPtrBound 0 0 _ _ => true | _ => false end) eqn:Egd; [|contradiction].
      apply andb_true_iff in Egd; destruct Egd as [Hlo Hsz0]; apply Z.leb_le in Hlo; apply in_flat_map in Hstep; destruct Hstep as [cp0 [Hincp0 Hemit]].
      destruct (Z.eqb (cpe_dst cp0) did && Z.eqb (cpe_idx cp0) iid && int_repr_eqb (cpe_ir cp0) iir && Z.eqb (cpe_extra cp0) 0 &&
                existsb (fun a => Z.eqb (bia_tmp a) tid && Z.eqb (bia_src a) (cpe_src cp0) && Z.eqb (bia_idx a) iid && int_repr_eqb (bia_ir a) iir) (rb_bias rb)) eqn:Em; [|contradiction].
      repeat rewrite andb_true_iff in Em; destruct Em as [[[[Ed Ei] Eir] Ex0] Hex]; apply Z.eqb_eq in Ed; apply Z.eqb_eq in Ei; apply int_repr_eqb_eq in Eir; apply Z.eqb_eq in Ex0.
      apply existsb_exists in Hex; destruct Hex as [a [Hina Ha]]; repeat rewrite andb_true_iff in Ha; destruct Ha as [[[Eat Eas] Eai] Eair].
      apply Z.eqb_eq in Eat; apply Z.eqb_eq in Eas; apply Z.eqb_eq in Eai; apply int_repr_eqb_eq in Eair; destruct Hemit as [<- | []].
      destruct (Hcp cp0 Hincp0) as [Hd0 [Hs0 [Hi0 [Hl0 [bd [bsrc [vi [zi [Hpd [Hps [Hpi [Hevi [Hneqb [Hlen Hcopy]]]]]]]]]]]]]]; rewrite Ed, Ei, Eir, Ex0 in *; simpl in *.
      destruct (Hbi a Hina) as [_ [_ [_ [vt [bsrc' [vi' [zi' [vb [Hpt_t [Hpt_s [Hpt_i [Hevi' [Hzi0 [Hld_s Hext]]]]]]]]]]]]]]; rewrite Eat, Eas, Eai, Eair in *; clear Ed Ei Eir Ex0 Eat Eas Eai Eair.
      rewrite Hps in Hpt_s; injection Hpt_s as <-; rewrite Hpi in Hpt_i; injection Hpt_i as <-; assert (zi = zi') by (eapply eval_int_repr_det; eassumption); subst zi'.
      pose proof (unwrap_byte_temp_eval ge e le m rhs tid vt vb v_wr Ebt Hpt_t Hext Hevr) as Hwr_ext.
      simpl in Hevp; inversion Hevp; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
      lazymatch goal with
      | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr1) ?v1,
        Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr ptr2) ?v2,
        Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr b ofs) |- _ =>
          destruct (strip_ptr_casts_var_eval ge e le m ptr1 v1 did Esp Hev1) as [_ Hptd'];
          rewrite Hpd in Hptd'; injection Hptd' as <-;
          destruct (unwrap_int_temp_eval ge e le m mb bs ae ptr2 v2 iid iir ir lo hi
                      (proj1 Hmok) Hge Eunw Eidx Hlo Hev2) as [vi2 [zi2 [Hpi2 [Hevi2 [Hevir2 _]]]]];
          rewrite Hpi in Hpi2; injection Hpi2 as <-;
          assert (zi = zi2) by (eapply eval_int_repr_det; eassumption); subst zi2;
          pose proof (expr_int_bounds_sound ge e le m mb bs ae ptr2 v2 ir lo hi (proj1 Hmok) Hge Eidx Hev2)
            as [z2' [Hez2' [_ [Hbt2 Hsm2]]]];
          assert (zi = z2') by (eapply eval_int_repr_det; [exact Hevir2 | exact Hez2']); subst z2';
          assert (Hzi_max : Ptrofs.unsigned Ptrofs.zero + zi * 1 <= u64_max);
          [ change (Ptrofs.unsigned Ptrofs.zero) with 0;
            destruct ir, v2; simpl in Hevir2; try contradiction; subst zi;
            try pose proof (Int.signed_range i); try pose proof (Int.unsigned_range i);
            try pose proof (Int64.signed_range i); try pose proof (Int64.unsigned_range i);
            unfold u64_max, Int.max_signed, Int.max_unsigned, Int.half_modulus, Int.modulus,
                   Int64.max_signed, Int64.max_unsigned, Int64.half_modulus, Int64.modulus, two_power_nat in *; simpl in *; lia
          | rewrite !to_clight_expr_typeof, Htp1 in Hsem;
            destruct (cop_sem_add_ptr_int_exact ge et (clight_typeof ptr2) bd Ptrofs.zero v2 ir zi 1 m
                        He1 ltac:(lia) Hevir2 Hbt2 Hsm2 ltac:(lia) Hzi_max) as [ofs' [Hsem' Hofs']];
            rewrite Hsem' in Hsem; injection Hsem as <- <-;
            change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hofs';
            replace (Ptrofs.unsigned ofs') with zi in Hst by lia;
            repeat split; try assumption; exists bd, bsrc, vi, zi; repeat split; try assumption;
            intros j Hj;
            erewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint8unsigned bsrc j) by (left; intro Heq; apply Hneqb; congruence);
            destruct (Z.eq_dec j zi) as [-> | Hnej];
            [ erewrite mem_store_i8_load_same; [|exact Hwr_ext | exact Hst];
              rewrite Hld_s; destruct (mem_load_i8_rel m bsrc zi (Vint vb) BUnsigned Hld_s I) as [vb' [Hld' [Hvbe _]]];
              rewrite Hld_s in Hld'; injection Hld' as <-; f_equal; symmetry; exact Hvbe
            | erewrite Mem.load_store_other; [simpl in Hj; apply Hcopy; lia | exact Hst | right; destruct sg; simpl; lia] ] ]
      end.
    + apply filter_In in Hkept; destruct Hkept as [Hincp Hdisj].
      apply andb_true_iff in Hdisj; destruct Hdisj as [Hd1 Hd2].
      destruct (Hcp cp Hincp) as [Hd0 [Hs0 [Hi0 [Hl0 [bd [bsrc [vi [zi [Hpd [Hps [Hpi [Hevi [Hneqb [Hlen Hcopy]]]]]]]]]]]]]].
      pose proof (Hdisj_blk (cpe_dst cp) bd Ptrofs.zero Hd1 Hpd) as Hneq1.
      pose proof (Hdisj_blk (cpe_src cp) bsrc Ptrofs.zero Hd2 Hps) as Hneq2.
      repeat split; try assumption; exists bd, bsrc, vi, zi; repeat split; try assumption.
      intros j Hj.
      erewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint8unsigned bd j) by (left; exact Hneq1).
      erewrite (Mem.load_store_other _ _ _ _ _ _ Hst Mint8unsigned bsrc j) by (left; exact Hneq2).
      apply Hcopy; exact Hj.
  - intros a Hin; apply filter_In in Hin; destruct Hin as [Hina Hdisj].
    destruct (Hbi a Hina) as [Ht [Hs [Hi [vt [bsrc [vi [zi [vb [Hp1 [Hp2 [Hp3 [He1 [Hz0 [Hld Hext]]]]]]]]]]]]]].
    pose proof (Hdisj_blk (bia_src a) bsrc Ptrofs.zero Hdisj Hp2) as Hneq.
    repeat split; try assumption; exists vt, bsrc, vi, zi, vb; repeat split; try assumption.
    erewrite Mem.load_store_other; [exact Hld | exact Hst | left; exact Hneq].
Qed.

Theorem rel_transfer_alloc_sound : forall le m mb bs ae rb var_id b_new byte_size m' bs',
  var_id > 0 ->
  gamma_env mb bs ae le ->
  gamma_rel_bundle bs le m rb ->
  Mem.alloc m 0 byte_size = (m', b_new) ->
  (forall b, b <> b_new -> bs' b = bs b) ->
  bs' b_new = byte_size ->
  bs' b_new <= u64_max ->
  (forall pid b ofs, pid > 0 -> Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) -> Mem.valid_block m b) ->
  gamma_rel_bundle bs' (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le) m'
    (rel_transfer_alloc ae rb var_id).
Proof.
  intros le m mb bs ae rb var_id b_new byte_size m' bs' Hvid Hge Hrb Halloc Hbs_eq Hbs_new Hbs_max Hval.
  assert (Hfresh : forall pid b ofs, pid > 0 -> Maps.PTree.get (pos_of_z pid) le = Some (Vptr b ofs) -> b <> b_new).
  { intros pid b ofs Hp Hpt Heq; subst b.
    pose proof (Hval pid b_new ofs Hp Hpt) as Hv.
    exact (Mem.fresh_block_alloc _ _ _ _ _ Halloc Hv). }
  assert (Hrb' : gamma_rel_bundle bs' le m' rb).
  { destruct Hrb as [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]].
    unfold gamma_rel_bundle; split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
    - intros r Hin; specialize (Hr r Hin); destruct r; try exact Hr.
      destruct Hr as [Hp [Hv [vp [vv [zv [Hpp [Hpv [Hev Hdisj]]]]]]]].
      repeat split; try assumption; exists vp, vv, zv; repeat split; try assumption.
      destruct Hdisj as [-> | [b [ofs [-> [Hle Hrem]]]]]; [left; reflexivity|].
      right; exists b, ofs; rewrite Hbs_eq by (eapply Hfresh; [exact Hp | exact Hpp]); repeat split; assumption.
    - intros pid Hin; destruct (Hc pid Hin) as [Hp [b [ofs [Hpt [H0 [Hlt [Hbm [k [Hk [Hva Hld]]]]]]]]]].
      pose proof (Hfresh pid b ofs Hp Hpt) as Hne.
      split; [exact Hp|]; exists b, ofs; split; [exact Hpt|].
      unfold cstr_nul_terminated; rewrite Hbs_eq by exact Hne;
      split; [exact H0 | split; [exact Hlt | split; [exact Hbm | exists k; split; [exact Hk | split]]]].
      + intros jj Hjj; eapply Mem.valid_access_alloc_other; [exact Halloc | exact (Hva jj Hjj)].
      + erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | eapply Hval; [exact Hp | exact Hpt]].
    - intros pid bnd Hin; destruct (Hcb pid bnd Hin) as [Hp [Hbnd [b [Hpt [Hbm [k [Hk [Hkb Hld]]]]]]]].
      pose proof (Hfresh pid b Ptrofs.zero Hp Hpt) as Hne.
      repeat split; try assumption; exists b; rewrite Hbs_eq by exact Hne; repeat split; try assumption.
      exists k; repeat split; try assumption; try lia.
      erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | eapply Hval; [exact Hp | exact Hpt]].
    - intros a Hin; destruct (Hca a Hin) as [Ht [Hp [vt [zt [b [ofs [vb [Hp1 [He1 [Hp2 [Hld Hi]]]]]]]]]]].
      repeat split; try assumption; exists vt, zt, b, ofs, vb;
      split; [exact Hp1 | split; [exact He1 | split; [exact Hp2 | split; [|exact Hi]]]].
      erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | eapply Hval; [exact Hp | exact Hp2]].
    - intros cp Hin; destruct (Hcp cp Hin) as [Hd [Hs [Hi [Hl [bd [bsrc [vi [zi [Hpd [Hps [Hpi [Hevi [Hneq [Hlen Hcopy]]]]]]]]]]]]]].
      pose proof (Hfresh _ bd Ptrofs.zero Hd Hpd) as Hne1; pose proof (Hfresh _ bsrc Ptrofs.zero Hs Hps) as Hne2.
      repeat split; try assumption; exists bd, bsrc, vi, zi; try rewrite (Hbs_eq bd Hne1); try rewrite (Hbs_eq bsrc Hne2); repeat split; try assumption.
      intros j Hj;
        rewrite (Mem.load_alloc_unchanged _ _ _ _ _ Halloc Mint8unsigned bd j) by (eapply Hval; [exact Hd | exact Hpd]);
        rewrite (Mem.load_alloc_unchanged _ _ _ _ _ Halloc Mint8unsigned bsrc j) by (eapply Hval; [exact Hs | exact Hps]);
        apply Hcopy; exact Hj.
    - intros a Hin; destruct (Hbi a Hin) as [Ht [Hs [Hi [vt [bsrc [vi [zi [vb [Hp1 [Hp2 [Hp3 [He1 [Hz0 [Hld Hext]]]]]]]]]]]]]].
      repeat split; try assumption; exists vt, bsrc, vi, zi, vb; repeat split; try assumption.
      erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | eapply Hval; [exact Hs | exact Hp2]]. }
  pose proof (kill_rel_bundle_sound bs' le m' rb var_id (Vptr b_new Ptrofs.zero) Hvid Hrb') as Hkill.
  destruct Hkill as [HrK [HcK [HcbK [HcaK [HcpK [HbiK HdbK]]]]]].
  unfold rel_transfer_alloc, gamma_rel_bundle;
  split; [|split; [|split; [|split; [|split; [|split]]]]]; try assumption.
  intros p1 p2 Hin; apply in_app_iff in Hin; destruct Hin as [Hnew | Hold]; [|exact (HdbK p1 p2 Hold)].
  apply in_flat_map in Hnew; destruct Hnew as [pid [Hinp Hemit]].
  unfold ptr_vars_in_env in Hinp; apply in_flat_map in Hinp; destruct Hinp as [[id av] [_ Hc]].
  destruct (Z.gtb id 0) eqn:Hid; [|contradiction]; apply Z.gtb_gt in Hid.
  assert (Hppos : pid > 0) by (destruct av; simpl in Hc; try contradiction; destruct Hc as [<- | []]; exact Hid).
  destruct (negb (Z.eqb pid var_id)) eqn:Hne; [|contradiction]; apply negb_true_iff, Z.eqb_neq in Hne.
  destruct Hemit as [Heq | []]; injection Heq as <- <-.
  repeat split; try assumption; intros b1 o1 b2 o2 Hp1 Hp2.
  rewrite Maps.PTree.gss in Hp1; injection Hp1 as <- _.
  rewrite Maps.PTree.gso in Hp2 by (apply pos_of_z_neq; lia).
  intro Heq; subst b2; exact (Hfresh pid b_new o2 Hppos Hp2 eq_refl).
Qed.

