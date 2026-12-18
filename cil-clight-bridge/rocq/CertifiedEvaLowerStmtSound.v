(** * CertifiedEvaLowerStmtSound: CompCert 3.18 statement lowering soundness
      and end-to-end compositional safety handoff for `CertifiedEvaLower`.
    Proves directly against upstream CompCert 3.18 `ClightBigstep.exec_stmt`,
    `Memory.Mem`, `Cop`, `CertifiedEvaLower`, `CertifiedEvaLowerExprSound`,
    `CertifiedEvaChecker`, and `CertifiedEvaRelCheckerSound` that:
      1. Non-address-taken scalar promotion preserves memory equivalence on
         all addressable blocks (`mem_equiv_addr`) and CFG reachability.
      2. Statement lowering (`lower_stmt`) simulates `ClightBigstep.exec_stmt`
         both in full generality (`exec_stmt_loads_defined`) and directly over
         plain `ClightBigstep.exec_stmt` with concrete addressable memory.
      3. Composing `lower_clight_function` with `check_cfg_fixpoint_rel` yields
         an end-to-end Clight memory/switch safety theorem with zero unverified
         lowering code in the TCB. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Maps Coqlib.
From compcert.common Require Import Values AST Memory Memdata Events Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaDomain CertifiedEvaMemSound CertifiedEvaAllocSound CertifiedEvaChecker
  CertifiedEvaRelChecker CertifiedEvaRelCheckerSound CertifiedEvaAllocWitness
  CertifiedEvaLower CertifiedEvaLowerExprSound.
Import ListNotations.
Open Scope Z_scope.

Local Ltac split3 := split; [| split].
Local Ltac split4 := split; [| split; [| split]].
Local Ltac split5 := split; [| split; [| split; [| split]]].

(* ========================================================================= *)
(* 1. Scalar-block separation, memory equivalence, and CFG purity            *)
(* ========================================================================= *)

Definition is_scalar_local_block (e : Clight.env) (mem_vars : list Z) (max_id : Z) (b : block) : Prop :=
  exists vid ty, 0 < vid <= max_id /\ is_mem_var mem_vars vid = false /\ Maps.PTree.get (pos_of_z vid) e = Some (b, ty).
Definition env_blocks_disjoint (ge : Clight.genv) (e : Clight.env) : Prop :=
  (forall id1 id2 b t1 t2, Maps.PTree.get id1 e = Some (b, t1) -> Maps.PTree.get id2 e = Some (b, t2) -> id1 = id2) /\
  (forall id1 id2 b t1, Maps.PTree.get id1 e = Some (b, t1) -> Globalenvs.Genv.find_symbol ge id2 = Some b -> False).
Definition mem_equiv_addr (S : block -> Prop) (m_cl m_cfg : mem) : Prop :=
  (forall b ofs k p, ~ S b -> (Mem.perm m_cl b ofs k p <-> Mem.perm m_cfg b ofs k p)) /\
  (forall b ofs, ~ S b -> Maps.ZMap.get ofs (Mem.mem_contents m_cl)!!b = Maps.ZMap.get ofs (Mem.mem_contents m_cfg)!!b).
Definition no_scalar_ptr_val (S : block -> Prop) (v : val) : Prop := forall b ofs, v = Vptr b ofs -> ~ S b.
Definition no_scalar_ptr_env (S : block -> Prop) (le : Clight.temp_env) : Prop := forall id v, Maps.PTree.get id le = Some v -> no_scalar_ptr_val S v.
Definition no_scalar_ptr_mem (S : block -> Prop) (m : mem) : Prop :=
  forall b ofs, ~ S b -> match Maps.ZMap.get ofs (Mem.mem_contents m)!!b with Memdata.Fragment v _ _ => no_scalar_ptr_val S v | _ => True end.
Lemma mem_equiv_addr_refl : forall S m, mem_equiv_addr S m m.
Proof. intros S m; split; intros; [tauto | reflexivity]. Qed.
Lemma mem_equiv_addr_sym : forall S m1 m2, mem_equiv_addr S m1 m2 -> mem_equiv_addr S m2 m1.
Proof. intros S m1 m2 [Hp Hc]; split; [intros b o k p H; rewrite Hp by exact H; tauto | intros b o H; symmetry; apply Hc, H]. Qed.
Lemma mem_equiv_addr_trans : forall S m1 m2 m3, mem_equiv_addr S m1 m2 -> mem_equiv_addr S m2 m3 -> mem_equiv_addr S m1 m3.
Proof. intros S m1 m2 m3 [Hp1 Hc1] [Hp2 Hc2]; split; [intros b o k p H; rewrite Hp1, Hp2 by exact H; tauto | intros b o H; rewrite Hc1, Hc2 by exact H; reflexivity]. Qed.
Lemma mem_equiv_addr_valid_pointer : forall S m1 m2 b ofs, mem_equiv_addr S m1 m2 -> ~ S b -> Mem.valid_pointer m1 b ofs = Mem.valid_pointer m2 b ofs.
Proof. intros S m1 m2 b ofs [Hp _] Hns; unfold Mem.valid_pointer; destruct (Mem.perm_dec m1 b ofs Cur Nonempty) as [H1|H1], (Mem.perm_dec m2 b ofs Cur Nonempty) as [H2|H2];
    try reflexivity; exfalso; [apply H2, (proj1 (Hp _ _ _ _ Hns)), H1 | apply H1, (proj2 (Hp _ _ _ _ Hns)), H2]. Qed.
Lemma mem_equiv_addr_weak_valid_pointer : forall S m1 m2 b ofs, mem_equiv_addr S m1 m2 -> ~ S b -> Mem.weak_valid_pointer m1 b ofs = Mem.weak_valid_pointer m2 b ofs.
Proof. intros S m1 m2 b ofs Heq Hns; unfold Mem.weak_valid_pointer; rewrite !(mem_equiv_addr_valid_pointer S m1 m2 b _ Heq Hns); reflexivity. Qed.
Lemma mem_equiv_addr_valid_access : forall S m1 m2 chunk b ofs p, mem_equiv_addr S m1 m2 -> ~ S b -> (Mem.valid_access m1 chunk b ofs p <-> Mem.valid_access m2 chunk b ofs p).
Proof. intros S m1 m2 chunk b ofs p [Hp _] Hns; unfold Mem.valid_access, Mem.range_perm; split; intros [Hr Hal]; split; try exact Hal; intros o Ho; [apply (proj1 (Hp b o Cur p Hns)) | apply (proj2 (Hp b o Cur p Hns))]; apply Hr, Ho. Qed.
Lemma mem_equiv_addr_load : forall S m1 m2 chunk b ofs, mem_equiv_addr S m1 m2 -> ~ S b -> Mem.load chunk m1 b ofs = Mem.load chunk m2 b ofs.
Proof. intros S m1 m2 chunk b ofs Heq Hns; assert (HgetN : forall n o c1 c2, (forall x, Maps.ZMap.get x c1 = Maps.ZMap.get x c2) -> Mem.getN n o c1 = Mem.getN n o c2)
    by (induction n as [|n IH]; intros o c1 c2 Hc; simpl; [reflexivity | rewrite Hc, (IH _ _ _ Hc); reflexivity]); destruct (Mem.load chunk m1 b ofs) as [v1|] eqn:E1.
  - pose proof (proj1 (mem_equiv_addr_valid_access S m1 m2 chunk b ofs Readable Heq Hns) (Mem.load_valid_access _ _ _ _ _ E1)) as Hva2; destruct (Mem.valid_access_load m2 chunk b ofs Hva2) as [v2 E2]; rewrite E2; f_equal; rewrite (Mem.load_result _ _ _ _ _ E1), (Mem.load_result _ _ _ _ _ E2); f_equal; apply HgetN; intro o; apply (proj2 Heq), Hns.
  - destruct (Mem.load chunk m2 b ofs) as [v2|] eqn:E2; [|reflexivity]; pose proof (proj2 (mem_equiv_addr_valid_access S m1 m2 chunk b ofs Readable Heq Hns) (Mem.load_valid_access _ _ _ _ _ E2)) as Hva1; destruct (Mem.valid_access_load m1 chunk b ofs Hva1) as [v1 E1']; congruence. Qed.
Lemma mem_equiv_addr_store_outside : forall S m1 m2 chunk b ofs v m1', mem_equiv_addr S m1 m2 -> ~ S b -> Mem.store chunk m1 b ofs v = Some m1' -> exists m2', Mem.store chunk m2 b ofs v = Some m2' /\ mem_equiv_addr S m1' m2'.
Proof. intros S m1 m2 chunk b ofs v m1' Heq Hns Hst1.
  assert (HsetN : forall vl o0 c1 c2 o, (forall x, Maps.ZMap.get x c1 = Maps.ZMap.get x c2) -> Maps.ZMap.get o (Mem.setN vl o0 c1) = Maps.ZMap.get o (Mem.setN vl o0 c2))
    by (induction vl as [|x tl IH]; intros o0 c1 c2 o Hc; simpl; [apply Hc | apply IH; intro y; destruct (Z.eq_dec y o0) as [->|Hne]; [rewrite !Maps.ZMap.gss; reflexivity | rewrite !Maps.ZMap.gso by exact Hne; apply Hc]]).
  pose proof (proj1 (mem_equiv_addr_valid_access S m1 m2 chunk b ofs Writable Heq Hns) (Mem.store_valid_access_3 _ _ _ _ _ _ Hst1)) as Hva2; destruct (Mem.valid_access_store m2 chunk b ofs v Hva2) as [m2' Hst2]; exists m2'; split; [exact Hst2|]; destruct Heq as [Hp Hc]; split.
  - intros b' o' k p Hns'; split; intro Hpm; [eapply Mem.perm_store_1; [exact Hst2 | apply (proj1 (Hp b' o' k p Hns')); eapply Mem.perm_store_2; eassumption] | eapply Mem.perm_store_1; [exact Hst1 | apply (proj2 (Hp b' o' k p Hns')); eapply Mem.perm_store_2; eassumption]].
  - intros b' o' Hns'; rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst1), (Mem.store_mem_contents _ _ _ _ _ _ Hst2); destruct (Pos.eq_dec b' b) as [->|Hne]; [rewrite !Maps.PMap.gss; apply HsetN; intro x; apply Hc, Hns | rewrite !Maps.PMap.gso by exact Hne; apply Hc, Hns']. Qed.
Lemma mem_equiv_addr_store_inside : forall S m1 m2 chunk b ofs v m1', mem_equiv_addr S m1 m2 -> S b -> Mem.store chunk m1 b ofs v = Some m1' -> mem_equiv_addr S m1' m2.
Proof. intros S m1 m2 chunk b ofs v m1' [Hp Hc] Hs Hst1; split;
    [intros b' o' k p Hns'; split; intro Hpm; [apply (proj1 (Hp b' o' k p Hns')); eapply Mem.perm_store_2; eassumption | eapply Mem.perm_store_1; [exact Hst1 | apply (proj2 (Hp b' o' k p Hns')), Hpm]]
    | intros b' o' Hns'; rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst1), Maps.PMap.gso by (intro; subst; contradiction); apply Hc, Hns']. Qed.
Lemma no_scalar_ptr_env_set : forall S le id v, no_scalar_ptr_env S le -> no_scalar_ptr_val S v -> no_scalar_ptr_env S (Maps.PTree.set id v le).
Proof. intros S le id v Hle Hv id' v' Hget; destruct (Pos.eq_dec id' id) as [->|Hne]; [rewrite Maps.PTree.gss in Hget; injection Hget as <-; exact Hv | rewrite Maps.PTree.gso in Hget by exact Hne; eapply Hle, Hget]. Qed.
Lemma mem_load_no_scalar_ptr : forall S m chunk b ofs v, no_scalar_ptr_mem S m -> ~ S b -> Mem.load chunk m b ofs = Some v -> no_scalar_ptr_val S v.
Proof. intros S m chunk b ofs v Hmem Hns Hld; rewrite (Mem.load_result _ _ _ _ _ Hld).
  assert (Hget : forall n o c mv, In mv (Mem.getN n o c) -> exists x, Maps.ZMap.get x c = mv) by (induction n as [|n IH]; intros o c mv Hin; simpl in Hin; [contradiction | destruct Hin as [<- | Hin]; [exists o; reflexivity | eapply IH, Hin]]).
  set (vl := Mem.getN (size_chunk_nat chunk) ofs (Mem.mem_contents m)!!b); assert (Hall : forall mv, In mv vl -> match mv with Fragment v0 _ _ => no_scalar_ptr_val S v0 | _ => True end) by (intros mv Hin; destruct (Hget _ _ _ _ Hin) as [x <-]; apply Hmem, Hns).
  intros b0 ofs0 Hptr; unfold Memdata.decode_val in Hptr; destruct (Memdata.proj_bytes vl) as [bl|]; [destruct chunk; try discriminate; unfold Val.norm_bool in Hptr; destruct (Val.is_bool _); discriminate|].
  assert (Hpv : forall q, no_scalar_ptr_val S (Memdata.proj_value q vl)) by (intros q b1 ofs1 Hq; unfold Memdata.proj_value in Hq; destruct vl as [|hd tl]; [discriminate|]; destruct hd as [| |v0 q0 n]; try discriminate; destruct (Memdata.check_value (size_quantity_nat q) v0 q _); [subst v0; apply (Hall (Fragment (Vptr b1 ofs1) q0 n) (or_introl eq_refl) b1 ofs1 eq_refl) | discriminate]).
  assert (Hlr : forall c v0, no_scalar_ptr_val S v0 -> no_scalar_ptr_val S (Val.load_result c v0)) by (intros c v0 Hv b1 ofs1 Hq; destruct c, v0; simpl in Hq; try discriminate; try (unfold Val.norm_bool in Hq; destruct (Val.is_bool _); discriminate); try (change Archi.ptr64 with true in Hq; try discriminate); try (injection Hq as -> ->; apply (Hv b1 ofs1 eq_refl))).
  destruct chunk; try (change Archi.ptr64 with true in Hptr); try discriminate; (eapply Hlr; [apply Hpv | exact Hptr]). Qed.
Lemma mem_store_no_scalar_ptr : forall S m chunk b ofs v m', no_scalar_ptr_mem S m -> (S b \/ no_scalar_ptr_val S v) -> Mem.store chunk m b ofs v = Some m' -> no_scalar_ptr_mem S m'.
Proof. intros S m chunk b ofs v m' Hmem Hv Hst b' o' Hns'; rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst); destruct (Pos.eq_dec b' b) as [->|Hne]; [| rewrite Maps.PMap.gso by exact Hne; apply Hmem, Hns'].
  destruct Hv as [Hs | Hv]; [contradiction | rewrite Maps.PMap.gss].
  assert (HsetN : forall (P : memval -> Prop) vl o0 c, (forall x, P (Maps.ZMap.get x c)) -> (forall mv, In mv vl -> P mv) -> P (Maps.ZMap.get o' (Mem.setN vl o0 c)))
    by (intros P vl; induction vl as [|mv tl IH]; intros o0 c Hc Hvl; simpl; [apply Hc | apply IH; [intro x; destruct (Z.eq_dec x o0) as [->|Hneo]; [rewrite Maps.ZMap.gss; apply Hvl; left; reflexivity | rewrite Maps.ZMap.gso by exact Hneo; apply Hc] | intros mv' Hin; apply Hvl; right; exact Hin]]).
  apply HsetN; [intro x; apply Hmem, Hns' | intros mv Hin].
  assert (Hinj_b : forall bs x, In x (Memdata.inj_bytes bs) -> match x with Fragment v' _ _ => no_scalar_ptr_val S v' | _ => True end) by (intros bs x Hx; apply in_map_iff in Hx; destruct Hx as [? [<- _]]; exact I).
  assert (Hrep_u : forall n x, In x (repeat Memdata.Undef n) -> match x with Fragment v' _ _ => no_scalar_ptr_val S v' | _ => True end) by (intros n x Hx; apply repeat_spec in Hx; subst; exact I).
  assert (Hinj_v : forall q x, In x (Memdata.inj_value q v) -> match x with Fragment v' _ _ => no_scalar_ptr_val S v' | _ => True end) by (intros q x Hx; unfold Memdata.inj_value in Hx; revert x Hx; induction (size_quantity_nat q) as [|n IHn]; intros x Hx; simpl in Hx; [contradiction | destruct Hx as [<- | Hx]; [exact Hv | apply IHn, Hx]]).
  destruct v; unfold Memdata.encode_val in Hin; destruct chunk; try (change Archi.ptr64 with true in Hin); first [eapply Hinj_b; exact Hin | eapply Hrep_u; exact Hin | eapply Hinj_v; exact Hin]. Qed.
Lemma bool_val_mem_equiv : forall S m1 m2 v ty, mem_equiv_addr S m1 m2 -> no_scalar_ptr_val S v -> Cop.bool_val v ty m1 = Cop.bool_val v ty m2.
Proof. intros S m1 m2 v ty Heq Hv; unfold Cop.bool_val; destruct (Cop.classify_bool ty), v; try reflexivity; change Archi.ptr64 with true; rewrite (mem_equiv_addr_weak_valid_pointer S m1 m2 b (Ptrofs.unsigned i) Heq (Hv b i eq_refl)); reflexivity. Qed.
Lemma sem_cast_mem_equiv_no_scalar : forall S m1 m2 v1 t1 t2 v, mem_equiv_addr S m1 m2 -> no_scalar_ptr_val S v1 -> Cop.sem_cast v1 t1 t2 m1 = Some v -> Cop.sem_cast v1 t1 t2 m2 = Some v /\ no_scalar_ptr_val S v.
Proof. intros S m1 m2 v1 t1 t2 v Heq Hv1 Hsc; unfold Cop.sem_cast in *; destruct (Cop.classify_cast t1 t2), v1; try discriminate;
    try (change Archi.ptr64 with true in *; try discriminate); try (destruct (Cop.cast_float_int _ _); try discriminate); try (destruct (Cop.cast_single_int _ _); try discriminate);
    try (destruct (Cop.cast_float_long _ _); try discriminate); try (destruct (Cop.cast_single_long _ _); try discriminate); try (destruct (AST.ident_eq _ _); try discriminate);
    try (rewrite <- (mem_equiv_addr_weak_valid_pointer S m1 m2 b (Ptrofs.unsigned i) Heq (Hv1 b i eq_refl))); try (destruct (Mem.weak_valid_pointer m1 b (Ptrofs.unsigned i)); try discriminate);
    injection Hsc as <-; split; try reflexivity; try exact Hv1; intros b0 ofs0 Hc; discriminate. Qed.
Lemma sem_unary_op_mem_equiv_no_scalar : forall S m1 m2 op v1 t1 v, mem_equiv_addr S m1 m2 -> no_scalar_ptr_val S v1 -> Cop.sem_unary_operation op v1 t1 m1 = Some v -> Cop.sem_unary_operation op v1 t1 m2 = Some v /\ no_scalar_ptr_val S v.
Proof. intros S m1 m2 op v1 t1 v Heq Hv1 Hsem; destruct op; simpl in *;
    [unfold Cop.sem_notbool in *; rewrite <- (bool_val_mem_equiv S m1 m2 v1 t1 Heq Hv1); destruct (Cop.bool_val v1 t1 m1) as [b|]; simpl in Hsem; [|discriminate]; injection Hsem as <-; split; [reflexivity | destruct b; intros ? ? Hc; discriminate]
    | unfold Cop.sem_notint in *; destruct (Cop.classify_notint t1), v1; try discriminate; injection Hsem as <-; (split; [reflexivity | intros ? ? Hc; discriminate])
    | unfold Cop.sem_neg in *; destruct (Cop.classify_neg t1), v1; try discriminate; injection Hsem as <-; (split; [reflexivity | intros ? ? Hc; discriminate])
    | unfold Cop.sem_absfloat in *; destruct (Cop.classify_neg t1), v1; try discriminate; injection Hsem as <-; (split; [reflexivity | intros ? ? Hc; discriminate])]. Qed.
Lemma sem_binarith_mem_equiv_no_scalar : forall S m1 m2 fi fl ff fs v1 t1 v2 t2 v,
  mem_equiv_addr S m1 m2 -> no_scalar_ptr_val S v1 -> no_scalar_ptr_val S v2 ->
  (forall sg n1 n2 r, fi sg n1 n2 = Some r -> no_scalar_ptr_val S r) ->
  (forall sg n1 n2 r, fl sg n1 n2 = Some r -> no_scalar_ptr_val S r) ->
  (forall f1 f2 r, ff f1 f2 = Some r -> no_scalar_ptr_val S r) ->
  (forall f1 f2 r, fs f1 f2 = Some r -> no_scalar_ptr_val S r) ->
  Cop.sem_binarith fi fl ff fs v1 t1 v2 t2 m1 = Some v ->
  Cop.sem_binarith fi fl ff fs v1 t1 v2 t2 m2 = Some v /\ no_scalar_ptr_val S v.
Proof. intros S m1 m2 fi fl ff fs v1 t1 v2 t2 v Heq Hv1 Hv2 Hfi Hfl Hff Hfs Hsem; unfold Cop.sem_binarith in *.
  set (c := Cop.classify_binarith t1 t2) in *; set (t := Cop.binarith_type c) in *.
  destruct (Cop.sem_cast v1 t1 t m1) as [v1'|] eqn:Ec1; [|discriminate].
  destruct (Cop.sem_cast v2 t2 t m1) as [v2'|] eqn:Ec2; [|discriminate].
  rewrite (proj1 (sem_cast_mem_equiv_no_scalar S m1 m2 v1 t1 t v1' Heq Hv1 Ec1)),
          (proj1 (sem_cast_mem_equiv_no_scalar S m1 m2 v2 t2 t v2' Heq Hv2 Ec2)).
  destruct c, v1', v2'; try discriminate; split; try exact Hsem; [eapply Hfi | eapply Hfl | eapply Hff | eapply Hfs]; exact Hsem. Qed.
Local Ltac solve_binarith_nptr Hsem :=
  eapply sem_binarith_mem_equiv_no_scalar;
    [ eassumption | eassumption | eassumption
    | intros; try discriminate; try (match goal with sg : signedness |- _ => destruct sg end);
      try (match goal with H : (if ?c then _ else _) = _ |- _ => destruct c; try discriminate end);
      match goal with H : Some _ = Some _ |- _ => injection H as <- end; intros ? ? Hc; discriminate
    | intros; try discriminate; try (match goal with sg : signedness |- _ => destruct sg end);
      try (match goal with H : (if ?c then _ else _) = _ |- _ => destruct c; try discriminate end);
      match goal with H : Some _ = Some _ |- _ => injection H as <- end; intros ? ? Hc; discriminate
    | intros; try discriminate; match goal with H : Some _ = Some _ |- _ => injection H as <- end; intros ? ? Hc; discriminate
    | intros; try discriminate; match goal with H : Some _ = Some _ |- _ => injection H as <- end; intros ? ? Hc; discriminate
    | exact Hsem ].
Lemma sem_cmp_mem_equiv_no_scalar : forall S m1 m2 c v1 t1 v2 t2 v,
  mem_equiv_addr S m1 m2 -> no_scalar_ptr_val S v1 -> no_scalar_ptr_val S v2 ->
  Cop.sem_cmp c v1 t1 v2 t2 m1 = Some v -> Cop.sem_cmp c v1 t1 v2 t2 m2 = Some v /\ no_scalar_ptr_val S v.
Proof. intros S m1 m2 c v1 t1 v2 t2 v Heq Hv1 Hv2 Hsem.
  assert (Hvpt : forall x, no_scalar_ptr_val S (Vptrofs x))
    by (intros x ? ? Hc; unfold Vptrofs in Hc; change Archi.ptr64 with true in Hc; simpl in Hc; discriminate).
  assert (Hcp : forall x1 x2, no_scalar_ptr_val S x1 -> no_scalar_ptr_val S x2 -> Cop.cmp_ptr m1 c x1 x2 = Cop.cmp_ptr m2 c x1 x2).
  { intros x1 x2 Hx1 Hx2; unfold Cop.cmp_ptr; change Archi.ptr64 with true; f_equal; unfold Val.cmplu_bool; destruct x1, x2; try reflexivity.
    - rewrite !(mem_equiv_addr_valid_pointer S m1 m2 b _ Heq (Hx2 b i0 eq_refl)); reflexivity.
    - rewrite !(mem_equiv_addr_valid_pointer S m1 m2 b _ Heq (Hx1 b i eq_refl)); reflexivity.
    - destruct (eq_block b b0) as [->|];
        [rewrite !(mem_equiv_addr_valid_pointer S m1 m2 b0 _ Heq (Hx1 b0 i eq_refl)); reflexivity
        | rewrite !(mem_equiv_addr_valid_pointer S m1 m2 b _ Heq (Hx1 b i eq_refl)),
                  !(mem_equiv_addr_valid_pointer S m1 m2 b0 _ Heq (Hx2 b0 i0 eq_refl)); reflexivity]. }
  assert (Hcn : forall x1 x2 r, Cop.cmp_ptr m1 c x1 x2 = Some r -> no_scalar_ptr_val S r)
    by (intros x1 x2 r H; unfold Cop.cmp_ptr in H; destruct (if Archi.ptr64 then _ else _) as [b|]; simpl in H; [injection H as <-; destruct b; intros ? ? Hc; discriminate | discriminate]).
  unfold Cop.sem_cmp in *; destruct (Cop.classify_cmp t1 t2).
  - rewrite <- (Hcp v1 v2 Hv1 Hv2); split; [exact Hsem | eapply Hcn; exact Hsem].
  - destruct v2; try discriminate; change Archi.ptr64 with true in *; try discriminate; rewrite <- (Hcp v1 _ Hv1 (Hvpt _)); split; [exact Hsem | eapply Hcn; exact Hsem].
  - destruct v1; try discriminate; change Archi.ptr64 with true in *; try discriminate; rewrite <- (Hcp _ v2 (Hvpt _) Hv2); split; [exact Hsem | eapply Hcn; exact Hsem].
  - destruct v2; try discriminate; change Archi.ptr64 with true in *;
      [rewrite <- (Hcp v1 _ Hv1 (Hvpt _)) | rewrite <- (Hcp v1 (Vptr b i) Hv1 Hv2)]; (split; [exact Hsem | eapply Hcn; exact Hsem]).
  - destruct v1; try discriminate; change Archi.ptr64 with true in *;
      [rewrite <- (Hcp _ v2 (Hvpt _) Hv2) | rewrite <- (Hcp (Vptr b i) v2 Hv1 Hv2)]; (split; [exact Hsem | eapply Hcn; exact Hsem]).
  - eapply sem_binarith_mem_equiv_no_scalar; [exact Heq | exact Hv1 | exact Hv2 | .. | exact Hsem];
      intros; match goal with H : Some _ = Some _ |- _ => injection H as <- end;
      match goal with |- no_scalar_ptr_val _ (Val.of_bool ?b) => destruct b; intros ? ? Hc; discriminate end. Qed.
Lemma sem_binary_op_mem_equiv_no_scalar : forall S ge m1 m2 op v1 t1 v2 t2 v,
  mem_equiv_addr S m1 m2 -> no_scalar_ptr_val S v1 -> no_scalar_ptr_val S v2 ->
  Cop.sem_binary_operation ge op v1 t1 v2 t2 m1 = Some v ->
  Cop.sem_binary_operation ge op v1 t1 v2 t2 m2 = Some v /\ no_scalar_ptr_val S v.
Proof. intros S ge m1 m2 op v1 t1 v2 t2 v Heq Hv1 Hv2 Hsem; destruct op; simpl in *;
    try (eapply sem_cmp_mem_equiv_no_scalar; eassumption);
    try (unfold Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor in *; solve_binarith_nptr Hsem).
  - unfold Cop.sem_add in *; destruct (Cop.classify_add t1 t2); try (solve_binarith_nptr Hsem);
      unfold Cop.sem_add_ptr_int, Cop.sem_add_ptr_long in *; destruct v1, v2; try discriminate; change Archi.ptr64 with true in *; try discriminate;
      injection Hsem as <-; split; try reflexivity; try (intros ? ? Hc; discriminate);
      intros b' ofs' Hc; injection Hc as <- _; first [eapply Hv1; reflexivity | eapply Hv2; reflexivity].
  - unfold Cop.sem_sub in *; destruct (Cop.classify_sub t1 t2); try (solve_binarith_nptr Hsem);
      destruct v1, v2; try discriminate; change Archi.ptr64 with true in *; try discriminate;
      try (destruct (eq_block _ _); try discriminate; destruct (_ && _); try discriminate);
      injection Hsem as <-; split; try reflexivity; try (intros ? ? Hc; discriminate);
      try (unfold Vptrofs; change Archi.ptr64 with true; intros ? ? Hc; discriminate);
      intros b' ofs' Hc; injection Hc as <- _; eapply Hv1; reflexivity.
  - unfold Cop.sem_shl, Cop.sem_shift in *; destruct (Cop.classify_shift t1 t2), v1, v2; try discriminate;
      try (destruct (Int.ltu _ _); try discriminate); try (destruct (Int64.ltu _ _); try discriminate);
      injection Hsem as <-; (split; [reflexivity | intros ? ? Hc; discriminate]).
  - unfold Cop.sem_shr, Cop.sem_shift in *; destruct (Cop.classify_shift t1 t2), v1, v2; try discriminate;
      try (destruct (Int.ltu _ _); try discriminate); try (destruct (Int64.ltu _ _); try discriminate);
      injection Hsem as <-; (split; [reflexivity | intros ? ? Hc; discriminate]). Qed.
Lemma cfg_expr_pure_eval_mem_equiv : forall S ge e le m1 m2 bound ke v,
  cfg_expr_pure bound ke -> mem_equiv_addr S m1 m2 -> no_scalar_ptr_env S le ->
  Clight.eval_expr ge e le m1 (to_clight_expr ke) v ->
  Clight.eval_expr ge e le m2 (to_clight_expr ke) v /\ no_scalar_ptr_val S v.
Proof. intros S ge e le m1 m2 bound ke; induction ke; intros val0 Hp Heq Hle Hev; simpl in Hp;
    try contradiction; inversion Hev; subst;
    try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end);
    try (split; [constructor | intros ? ? Hc; discriminate]).
  - split; [constructor; assumption | eapply Hle; eassumption].
  - destruct (IHke v1 Hp Heq Hle ltac:(eassumption)) as [Hev1 Hv1].
    destruct (sem_unary_op_mem_equiv_no_scalar S m1 m2 _ v1 _ val0 Heq Hv1 ltac:(eassumption)) as [Hs Hv]; split; [econstructor; [exact Hev1 | exact Hs] | exact Hv].
  - destruct Hp as [Hp1 Hp2]; destruct (IHke1 v1 Hp1 Heq Hle ltac:(eassumption)) as [Hev1 Hv1]; destruct (IHke2 v2 Hp2 Heq Hle ltac:(eassumption)) as [Hev2 Hv2].
    destruct (sem_binary_op_mem_equiv_no_scalar S ge m1 m2 _ v1 _ v2 _ val0 Heq Hv1 Hv2 ltac:(eassumption)) as [Hs Hv]; split; [econstructor; [exact Hev1 | exact Hev2 | exact Hs] | exact Hv].
  - destruct (IHke v1 Hp Heq Hle ltac:(eassumption)) as [Hev1 Hv1].
    destruct (sem_cast_mem_equiv_no_scalar S m1 m2 v1 _ _ val0 Heq Hv1 ltac:(eassumption)) as [Hs Hv]; split; [econstructor; [exact Hev1 | exact Hs] | exact Hv]. Qed.
Definition expr_is_pure (e : clight_expr) : Prop := exists bound, cfg_expr_pure bound e.
Definition cfg_instr_pure (ins : cfg_instr) : Prop :=
  match ins with
  | CISkip _ | CIBranchLt _ _ _ _ | CIBoundsCheck _ _ _ | CIReturnVoid => True
  | CIAlloc _ _ _ _ _ => False
  | CISet _ rhs _ | CIBranchBool rhs _ _ | CISwitch rhs _ _ | CILoad _ rhs _ _ | CIReturn rhs => expr_is_pure rhs
  | CIBranchCmp _ lhs rhs _ _ | CIStore lhs rhs _ _ => expr_is_pure lhs /\ expr_is_pure rhs
  | CIExternPure args _ | CICall _ _ args _ => Forall expr_is_pure args
  end.
Definition cfg_node_pure (nd : cfg_node) : Prop := cfg_instr_pure (cn_instr nd).
Definition cfg_func_pure (f : cfg_func) : Prop := Forall cfg_node_pure (cg_nodes f).
Lemma cfg_reachable_mem_equiv : forall S fe ge e f p1 le1 m1 m1' p2 le2 m2,
  cfg_func_pure f -> mem_equiv_addr S m1 m1' -> no_scalar_ptr_env S le1 -> no_scalar_ptr_mem S m1 ->
  cfg_reachable fe ge e f (p1, le1, m1) (p2, le2, m2) ->
  exists m2', cfg_reachable fe ge e f (p1, le1, m1') (p2, le2, m2') /\
    mem_equiv_addr S m2 m2' /\ no_scalar_ptr_env S le2 /\ no_scalar_ptr_mem S m2.
Proof. intros S fe ge e f p1 le1 m1 m1' p2 le2 m2 Hfp Heq0 Hle0 Hmem0 Hreach.
  remember (p1, le1, m1) as s0 eqn:Es0; remember (p2, le2, m2) as s2 eqn:Es2; revert p2 le2 m2 Es2.
  induction Hreach as [|[[pm lem] mm] [[pn len] mn] Hr IH Hst]; intros p2 le2 m2 Es2.
  - rewrite Es0 in Es2; injection Es2 as -> -> ->; exists m1'; split4; [apply CReach_refl | exact Heq0 | exact Hle0 | exact Hmem0].
  - injection Es2 as -> -> ->; destruct (IH pm lem mm eq_refl) as [mm' [Hr' [Heqm [Hlem Hmemm]]]].
    assert (Hnd_p : forall pc ins, In (mk_cfg_node pc ins) (cg_nodes f) -> cfg_instr_pure ins)
      by (intros pc ins Hin; exact (proj1 (Forall_forall cfg_node_pure (cg_nodes f)) Hfp _ Hin)).
    inversion Hst; subst;
      try now (exists mm'; split4; try assumption; eapply CReach_step; [exact Hr' |
             first [eapply CStep_skip; eassumption | eapply CStep_branch_true; eassumption | eapply CStep_branch_false; eassumption | eapply CStep_bounds; eassumption | eapply CStep_extern_pure; eassumption]]).
    + match goal with Hin : In (mk_cfg_node _ (CISet _ _ _)) _, Hx : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct (Hnd_p _ _ Hin) as [bd Hpure]; inversion Hx; subst end.
      destruct (cfg_expr_pure_eval_mem_equiv S ge e lem _ mm' bd _ _ Hpure Heqm Hlem ltac:(eassumption)) as [Hev' Hv].
      exists mm'; split4; try assumption; [eapply CReach_step; [exact Hr' | eapply CStep_set; [eassumption | constructor; exact Hev']] | apply no_scalar_ptr_env_set; [exact Hlem | exact Hv]].
    + match goal with Hin : In (mk_cfg_node _ (CIBranchCmp _ _ _ _ _)) _ |- _ => destruct (Hnd_p _ _ Hin) as [[bd1 Hp1] [bd2 Hp2]] end.
      destruct (cfg_expr_pure_eval_mem_equiv S ge e _ _ mm' bd1 _ _ Hp1 Heqm Hlem ltac:(eassumption)) as [Hev1 Hv1].
      destruct (cfg_expr_pure_eval_mem_equiv S ge e _ _ mm' bd2 _ _ Hp2 Heqm Hlem ltac:(eassumption)) as [Hev2 Hv2].
      destruct (sem_binary_op_mem_equiv_no_scalar S ge _ mm' _ _ _ _ _ _ Heqm Hv1 Hv2 ltac:(eassumption)) as [Hsem Hvb].
      assert (Hbv' : Cop.bool_val vb (to_ctype (BTint BI32 BSigned false)) mm' = Some b) by (rewrite <- (bool_val_mem_equiv S _ mm' vb _ Heqm Hvb); assumption).
      exists mm'; split4; try assumption; eapply CReach_step; [exact Hr' | eapply CStep_branch_cmp; [eassumption | exact Hev1 | exact Hev2 | exact Hsem | exact Hbv']].
    + match goal with Hin : In (mk_cfg_node _ (CIBranchBool _ _ _)) _ |- _ => destruct (Hnd_p _ _ Hin) as [bd Hp] end.
      destruct (cfg_expr_pure_eval_mem_equiv S ge e _ _ mm' bd _ _ Hp Heqm Hlem ltac:(eassumption)) as [Hevc Hvc].
      assert (Hbv' : Cop.bool_val vc (to_ctype (clight_typeof cond)) mm' = Some b) by (rewrite <- (bool_val_mem_equiv S _ mm' vc _ Heqm Hvc); assumption).
      exists mm'; split4; try assumption; eapply CReach_step; [exact Hr' | eapply CStep_branch_bool; [eassumption | exact Hevc | exact Hbv']].
    + match goal with Hin : In (mk_cfg_node _ (CISwitch _ _ _)) _ |- _ => destruct (Hnd_p _ _ Hin) as [bd Hp] end.
      destruct (cfg_expr_pure_eval_mem_equiv S ge e _ _ mm' bd _ _ Hp Heqm Hlem ltac:(eassumption)) as [Hevs _].
      exists mm'; split4; try assumption; eapply CReach_step; [exact Hr' | eapply CStep_switch; [eassumption | exact Hevs | assumption]].
    + match goal with Hin : In (mk_cfg_node _ (CILoad _ _ _ _)) _ |- _ => destruct (Hnd_p _ _ Hin) as [bd Hp] end.
      destruct (cfg_expr_pure_eval_mem_equiv S ge e lem _ mm' bd _ _ Hp Heqm Hlem ltac:(eassumption)) as [Hevp Hvp].
      assert (Hns : ~ S b) by (apply (Hvp b ofs eq_refl)).
      assert (Hld' : Mem.load (chunk_of_btype elem_ty) mm' b (Ptrofs.unsigned ofs) = Some vl) by (rewrite <- (mem_equiv_addr_load S _ mm' _ b _ Heqm Hns); assumption).
      pose proof (mem_load_no_scalar_ptr S _ _ b _ vl Hmemm Hns ltac:(eassumption)) as Hvl.
      exists mm'; split4; try assumption; [eapply CReach_step; [exact Hr' | eapply CStep_load; [eassumption | exact Hevp | exact Hld' | assumption]] | apply no_scalar_ptr_env_set; [exact Hlem | exact Hvl]].
    + match goal with Hin : In (mk_cfg_node _ (CIStore _ _ _ _)) _ |- _ => destruct (Hnd_p _ _ Hin) as [[bd1 Hp1] [bd2 Hp2]] end.
      destruct (cfg_expr_pure_eval_mem_equiv S ge e _ _ mm' bd1 _ _ Hp1 Heqm Hlem ltac:(eassumption)) as [Hevp Hvp].
      destruct (cfg_expr_pure_eval_mem_equiv S ge e _ _ mm' bd2 _ _ Hp2 Heqm Hlem ltac:(eassumption)) as [Hevr Hvr].
      assert (Hns : ~ S b) by (apply (Hvp b ofs eq_refl)).
      destruct (mem_equiv_addr_store_outside S _ mm' _ b _ v_wr m2 Heqm Hns ltac:(eassumption)) as [mn' [Hst' Heqn]].
      pose proof (mem_store_no_scalar_ptr S _ _ b _ v_wr m2 Hmemm (or_intror Hvr) ltac:(eassumption)) as Hmemn.
      exists mn'; split4; try assumption; eapply CReach_step; [exact Hr' | eapply CStep_store; [eassumption | exact Hevp | exact Hevr | exact Hst']].
    + exfalso; match goal with Hin : In (mk_cfg_node _ (CIAlloc _ _ _ _ _)) _ |- _ => exact (Hnd_p _ _ Hin) end. Qed.

(* ========================================================================= *)
(* 2. Purity of lowered expressions, loads, branches, and statements         *)
(* ========================================================================= *)

Definition loads_pure (loads : list (Z * clight_expr * btype)) : Prop :=
  Forall (fun x => expr_is_pure (snd (fst x))) loads.
Lemma resolve_field_addr_pure : forall comps bp bt fid fty ae fty',
  expr_is_pure bp -> resolve_field_addr comps bp bt fid fty = VOk (ae, fty') -> expr_is_pure ae.
Proof. intros comps bp bt fid fty ae fty' [bd Hp] H; unfold resolve_field_addr in H.
  destruct bt; try discriminate; destruct vol; try discriminate; destruct (lookup_comp comps cid) as [c|]; try discriminate.
  destruct (cd_is_struct c && negb (cd_packed c)); try discriminate; destruct (lookup_field (cd_fields c) fid) as [f|]; try discriminate.
  destruct (_ && _); try discriminate; inversion H; subst; exists bd; apply add_byte_offset_pure, Hp. Qed.
Lemma lower_expr_lval_pure : forall cfg mem_vars ex,
  (forall st ke loads st', 0 < ls_next_tmp st -> lower_expr cfg mem_vars ex st = VOk (ke, loads, st') ->
     expr_is_pure ke /\ loads_pure loads /\ ls_nodes st' = ls_nodes st) /\
  (forall st addr_e ty loads st', 0 < ls_next_tmp st -> lower_lval_addr cfg mem_vars ex st = VOk (addr_e, ty, loads, st') ->
     expr_is_pure addr_e /\ loads_pure loads /\ ls_nodes st' = ls_nodes st).
Proof. intros cfg mem_vars ex; induction ex; split; intros st;
    try (intros ? ? ? ? _ H; cbn [lower_lval_addr] in H; discriminate);
    try (intros ke loads st' _ H; cbn [lower_expr] in H;
         destruct ty; try discriminate; try destruct fsz; destruct vol; try discriminate;
         try (match goal with H' : context [btype_composites_closed_b ?ce ?t] |- _ => destruct (btype_composites_closed_b ce t); try discriminate end);
         inversion H; subst; split3; [exists 1; exact I | apply Forall_nil | reflexivity]).
  - intros ke loads st' Hnt H; cbn [lower_expr] in H.
    destruct (Z.gtb id 0) eqn:Hid; cbn [negb] in H; cbn iota in H; [|discriminate]; apply Z.gtb_lt in Hid.
    destruct (btype_volatile ty) eqn:Hv; cbn iota in H; [discriminate|].
    destruct ty; simpl in Hv; try subst vol; cbn [is_supported_mem_btype] in H; cbn iota in H;
      (destruct (is_mem_var mem_vars id); cbn iota in H; try discriminate);
      (try now (destruct (alloc_tmp st) as [t st1] eqn:Ea; unfold alloc_tmp in Ea; inversion Ea; subst; inversion H; subst; split3;
           [exists (ls_next_tmp st + 1); simpl; lia | apply Forall_cons; [exists (var_cfg_id id + 1); simpl; unfold var_cfg_id; lia | apply Forall_nil] | reflexivity]));
      (inversion H; subst; split3; [exists (var_cfg_id id + 1); simpl; unfold var_cfg_id; lia | apply Forall_nil | reflexivity]).
  - intros ae ty' loads st' _ H; cbn [lower_lval_addr] in H.
    destruct (Z.gtb id 0 && negb (btype_volatile ty) && is_mem_var mem_vars id) eqn:Ec; [|discriminate].
    apply andb_true_iff in Ec; destruct Ec as [Ec _]; apply andb_true_iff in Ec; destruct Ec as [Hid _]; apply Z.gtb_lt in Hid; inversion H; subst.
    split3; [exists (var_cfg_id id + 1); simpl; unfold var_cfg_id; lia | apply Forall_nil | reflexivity].
  - intros ke loads st' _ H; cbn [lower_expr] in H; destruct (Z.gtb tid 0 && negb (btype_volatile ty)) eqn:Ec; [|discriminate].
    apply andb_true_iff in Ec; destruct Ec as [Htid _]; apply Z.gtb_lt in Htid; inversion H; subst.
    split3; [exists (tmp_cfg_id tid + 1); simpl; unfold tmp_cfg_id; lia | apply Forall_nil | reflexivity].
  - intros ke loads st' Hnt H; cbn [lower_expr] in H; destruct (is_supported_mem_btype ty); [|discriminate].
    destruct (lower_expr cfg mem_vars ex st) as [[[kptr l1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (clight_typeof kptr); try discriminate; destruct vol; try discriminate.
    destruct (alloc_tmp st1) as [t st2] eqn:Ea; unfold alloc_tmp in Ea; inversion Ea; subst; inversion H; subst.
    destruct IHex as [IHe _]; destruct (IHe _ _ _ _ Hnt El) as [Hp [Hl Hn]]; pose proof (lower_expr_mono _ _ _ _ _ _ _ El) as [_ [Hnt1 _]].
    split3; [exists (ls_next_tmp st1 + 1); simpl; lia | apply Forall_app; split; [exact Hl | apply Forall_cons; [exact Hp | apply Forall_nil]] | exact Hn].
  - intros ae ty' loads st' Hnt H; cbn [lower_lval_addr] in H; destruct (btype_volatile ty); [discriminate|].
    destruct (lower_expr cfg mem_vars ex st) as [[[kptr l1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (clight_typeof kptr); try discriminate; destruct vol; try discriminate; inversion H; subst.
    destruct IHex as [IHe _]; destruct (IHe _ _ _ _ Hnt El) as [[bd Hp] [Hl Hn]]; split3; [exists bd; apply retype_ptr_pure, Hp | exact Hl | exact Hn].
  - intros ke loads st' Hnt H; cbn [lower_expr] in H; destruct ty; try discriminate; destruct vol; try discriminate.
    destruct (lower_lval_addr cfg mem_vars ex st) as [[[[ae ty0] l1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H; inversion H; subst.
    destruct IHex as [_ IHlv]; destruct (IHlv _ _ _ _ _ Hnt El) as [[bd Hp] [Hl Hn]]; split3; [exists bd; apply retype_ptr_pure, Hp | exact Hl | exact Hn].
  - intros ke loads st' Hnt H; cbn [lower_expr] in H; destruct op; try discriminate; (destruct (btype_volatile ty); [discriminate|]);
      (destruct (lower_expr cfg mem_vars ex st) as [[[ka l1] st1]|] eqn:El; [|discriminate]); cbn [vbind] in H;
      (destruct (clight_typeof ka); try (destruct vol; [discriminate|]));
      (inversion H; subst; destruct IHex as [IHe _]; destruct (IHe _ _ _ _ Hnt El) as [[bd Hp] [Hl Hn]]; split3; [exists bd; exact Hp | exact Hl | exact Hn]).
  - intros ke loads st' Hnt H; cbn [lower_expr] in H; destruct (btype_volatile ty); [discriminate|].
    destruct (lower_expr cfg mem_vars ex1 st) as [[[ka l1] st1]|] eqn:El1; [|discriminate]; cbn [vbind] in H.
    destruct (lower_expr cfg mem_vars ex2 st1) as [[[kb l2] st2]|] eqn:El2; [|discriminate]; cbn [vbind] in H.
    destruct (check_binop_types _ _ _ _); [|discriminate]; inversion H; subst; pose proof (lower_expr_mono _ _ _ _ _ _ _ El1) as [_ [Hnt1 _]].
    destruct IHex1 as [IH1 _]; destruct (IH1 _ _ _ _ Hnt El1) as [[b1 Hp1] [Hl1 Hn1]].
    destruct IHex2 as [IH2 _]; destruct (IH2 st1 _ _ _ ltac:(lia) El2) as [[b2 Hp2] [Hl2 Hn2]].
    split3; [exists (Z.max b1 b2); simpl; split; [apply (cfg_expr_pure_mono b1 (Z.max b1 b2) _ ltac:(lia) Hp1) | apply (cfg_expr_pure_mono b2 (Z.max b1 b2) _ ltac:(lia) Hp2)]
            | apply Forall_app; split; assumption | congruence].
  - intros ke loads st' Hnt H; cbn [lower_expr] in H; destruct (btype_volatile ty) eqn:Hv; [discriminate|]; destruct (is_agg_btype ty); [discriminate|].
    destruct (lower_expr cfg mem_vars ex st) as [[[ka l1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct IHex as [IHe _]; destruct (IHe _ _ _ _ Hnt El) as [[bd Hp] [Hl Hn]].
    destruct (clight_typeof ka); try (destruct vol; try discriminate);
      try now (destruct (btype_eqb _ ty && is_idempotent_cast_btype ty); (inversion H; subst; split3; [exists bd; exact Hp | exact Hl | exact Hn])).
    destruct ty; simpl in Hv; try subst vol; (inversion H; subst; split3; [first [exists bd; exact Hp | exists bd; apply retype_ptr_pure, Hp] | exact Hl | exact Hn]).
  - intros ke loads st' Hnt H; cbn [lower_expr] in H.
    destruct (lower_lval_addr cfg mem_vars ex st) as [[[[bp bt] l1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (resolve_field_addr (lc_composites cfg) bp bt fid ty) as [[ae fty']|] eqn:Hr; [|discriminate]; cbn [vbind] in H.
    destruct IHex as [_ IHlv]; destruct (IHlv _ _ _ _ _ Hnt El) as [Hp [Hl Hn]].
    pose proof (resolve_field_addr_pure _ _ _ _ _ _ _ Hp Hr) as Hpa; pose proof (lower_lval_addr_mono _ _ _ _ _ _ _ _ El) as [_ [Hnt1 _]].
    destruct fty'; try (destruct vol; [discriminate|]); cbn [is_supported_mem_btype] in H; cbn iota in H; try discriminate.
    all: try now (destruct (alloc_tmp st1) as [t st2] eqn:Ea; unfold alloc_tmp in Ea; inversion Ea; subst; inversion H; subst; split3;
              [exists (ls_next_tmp st1 + 1); simpl; lia | apply Forall_app; split; [exact Hl | apply Forall_cons; [exact Hpa | apply Forall_nil]] | exact Hn]).
    inversion H; subst; destruct Hpa as [bd Hpa]; split3; [exists bd; apply retype_ptr_pure, Hpa | exact Hl | exact Hn].
  - intros ae ty' loads st' Hnt H; cbn [lower_lval_addr] in H.
    destruct (lower_lval_addr cfg mem_vars ex st) as [[[[bp bt] l1] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (resolve_field_addr (lc_composites cfg) bp bt fid ty) as [[ae' fty']|] eqn:Hr; [|discriminate]; cbn [vbind] in H; inversion H; subst.
    destruct IHex as [_ IHlv]; destruct (IHlv _ _ _ _ _ Hnt El) as [Hp [Hl Hn]]; split3; [eapply resolve_field_addr_pure; eassumption | exact Hl | exact Hn]. Qed.
Lemma emit_loads_nodes_pure : forall start_pc loads st after_pc st',
  loads_pure loads -> Forall cfg_node_pure (ls_nodes st) -> emit_loads start_pc loads st = (after_pc, st') -> Forall cfg_node_pure (ls_nodes st').
Proof. intros start_pc loads; revert start_pc; induction loads as [|[[dst ptr] ty] tl IH]; intros start_pc st after_pc st' Hlp Hnd Hem; cbn [emit_loads] in Hem;
    [inversion Hem; subst; exact Hnd | inversion Hlp; subst; destruct (alloc_pc st) as [nxt st1] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst;
     eapply IH; [exact H2 | | exact Hem]; simpl; apply Forall_cons; [exact H1 | exact Hnd]]. Qed.
Lemma emit_branch_nodes_pure : forall br_pc kc t_pc f_pc st,
  expr_is_pure kc -> Forall cfg_node_pure (ls_nodes st) -> Forall cfg_node_pure (ls_nodes (emit_branch br_pc kc t_pc f_pc st)).
Proof. intros br_pc kc; revert br_pc; induction kc; intros br_pc t_pc f_pc st [bd Hp] Hnd; cbn [emit_branch];
    try (apply Forall_cons; [exists bd; exact Hp | exact Hnd]).
  - destruct op; try (apply Forall_cons; [exists bd; exact Hp | exact Hnd]); destruct ty; try (apply Forall_cons; [exists bd; exact Hp | exact Hnd]);
      destruct vol; [apply Forall_cons; [exists bd; exact Hp | exact Hnd] | apply IHkc; [exists bd; exact Hp | exact Hnd]].
  - destruct ty; try (apply Forall_cons; [exists bd; exact Hp | exact Hnd]); destruct sz, sg, vol; try (apply Forall_cons; [exists bd; exact Hp | exact Hnd]);
      destruct (_ && _); [apply Forall_cons; [destruct Hp as [H1 H2]; split; exists bd; assumption | exact Hnd] | apply Forall_cons; [exists bd; exact Hp | exact Hnd]]. Qed.
Lemma alloc_n_pcs_nodes : forall A (l : list A) st pcs st',
  alloc_n_pcs l st = (pcs, st') -> ls_nodes st' = ls_nodes st /\ ls_next_tmp st' = ls_next_tmp st /\ length pcs = length l.
Proof. intros A l; induction l as [|x tl IH]; intros st pcs st' H; cbn [alloc_n_pcs] in H; [inversion H; subst; split3; reflexivity|].
  destruct (alloc_pc st) as [pc st1] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst; destruct (alloc_n_pcs tl _) as [pcs1 st2] eqn:Er; inversion H; subst.
  destruct (IH _ _ _ Er) as [Hn [Ht Hl]]; simpl in *; split3; [exact Hn | exact Ht | f_equal; exact Hl]. Qed.
Lemma lower_stmt_nodes_pure : forall cfg mem_vars ep np bp cp s st st',
  0 < ls_next_tmp st -> Forall cfg_node_pure (ls_nodes st) ->
  lower_stmt cfg mem_vars ep np bp cp s st = VOk st' -> Forall cfg_node_pure (ls_nodes st').
Proof. intros cfg mem_vars.
  assert (Hms : forall ep np lhs rhs st st', 0 < ls_next_tmp st -> Forall cfg_node_pure (ls_nodes st) ->
    lower_mem_store cfg mem_vars ep np lhs rhs st = VOk st' -> Forall cfg_node_pure (ls_nodes st')).
  { intros ep np lhs rhs st st' Hnt Hnd Hm; unfold lower_mem_store in Hm.
    destruct (lower_lval_addr cfg mem_vars lhs st) as [[[[ae et] l1] st1]|] eqn:E1; [|discriminate]; cbn [vbind] in Hm; destruct (is_supported_mem_btype et); [|discriminate].
    destruct (lower_expr cfg mem_vars rhs st1) as [[[kr l2] st2]|] eqn:E2; [|discriminate]; cbn [vbind] in Hm; destruct (emit_loads ep (l1 ++ l2) st2) as [after st3] eqn:Em; inversion Hm; subst.
    pose proof (lower_lval_addr_mono _ _ _ _ _ _ _ _ E1) as [_ [Hnt1 _]]; destruct (proj2 (lower_expr_lval_pure cfg mem_vars lhs) _ _ _ _ _ Hnt E1) as [Hpa [Hl1 Hn1]].
    destruct (proj1 (lower_expr_lval_pure cfg mem_vars rhs) st1 _ _ _ ltac:(lia) E2) as [[bd Hpr] [Hl2 Hn2]].
    apply Forall_cons; [split; [exact Hpa | exists bd; apply cast_for_assign_pure, Hpr] | eapply emit_loads_nodes_pure; [| | exact Em]; [apply Forall_app; split; assumption | rewrite Hn2, Hn1; exact Hnd]]. }
  assert (Hel : forall es st kes loads st', 0 < ls_next_tmp st -> lower_expr_list cfg mem_vars es st = VOk (kes, loads, st') ->
    Forall expr_is_pure kes /\ loads_pure loads /\ ls_nodes st' = ls_nodes st).
  { induction es as [|e tl IHe]; intros st kes loads st' Hnt H; cbn [lower_expr_list] in H; [inversion H; subst; split3; [apply Forall_nil | apply Forall_nil | reflexivity]|].
    destruct (lower_expr cfg mem_vars e st) as [[[ke l1] st1]|] eqn:El1; [|discriminate]; cbn [vbind] in H; destruct (lower_expr_list cfg mem_vars tl st1) as [[[ktl l2] st2]|] eqn:El2; [|discriminate]; cbn [vbind] in H; inversion H; subst.
    pose proof (lower_expr_mono _ _ _ _ _ _ _ El1) as [_ [Hnt1 _]]; destruct (proj1 (lower_expr_lval_pure cfg mem_vars e) _ _ _ _ Hnt El1) as [Hp1 [Hl1 Hn1]].
    destruct (IHe st1 _ _ _ ltac:(lia) El2) as [Hp2 [Hl2 Hn2]]; split3; [apply Forall_cons; assumption | apply Forall_app; split; assumption | congruence]. }
  fix IH 5; intros ep np bp cp s st st' Hnt Hnd H.
  destruct s as [|lhs rhs|tid rhs|ret fn_expr args|? ? ?|? ? ?|s1 s2|cond s_then s_else|body incr|cond cases| | |e|?|?|? ?]; cbn [lower_stmt] in H; try discriminate.
  - inversion H; subst; apply Forall_cons; [exact I | exact Hnd].
  - destruct lhs; try (eapply Hms; eassumption); destruct (is_mem_var mem_vars id); cbn [negb] in H; [eapply Hms; eassumption|].
    destruct (Z.gtb id 0 && is_supported_mem_btype ty); [|discriminate]; destruct (lower_expr cfg mem_vars rhs st) as [[[kr loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [after st2] eqn:Em; inversion H; subst; destruct (proj1 (lower_expr_lval_pure cfg mem_vars rhs) _ _ _ _ Hnt El) as [[bd Hp] [Hl Hn]].
    apply Forall_cons; [exists bd; apply cast_for_assign_pure, Hp | eapply emit_loads_nodes_pure; [| | exact Em]; [exact Hl | rewrite Hn; exact Hnd]].
  - destruct (Z.gtb tid 0); [|discriminate]; destruct (lower_expr cfg mem_vars rhs st) as [[[kr loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [after st2] eqn:Em; inversion H; subst; destruct (proj1 (lower_expr_lval_pure cfg mem_vars rhs) _ _ _ _ Hnt El) as [Hp [Hl Hn]].
    apply Forall_cons; [exact Hp | eapply emit_loads_nodes_pure; [| | exact Em]; [exact Hl | rewrite Hn; exact Hnd]].
  - destruct fn_expr; try discriminate; destruct (Z.gtb id 0); cbn [negb] in H; [|discriminate].
    destruct (lower_expr_list cfg mem_vars args st) as [[[kargs loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [after st2] eqn:Em; destruct (Hel _ _ _ _ _ Hnt El) as [Hp [Hl Hn]].
    assert (Hnd2 : Forall cfg_node_pure (ls_nodes st2)) by (eapply emit_loads_nodes_pure; [| | exact Em]; [exact Hl | rewrite Hn; exact Hnd]).
    destruct ret as [tid|]; [destruct (Z.gtb tid 0 && z_in_list_b id (lc_verified_callees cfg)); [|discriminate]; inversion H; subst; apply Forall_cons; assumption
      | destruct (z_in_list_b id (lc_pure_externs cfg)); [inversion H; subst; apply Forall_cons; assumption|];
        destruct (z_in_list_b id (lc_verified_callees cfg)); [|discriminate]; inversion H; subst; apply Forall_cons; assumption].
  - destruct (alloc_pc st) as [mid st1] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst st1; clear Ea.
    destruct (lower_stmt cfg mem_vars ep mid bp cp s1 _) as [st2|] eqn:E1; [|discriminate]; cbn [vbind] in H.
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt2 _]]; eapply IH; [| | exact H]; [simpl in *; lia | eapply IH; [| | exact E1]; [exact Hnt | exact Hnd]].
  - destruct (lower_expr cfg mem_vars cond st) as [[[kc loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H; destruct (emit_loads ep loads st1) as [br_pc st2] eqn:Em.
    destruct (alloc_pc st2) as [t_pc st3] eqn:Ea1; unfold alloc_pc in Ea1; inversion Ea1; subst st3; clear Ea1.
    destruct (alloc_pc _) as [f_pc st4] eqn:Ea2; unfold alloc_pc in Ea2; inversion Ea2; subst st4; clear Ea2.
    destruct (lower_stmt cfg mem_vars t_pc np bp cp s_then (emit_branch br_pc kc t_pc f_pc _)) as [st6|] eqn:Et; [|discriminate]; cbn [vbind] in H.
    pose proof (lower_expr_mono _ _ _ _ _ _ _ El) as [_ [Hnt1 _]]; pose proof (emit_loads_mono _ _ _ _ _ Em) as [_ [Hnt2 _]].
    pose proof (emit_branch_mono br_pc kc t_pc f_pc (mk_lower_state (ls_next_pc st2 + 1 + 1) (ls_next_tmp st2) (ls_nodes st2))) as [_ [Hnt5 _]].
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Et) as [_ [Hnt6 _]]; destruct (proj1 (lower_expr_lval_pure cfg mem_vars cond) _ _ _ _ Hnt El) as [Hp [Hl Hn]].
    assert (Hnd5 : Forall cfg_node_pure (ls_nodes (emit_branch br_pc kc t_pc f_pc (mk_lower_state (ls_next_pc st2 + 1 + 1) (ls_next_tmp st2) (ls_nodes st2)))))
      by (apply emit_branch_nodes_pure; [exact Hp | cbn [ls_nodes]; eapply emit_loads_nodes_pure; [| | exact Em]; [exact Hl | rewrite Hn; exact Hnd]]).
    eapply IH; [| | exact H]; [simpl in *; lia | eapply IH; [| | exact Et]; [simpl in *; lia | exact Hnd5]].
  - destruct (alloc_pc st) as [hdr_pc st1] eqn:Ea1; unfold alloc_pc in Ea1; inversion Ea1; subst st1; clear Ea1.
    assert (Hnd2 : Forall cfg_node_pure (ls_nodes (emit_node ep (CISkip hdr_pc) (mk_lower_state (ls_next_pc st + 1) (ls_next_tmp st) (ls_nodes st))))) by (apply Forall_cons; [exact I | exact Hnd]).
    destruct (is_skip_stmt incr); [eapply IH; [| | exact H]; [exact Hnt | exact Hnd2]|].
    destruct (alloc_pc (emit_node ep (CISkip hdr_pc) _)) as [inc_pc st3] eqn:Ea2; unfold alloc_pc in Ea2; inversion Ea2; subst st3; clear Ea2.
    destruct (lower_stmt cfg mem_vars hdr_pc inc_pc (Some np) (Some inc_pc) body _) as [st4|] eqn:Eb; [|discriminate]; cbn [vbind] in H.
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Eb) as [_ [Hnt4 _]]; eapply IH; [| | exact H]; [simpl in *; lia | eapply IH; [| | exact Eb]; [exact Hnt | exact Hnd2]].
  - destruct (switch_cases_valid nil false cases); cbn [negb] in H; [|discriminate].
    destruct (lower_expr cfg mem_vars cond st) as [[[kscrut loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H.
    destruct (emit_loads ep loads st1) as [sw_pc st2] eqn:Em; destruct (alloc_n_pcs cases st2) as [pcs st3] eqn:En; destruct (build_switch_targets cases pcs np) as [targets def_pc].
    pose proof (lower_expr_mono _ _ _ _ _ _ _ El) as [_ [Hnt1 _]]; pose proof (emit_loads_mono _ _ _ _ _ Em) as [_ [Hnt2 _]].
    destruct (alloc_n_pcs_nodes _ _ _ _ _ En) as [Hn3 [Hnt3 _]]; destruct (proj1 (lower_expr_lval_pure cfg mem_vars cond) _ _ _ _ Hnt El) as [Hp [Hl Hn1]].
    set (st4 := emit_node sw_pc (CISwitch kscrut targets def_pc) st3) in *.
    assert (Hnd4 : Forall cfg_node_pure (ls_nodes st4)) by (unfold st4; apply Forall_cons; [exact Hp | rewrite Hn3; eapply emit_loads_nodes_pure; [| | exact Em]; [exact Hl | rewrite Hn1; exact Hnd]]).
    assert (Hnt4 : 0 < ls_next_tmp st4) by (unfold st4; simpl; lia).
    clearbody st4; clear El Em En Hn3 Hnt3 Hp Hl Hn1 Hnt1 Hnt2 Hnt Hnd targets def_pc kscrut loads sw_pc st st1 st2 st3.
    revert pcs st4 st' Hnt4 Hnd4 H; induction cases as [|[k b] ctl IHc]; intros ps cur_st res_st Hntc Hndc Hc; destruct ps as [|cpc ptl]; try discriminate.
    + inversion Hc; subst; exact Hndc.
    + cbn beta iota zeta in Hc; destruct (lower_stmt cfg mem_vars cpc (match ptl with npc :: _ => npc | nil => np end) (Some np) cp b cur_st) as [st'0|] eqn:Eb; cbn [vbind] in Hc; [|discriminate].
      pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Eb) as [_ [Hnt0 _]]; eapply IHc; [| | exact Hc]; [lia | eapply IH; [| | exact Eb]; [exact Hntc | exact Hndc]].
  - destruct bp; [inversion H; subst; apply Forall_cons; [exact I | exact Hnd] | discriminate].
  - destruct cp; [inversion H; subst; apply Forall_cons; [exact I | exact Hnd] | discriminate].
  - destruct e as [e|]; [|inversion H; subst; apply Forall_cons; [exact I | exact Hnd]].
    destruct (lower_expr cfg mem_vars e st) as [[[ke loads] st1]|] eqn:El; [|discriminate]; cbn [vbind] in H; destruct (emit_loads ep loads st1) as [after st2] eqn:Em; inversion H; subst.
    destruct (proj1 (lower_expr_lval_pure cfg mem_vars e) _ _ _ _ Hnt El) as [Hp [Hl Hn]]; apply Forall_cons; [exact Hp | eapply emit_loads_nodes_pure; [| | exact Em]; [exact Hl | rewrite Hn; exact Hnd]]. Qed.

Theorem lower_clight_function_pure : forall cfg entry_env kf f,
  lower_clight_function cfg entry_env kf = VOk f -> cfg_func_pure f.
Proof. intros cfg entry_env kf f H; unfold lower_clight_function in H.
  destruct (lower_stmt cfg (collect_mem_vars (lc_global_vars cfg) kf) 0 1 None None (kf_body kf) _) as [st'|] eqn:El; [|discriminate]; cbn [vbind] in H; inversion H; subst.
  eapply lower_stmt_nodes_pure; [| | exact El]; [simpl; pose proof (fresh_tmp_base_ge_2 (lc_global_vars cfg) kf); lia | simpl; apply Forall_cons; [exact I | apply Forall_nil]]. Qed.

(* ========================================================================= *)
(* 3. Statement simulation helpers: casts, stores, env updates, switch       *)
(* ========================================================================= *)

Lemma val_load_result_sem_cast : forall ty v2 t_src m v,
  is_supported_mem_btype ty = true -> Cop.sem_cast v2 t_src (to_ctype ty) m = Some v ->
  Val.load_result (chunk_of_btype ty) v = v.
Proof. intros ty v2 t_src m v Hsup Hsc.
  assert (Hnb : forall b : bool, Val.load_result Mbool (Vint (if b then Int.zero else Int.one)) = Vint (if b then Int.zero else Int.one)) by (destruct b; reflexivity).
  destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; simpl in Hsup; try discriminate; destruct vol; try discriminate; cbn [to_ctype chunk_of_btype] in *.
  - destruct sz; unfold Cop.sem_cast in Hsc; destruct t_src as [|? ? ?|? ?|fsz1 ?| | | | |]; try destruct fsz1;
      cbn [Cop.classify_cast to_intsize to_signedness] in Hsc; change Archi.ptr64 with true in Hsc;
      try (destruct (Ctypes.intsize_eq _ _) in Hsc; try congruence); cbn beta iota in Hsc; destruct v2; try discriminate;
      try (destruct (Cop.cast_float_int _ _) in Hsc; try discriminate); try (destruct (Cop.cast_single_int _ _) in Hsc; try discriminate);
      try (destruct (Mem.weak_valid_pointer _ _ _) in Hsc; try discriminate); injection Hsc as <-;
      (try now apply Hnb); (try now (destruct sg; cbn [Val.load_result Cop.cast_int_int]; f_equal; first [apply Int.sign_ext_idem; lia | apply Int.zero_ext_idem; lia | reflexivity])); reflexivity.
  - unfold Cop.sem_cast in Hsc; destruct t_src as [|? ? ?|? ?|fsz1 ?| | | | |]; try destruct fsz1; cbn [Cop.classify_cast] in Hsc;
      change Archi.ptr64 with true in Hsc; cbn beta iota in Hsc; destruct v2; try discriminate;
      try (destruct (Cop.cast_float_long _ _) in Hsc; try discriminate); try (destruct (Cop.cast_single_long _ _) in Hsc; try discriminate);
      injection Hsc as <-; cbn [Val.load_result]; try change Archi.ptr64 with true; reflexivity.
  - destruct fsz; unfold Cop.sem_cast in Hsc; destruct t_src as [|? ? ?|? ?|fsz1 ?| | | | |]; try destruct fsz1; cbn [Cop.classify_cast to_floatsize] in Hsc;
      destruct v2; try discriminate; injection Hsc as <-; reflexivity.
  - unfold Cop.sem_cast in Hsc; destruct t_src as [|? ? ?|? ?|fsz1 ?| | | | |]; try destruct fsz1; cbn [Cop.classify_cast] in Hsc;
      change Archi.ptr64 with true in Hsc; cbn beta iota in Hsc; destruct v2; try discriminate; injection Hsc as <-;
      unfold Mptr; change Archi.ptr64 with true; cbn [Val.load_result]; try change Archi.ptr64 with true; reflexivity. Qed.
Lemma bool_val_lower_type : forall cfg mem_vars a st ka loads st' v m b,
  lower_expr cfg mem_vars a st = VOk (ka, loads, st') ->
  Cop.bool_val v (to_ctype (clight_typeof a)) m = Some b -> Cop.bool_val v (to_ctype (clight_typeof ka)) m = Some b.
Proof. intros cfg mem_vars a st ka loads st' v m b Hlo Hbv.
  destruct (lower_expr_type_rel _ _ _ _ _ _ _ Hlo) as [Heq | [[et [n [Ha Hka]]] | [cid [[Ha | Ha] _]]]];
    [rewrite Heq; exact Hbv | rewrite Ha in Hbv; rewrite Hka; exact Hbv | rewrite Ha in Hbv; discriminate | rewrite Ha in Hbv; discriminate]. Qed.
Lemma sem_switch_arg_lower_type : forall cfg mem_vars a st ka loads st' v k,
  lower_expr cfg mem_vars a st = VOk (ka, loads, st') ->
  Cop.sem_switch_arg v (to_ctype (clight_typeof a)) = Some k -> Cop.sem_switch_arg v (to_ctype (clight_typeof ka)) = Some k.
Proof. intros cfg mem_vars a st ka loads st' v k Hlo Hsw.
  destruct (lower_expr_type_rel _ _ _ _ _ _ _ Hlo) as [Heq | [[et [n [Ha _]]] | [cid [[Ha | Ha] _]]]];
    [rewrite Heq; exact Hsw | rewrite Ha in Hsw; discriminate | rewrite Ha in Hsw; discriminate | rewrite Ha in Hsw; discriminate]. Qed.
Lemma assign_loc_supported_store : forall ge ty m b ofs v m',
  is_supported_mem_btype ty = true -> Clight.assign_loc ge (to_ctype ty) m b ofs Ctypes.Full v m' ->
  Mem.store (chunk_of_btype ty) m b (Ptrofs.unsigned ofs) v = Some m'.
Proof. intros ge ty m b ofs v m' Hsup Hal; pose proof (access_mode_supported_btype ty Hsup) as Ham; inversion Hal; subst; try congruence.
  rewrite Ham in H; injection H as <-; unfold Mem.storev in H0; destruct (zle (Ptrofs.unsigned ofs + size_chunk (chunk_of_btype ty)) Ptrofs.modulus); [exact H0 | discriminate]. Qed.
Lemma lower_env_rel_set_temp : forall ge e mem_vars max_id le_cl le_cfg m tid v,
  0 < tid <= max_id -> lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
  lower_env_rel ge e mem_vars max_id (Maps.PTree.set (pos_of_z tid) v le_cl) (Maps.PTree.set (pos_of_z (tmp_cfg_id tid)) v le_cfg) m.
Proof. intros ge e mem_vars max_id le_cl le_cfg m tid v Htid [Ht [Hnm [Hml [Hmg Hng]]]].
  assert (Hvt : forall vid, 0 < vid -> pos_of_z (var_cfg_id vid) <> pos_of_z (tmp_cfg_id tid))
    by (intros vid Hv Heq; apply pos_of_z_inj in Heq; unfold var_cfg_id, tmp_cfg_id in *; lia).
  split5;
    [ intros tid' Htid'; destruct (Z.eq_dec tid' tid) as [->|Hne]; [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso by (intro Hc; apply pos_of_z_inj in Hc; unfold tmp_cfg_id in *; lia); apply Ht, Htid']
    | intros vid b ty v0 Hvid Hmv Hs Hget Hld; rewrite Maps.PTree.gso by (apply Hvt; lia); eapply Hnm; eassumption
    | intros vid b ty Hvid Hmv Hget; rewrite Maps.PTree.gso by (apply Hvt; lia); eapply Hml; eassumption
    | intros vid b Hvid Hmv Hget Hsym; rewrite Maps.PTree.gso by (apply Hvt; lia); eapply Hmg; eassumption
    | exact Hng ]. Qed.
Lemma lower_env_rel_assign_scalar : forall ge e mem_vars max_id le_cl le_cfg m m' vid b ty v2 t_src v,
  env_blocks_disjoint ge e -> 0 < vid <= max_id -> is_mem_var mem_vars vid = false -> is_supported_mem_btype ty = true ->
  Maps.PTree.get (pos_of_z vid) e = Some (b, to_ctype ty) -> Cop.sem_cast v2 t_src (to_ctype ty) m = Some v ->
  Mem.store (chunk_of_btype ty) m b 0 v = Some m' -> lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
  lower_env_rel ge e mem_vars max_id le_cl (Maps.PTree.set (pos_of_z (var_cfg_id vid)) v le_cfg) m'.
Proof. intros ge e mem_vars max_id le_cl le_cfg m m' vid b ty v2 t_src v [Hed _] Hvid Hmv Hsup Hget Hsc Hst [Ht [Hnm [Hml [Hmg Hng]]]].
  split5.
  - intros tid Htid; rewrite Maps.PTree.gso; [apply Ht, Htid | intro Hc; apply pos_of_z_inj in Hc; unfold tmp_cfg_id, var_cfg_id in *; lia].
  - intros vid' b' ty' v' Hvid' Hmv' Hsup' Hget' Hld'; destruct (Z.eq_dec vid' vid) as [->|Hne].
    + rewrite Maps.PTree.gss; rewrite Hget in Hget'; injection Hget' as -> Htyeq.
      pose proof (access_mode_supported_btype ty Hsup) as Ham1; pose proof (access_mode_supported_btype ty' Hsup') as Ham2.
      rewrite <- Htyeq, Ham1 in Ham2; injection Ham2 as Hch; rewrite <- Hch, (Mem.load_store_same _ _ _ _ _ _ Hst) in Hld'.
      injection Hld' as <-; f_equal; symmetry; eapply val_load_result_sem_cast; eassumption.
    + rewrite Maps.PTree.gso by (intro Hc; apply pos_of_z_inj in Hc; unfold var_cfg_id in *; lia).
      assert (Hbne : b' <> b) by (intro Heq; subst b'; apply Hne; pose proof (Hed _ _ _ _ _ Hget' Hget) as Hp; apply pos_of_z_inj in Hp; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst _ b' 0 (or_introl Hbne)) in Hld'; eapply Hnm; eassumption.
  - intros vid' b' ty' Hvid' Hmv' Hget'; assert (Hne : vid' <> vid) by (intro; subst; congruence);
      rewrite Maps.PTree.gso by (intro Hc; apply pos_of_z_inj in Hc; unfold var_cfg_id in *; lia); eapply Hml; eassumption.
  - intros vid' b' Hvid' Hmv' Hget' Hsym; assert (Hne : vid' <> vid) by (intro; subst; congruence);
      rewrite Maps.PTree.gso by (intro Hc; apply pos_of_z_inj in Hc; unfold var_cfg_id in *; lia); eapply Hmg; eassumption.
  - exact Hng. Qed.
Lemma lower_env_rel_store_outside : forall ge e mem_vars max_id le_cl le_cfg m m' chunk b ofs v,
  ~ is_scalar_local_block e mem_vars max_id b -> Mem.store chunk m b ofs v = Some m' ->
  lower_env_rel ge e mem_vars max_id le_cl le_cfg m -> lower_env_rel ge e mem_vars max_id le_cl le_cfg m'.
Proof. intros ge e mem_vars max_id le_cl le_cfg m m' chunk b ofs v Hns Hst [Ht [Hnm [Hml [Hmg Hng]]]]; split5; try assumption.
  intros vid b' ty v0 Hvid Hmv Hsup Hget Hld; assert (Hbne : b' <> b) by (intro; subst; apply Hns; exists vid, (to_ctype ty); auto).
  rewrite (Mem.load_store_other _ _ _ _ _ _ Hst _ b' 0 (or_introl Hbne)) in Hld; eapply Hnm; eassumption. Qed.
Fixpoint select_switch_case_list (n : Z) (cs : list (option Z * clight_stmt)) : option (list (option Z * clight_stmt)) :=
  match cs with nil => None | (Some c, _) :: tl => if Z.eqb c n then Some cs else select_switch_case_list n tl | (None, _) :: tl => select_switch_case_list n tl end.
Fixpoint select_switch_default_list (cs : list (option Z * clight_stmt)) : list (option Z * clight_stmt) :=
  match cs with (Some _, _) :: tl => select_switch_default_list tl | _ => cs end.
Definition select_switch_list (n : Z) (cs : list (option Z * clight_stmt)) : list (option Z * clight_stmt) :=
  match select_switch_case_list n cs with Some cs' => cs' | None => select_switch_default_list cs end.
Fixpoint seq_of_cases (cs : list (option Z * clight_stmt)) : clight_stmt :=
  match cs with nil => KSSkip | (_, b) :: tl => KSSeq b (seq_of_cases tl) end.
Fixpoint max_id_cases (cs : list (option Z * clight_stmt)) : Z :=
  match cs with nil => 0 | (_, b) :: tl => Z.max (max_id_stmt b) (max_id_cases tl) end.
Definition switch_suffix_pc (ps : list Z) (next_pc : Z) : Z :=
  match ps with cpc :: _ => cpc | nil => next_pc end.
Fixpoint lower_cases_fn (cfg : lower_config) (mem_vars : list Z) (next_pc : Z) (cont_pc : option Z)
  (cs : list (option Z * clight_stmt)) (ps : list Z) (cur_st : lower_state) : validation_result lower_state :=
  match cs, ps with
  | nil, nil => VOk cur_st
  | (_, body) :: ctl, cpc :: ptl =>
      vbind (lower_stmt cfg mem_vars cpc (switch_suffix_pc ptl next_pc) (Some next_pc) cont_pc body cur_st)
        (fun st' => lower_cases_fn cfg mem_vars next_pc cont_pc ctl ptl st')
  | _, _ => VErr (ControlFlowMismatch 604)
  end.
Lemma to_clight_ls_select_switch : forall n cs,
  Clight.select_switch n (to_clight_ls cs) = to_clight_ls (select_switch_list n cs).
Proof. intros n cs; unfold Clight.select_switch, select_switch_list.
  assert (Hc : Clight.select_switch_case n (to_clight_ls cs) = option_map to_clight_ls (select_switch_case_list n cs)).
  { induction cs as [|[[c|] b] tl IH]; simpl; [reflexivity | | exact IH].
    destruct (Coqlib.zeq c n) as [->|Hne]; [rewrite Z.eqb_refl; reflexivity | destruct (Z.eqb c n) eqn:E; [apply Z.eqb_eq in E; contradiction | exact IH]]. }
  rewrite Hc; destruct (select_switch_case_list n cs); [reflexivity|].
  clear Hc; induction cs as [|[[c|] b] tl IH]; simpl; try reflexivity; exact IH. Qed.
Lemma to_clight_stmt_seq_of_cases : forall cs, to_clight_stmt (seq_of_cases cs) = Clight.seq_of_labeled_statement (to_clight_ls cs).
Proof. induction cs as [|[k b] tl IH]; simpl; [reflexivity | f_equal; exact IH]. Qed.
Lemma lower_cases_fn_mono : forall cfg mem_vars np cp cs ps st0 st1,
  lower_cases_fn cfg mem_vars np cp cs ps st0 = VOk st1 -> ls_extends st0 st1.
Proof. intros cfg mem_vars np cp cs; induction cs as [|[k b] ctl IH]; intros ps st0 st1 H; destruct ps as [|cpc ptl]; try discriminate.
  - inversion H; subst; apply ls_extends_refl.
  - cbn [lower_cases_fn] in H; destruct (lower_stmt _ _ _ _ _ _ b st0) as [st'|] eqn:Eb; [|discriminate]; cbn [vbind] in H;
      eapply ls_extends_trans; [eapply lower_stmt_mono; exact Eb | eapply IH; exact H]. Qed.
Lemma lower_cases_fn_switch_eq : forall cfg mem_vars np cp cs ps st0,
  (fix lower_cases (cs0 : list (option Z * clight_stmt)) (ps0 : list Z) (cur_st : lower_state) : validation_result lower_state :=
     match cs0, ps0 with
     | nil, nil => VOk cur_st
     | (_, body) :: ctl, cpc :: ptl =>
         let fall_pc := match ptl with npc :: _ => npc | nil => np end in
         vbind (lower_stmt cfg mem_vars cpc fall_pc (Some np) cp body cur_st) (fun st' => lower_cases ctl ptl st')
     | _, _ => VErr (ControlFlowMismatch 604)
     end) cs ps st0 = lower_cases_fn cfg mem_vars np cp cs ps st0.
Proof. intros cfg mem_vars np cp cs; induction cs as [|[? b] tl IH]; intros [|p ptl] stx; simpl; try reflexivity;
    destruct (lower_stmt _ _ _ _ _ _ b stx); [apply IH | reflexivity]. Qed.
Lemma select_switch_suffix : forall cfg mem_vars np cp k cs pcs ts dp st_a st_b,
  length cs = length pcs -> build_switch_targets cs pcs np = (ts, dp) ->
  lower_cases_fn cfg mem_vars np cp cs pcs st_a = VOk st_b ->
  exists ps' st_a' st_b',
    select_switch_target k ts dp = switch_suffix_pc ps' np /\
    lower_cases_fn cfg mem_vars np cp (select_switch_list k cs) ps' st_a' = VOk st_b' /\
    ls_next_tmp st_a <= ls_next_tmp st_a' /\ ls_extends st_b' st_b /\ max_id_cases (select_switch_list k cs) <= max_id_cases cs.
Proof. intros cfg mem_vars np cp k cs.
  assert (Hindep : forall cs0 pcs0 ts0 dp0 d1 d2 cs', length cs0 = length pcs0 -> build_switch_targets cs0 pcs0 np = (ts0, dp0) ->
            select_switch_case_list k cs0 = Some cs' -> select_switch_target k ts0 d1 = select_switch_target k ts0 d2).
  { induction cs0 as [|[[c|] b] ctl IH]; intros pcs0 ts0 dp0 d1 d2 cs' Hlen Hb Hsel; destruct pcs0 as [|cpc ptl]; simpl in *; try discriminate;
      destruct (build_switch_targets ctl ptl np) as [ts' dp'] eqn:Eb; inversion Hb; subst; simpl;
      [destruct (Z.eqb c k); [reflexivity | eapply IH; [| exact Eb | exact Hsel]; lia] | eapply IH; [| exact Eb | exact Hsel]; lia]. }
  assert (Hmiss : forall cs1 ps1 ts0 dp0 d0, length cs1 = length ps1 -> select_switch_case_list k cs1 = None ->
            build_switch_targets cs1 ps1 np = (ts0, dp0) -> select_switch_target k ts0 d0 = d0).
  { induction cs1 as [|[[c0|] b0] tl0 IH0]; intros ps1 ts0 dp0 d0 Hlen' Hsel0 Eb0; destruct ps1 as [|p0 ptl0]; simpl in *; try discriminate;
      [inversion Eb0; reflexivity | destruct (Z.eqb c0 k) eqn:Ec0; [discriminate|]; destruct (build_switch_targets tl0 ptl0 np) as [? ?] eqn:Eb'; inversion Eb0; subst; simpl; rewrite Ec0; eapply IH0; [| exact Hsel0 | exact Eb']; lia
      | destruct (build_switch_targets tl0 ptl0 np) as [? ?] eqn:Eb'; inversion Eb0; subst; eapply IH0; [| exact Hsel0 | exact Eb']; lia]. }
  assert (Hcase : forall cs0 pcs ts dp st_a st_b cs', length cs0 = length pcs -> build_switch_targets cs0 pcs np = (ts, dp) ->
    lower_cases_fn cfg mem_vars np cp cs0 pcs st_a = VOk st_b -> select_switch_case_list k cs0 = Some cs' ->
    exists ps' st_a' st_b', select_switch_target k ts dp = switch_suffix_pc ps' np /\ lower_cases_fn cfg mem_vars np cp cs' ps' st_a' = VOk st_b' /\
      ls_next_tmp st_a <= ls_next_tmp st_a' /\ ls_extends st_b' st_b /\ max_id_cases cs' <= max_id_cases cs0).
  { induction cs0 as [|[[c|] b] ctl IH]; intros pcs ts dp st_a st_b cs' Hlen Hb Hlo Hsel; destruct pcs as [|cpc ptl]; simpl in *; try discriminate.
    - destruct (build_switch_targets ctl ptl np) as [ts' dp'] eqn:Eb; inversion Hb; subst.
      destruct (Z.eqb c k) eqn:Ec; [inversion Hsel; subst; exists (cpc :: ptl), st_a, st_b; simpl; rewrite Ec; split5; [reflexivity | exact Hlo | lia | apply ls_extends_refl | lia]|].
      destruct (lower_stmt cfg mem_vars cpc (switch_suffix_pc ptl np) (Some np) cp b st_a) as [st1|] eqn:El; [|discriminate]; cbn [vbind] in Hlo.
      pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ El) as [_ [Hnt _]]; destruct (IH ptl _ _ st1 st_b cs' ltac:(lia) Eb Hlo Hsel) as [ps' [sa [sb [Ht [Hl [Hnt' [Hext Hmax]]]]]]].
      exists ps', sa, sb; simpl; rewrite Ec; split5; [exact Ht | exact Hl | lia | exact Hext | lia].
    - destruct (build_switch_targets ctl ptl np) as [ts' dp'] eqn:Eb; inversion Hb; subst ts dp.
      destruct (lower_stmt cfg mem_vars cpc (switch_suffix_pc ptl np) (Some np) cp b st_a) as [st1|] eqn:El; [|discriminate]; cbn [vbind] in Hlo.
      pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ El) as [_ [Hnt _]]; destruct (IH ptl _ _ st1 st_b cs' ltac:(lia) Eb Hlo Hsel) as [ps' [sa [sb [Ht [Hl [Hnt' [Hext Hmax]]]]]]].
      exists ps', sa, sb; split5; [erewrite Hindep; [exact Ht | | exact Eb | exact Hsel]; lia | exact Hl | lia | exact Hext | lia]. }
  assert (Hdef : forall cs0 pcs ts dp st_a st_b, length cs0 = length pcs -> build_switch_targets cs0 pcs np = (ts, dp) ->
    lower_cases_fn cfg mem_vars np cp cs0 pcs st_a = VOk st_b -> select_switch_case_list k cs0 = None ->
    exists ps' st_a' st_b', select_switch_target k ts dp = switch_suffix_pc ps' np /\ lower_cases_fn cfg mem_vars np cp (select_switch_default_list cs0) ps' st_a' = VOk st_b' /\
      ls_next_tmp st_a <= ls_next_tmp st_a' /\ ls_extends st_b' st_b /\ max_id_cases (select_switch_default_list cs0) <= max_id_cases cs0).
  { induction cs0 as [|[[c|] b] ctl IH]; intros pcs ts dp st_a st_b Hlen Hb Hlo Hsel; destruct pcs as [|cpc ptl]; simpl in *; try discriminate.
    - inversion Hb; subst; inversion Hlo; subst; exists nil, st_b, st_b; split5; [reflexivity | reflexivity | lia | apply ls_extends_refl | lia].
    - destruct (Z.eqb c k) eqn:Ec; [discriminate|]; destruct (build_switch_targets ctl ptl np) as [ts' dp'] eqn:Eb; inversion Hb; subst.
      destruct (lower_stmt cfg mem_vars cpc (switch_suffix_pc ptl np) (Some np) cp b st_a) as [st1|] eqn:El; [|discriminate]; cbn [vbind] in Hlo.
      pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ El) as [_ [Hnt _]]; destruct (IH ptl _ _ st1 st_b ltac:(lia) Eb Hlo Hsel) as [ps' [sa [sb [Ht [Hl [Hnt' [Hext Hmax]]]]]]].
      exists ps', sa, sb; simpl; rewrite Ec; split5; [exact Ht | exact Hl | lia | exact Hext | lia].
    - destruct (build_switch_targets ctl ptl np) as [ts' dp'] eqn:Eb; inversion Hb; subst ts dp.
      exists (cpc :: ptl), st_a, st_b; split5; [eapply Hmiss; [| exact Hsel | exact Eb]; lia | exact Hlo | lia | apply ls_extends_refl | lia]. }
  intros pcs ts dp st_a st_b Hlen Hb Hlo; unfold select_switch_list; destruct (select_switch_case_list k cs) as [cs'|] eqn:E; [eapply Hcase; eassumption | eapply Hdef; eassumption]. Qed.

(* ========================================================================= *)
(* 4a. Statement lowering simulation (general defined-load semantics)        *)
(* ========================================================================= *)

Lemma lower_expr_sound_cfg : forall S fe ge e f cfg mem_vars max_id ex st0 ke loads st1 sp st_em ap st_em' le_cl le_cfg m_cl m_cfg v,
  cfg_func_pure f -> machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
  max_id_expr ex <= max_id -> 2 * max_id + 2 <= ls_next_tmp st0 -> lower_env_rel ge e mem_vars max_id le_cl le_cfg m_cl ->
  mem_equiv_addr S m_cl m_cfg -> no_scalar_ptr_env S le_cfg -> no_scalar_ptr_mem S m_cl -> expr_loads_defined ge e le_cl m_cl mem_vars ex ->
  lower_expr cfg mem_vars ex st0 = VOk (ke, loads, st1) -> emit_loads sp loads st_em = (ap, st_em') ->
  cfg_nodes_subset (ls_nodes st_em') (cg_nodes f) -> Clight.eval_expr ge e le_cl m_cl (to_clight_expr ex) v ->
  exists le_cfg' m_cfg',
    cfg_reachable fe ge e f (sp, le_cfg, m_cfg) (ap, le_cfg', m_cfg') /\ cfg_env_agree_below (ls_next_tmp st0) le_cfg le_cfg' /\
    lower_env_rel ge e mem_vars max_id le_cl le_cfg' m_cl /\ mem_equiv_addr S m_cl m_cfg' /\ no_scalar_ptr_env S le_cfg' /\
    no_scalar_ptr_mem S m_cl /\ cfg_expr_pure (ls_next_tmp st1) ke /\ Clight.eval_expr ge e le_cfg' m_cfg' (to_clight_expr ke) v /\ no_scalar_ptr_val S v.
Proof. intros S fe ge e f cfg mem_vars max_id ex st0 ke loads st1 sp st_em ap st_em' le_cl le_cfg m_cl m_cfg v Hfp Hmd Hce Hmax Hnt Hrel Heq Hle Hmem Hdef Hlo Hem Hsub Hev.
  destruct (lower_expr_sound fe ge e f cfg mem_vars max_id ex st0 ke loads st1 sp st_em ap st_em' le_cl le_cfg m_cl v Hmd Hce Hmax Hnt Hrel Hdef Hlo Hem Hsub Hev) as [le_cfg' [Hr [Hag [Hrel' [Hpure Hev_cl]]]]].
  destruct (cfg_reachable_mem_equiv S fe ge e f sp le_cfg m_cl m_cfg ap le_cfg' m_cl Hfp Heq Hle Hmem Hr) as [m_cfg' [Hr' [Heq' [Hle' Hmem']]]].
  destruct (cfg_expr_pure_eval_mem_equiv S ge e le_cfg' m_cl m_cfg' _ _ _ Hpure Heq' Hle' Hev_cl) as [Hev_cfg Hv].
  exists le_cfg', m_cfg'; split5; [exact Hr' | exact Hag | exact Hrel' | exact Heq' | split5; [exact Hle' | exact Hmem' | exact Hpure | exact Hev_cfg | exact Hv]]. Qed.
Lemma lower_lval_addr_sound_cfg : forall S fe ge e f cfg mem_vars max_id lv st0 ae ty loads st1 sp st_em ap st_em' le_cl le_cfg m_cl m_cfg b ofs bf,
  cfg_func_pure f -> machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
  max_id_expr lv <= max_id -> 2 * max_id + 2 <= ls_next_tmp st0 -> lower_env_rel ge e mem_vars max_id le_cl le_cfg m_cl ->
  mem_equiv_addr S m_cl m_cfg -> no_scalar_ptr_env S le_cfg -> no_scalar_ptr_mem S m_cl -> lval_loads_defined ge e le_cl m_cl mem_vars lv ->
  lower_lval_addr cfg mem_vars lv st0 = VOk (ae, ty, loads, st1) -> emit_loads sp loads st_em = (ap, st_em') ->
  cfg_nodes_subset (ls_nodes st_em') (cg_nodes f) -> Clight.eval_lvalue ge e le_cl m_cl (to_clight_expr lv) b ofs bf ->
  bf = Ctypes.Full /\
  exists le_cfg' m_cfg',
    cfg_reachable fe ge e f (sp, le_cfg, m_cfg) (ap, le_cfg', m_cfg') /\ cfg_env_agree_below (ls_next_tmp st0) le_cfg le_cfg' /\
    lower_env_rel ge e mem_vars max_id le_cl le_cfg' m_cl /\ mem_equiv_addr S m_cl m_cfg' /\ no_scalar_ptr_env S le_cfg' /\
    no_scalar_ptr_mem S m_cl /\ cfg_expr_pure (ls_next_tmp st1) ae /\ Clight.eval_expr ge e le_cfg' m_cfg' (to_clight_expr ae) (Vptr b ofs) /\ ~ S b.
Proof. intros S fe ge e f cfg mem_vars max_id lv st0 ae ty loads st1 sp st_em ap st_em' le_cl le_cfg m_cl m_cfg b ofs bf Hfp Hmd Hce Hmax Hnt Hrel Heq Hle Hmem Hdef Hlo Hem Hsub Hlv.
  destruct (lower_lval_addr_sound fe ge e f cfg mem_vars max_id lv st0 ae ty loads st1 sp st_em ap st_em' le_cl le_cfg m_cl b ofs bf Hmd Hce Hmax Hnt Hrel Hdef Hlo Hem Hsub Hlv) as [Hbf [le_cfg' [Hr [Hag [Hrel' [Hpure Hev_cl]]]]]].
  destruct (cfg_reachable_mem_equiv S fe ge e f sp le_cfg m_cl m_cfg ap le_cfg' m_cl Hfp Heq Hle Hmem Hr) as [m_cfg' [Hr' [Heq' [Hle' Hmem']]]].
  destruct (cfg_expr_pure_eval_mem_equiv S ge e le_cfg' m_cl m_cfg' _ _ _ Hpure Heq' Hle' Hev_cl) as [Hev_cfg Hv].
  split; [exact Hbf | exists le_cfg', m_cfg'; split5; [exact Hr' | exact Hag | exact Hrel' | exact Heq' | split5; [exact Hle' | exact Hmem' | exact Hpure | exact Hev_cfg | exact (Hv b ofs eq_refl)]]]. Qed.
Definition outcome_reaches (f : cfg_func) (ge : Clight.genv) (e : Clight.env) (next_pc : Z) (break_pc cont_pc : option Z)
  (out : ClightBigstep.outcome) (pc : Z) (le_cfg : Clight.temp_env) (m_cfg : mem) : Prop :=
  match out with
  | ClightBigstep.Out_normal => pc = next_pc | ClightBigstep.Out_break => break_pc = Some pc | ClightBigstep.Out_continue => cont_pc = Some pc
  | ClightBigstep.Out_return None => In (mk_cfg_node pc CIReturnVoid) (cg_nodes f)
  | ClightBigstep.Out_return (Some (v_ret, ret_ty)) =>
      exists ke, In (mk_cfg_node pc (CIReturn ke)) (cg_nodes f) /\ Clight.eval_expr ge e le_cfg m_cfg (to_clight_expr ke) v_ret /\
        (forall dst_ty v_cast, is_agg_btype dst_ty = false -> Cop.sem_cast v_ret ret_ty (to_ctype dst_ty) m_cfg = Some v_cast ->
           Cop.sem_cast v_ret (to_ctype (clight_typeof ke)) (to_ctype dst_ty) m_cfg = Some v_cast)
  end.
Definition clight_fn_entry : Type := Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop.
Inductive exec_stmt_loads_defined (fe : clight_fn_entry) (ge : Clight.genv) (e : Clight.env) (mem_vars : list Z)
  : Clight.temp_env -> mem -> clight_stmt -> Events.trace -> Clight.temp_env -> mem -> ClightBigstep.outcome -> Prop :=
| esld_skip : forall le m, exec_stmt_loads_defined fe ge e mem_vars le m KSSkip Events.E0 le m ClightBigstep.Out_normal
| esld_assign : forall le m lv rhs loc ofs bf v2 v m',
    lval_loads_defined ge e le m mem_vars lv -> expr_loads_defined ge e le m mem_vars rhs ->
    Clight.eval_lvalue ge e le m (to_clight_expr lv) loc ofs bf -> Clight.eval_expr ge e le m (to_clight_expr rhs) v2 ->
    Cop.sem_cast v2 (to_ctype (clight_typeof rhs)) (to_ctype (clight_typeof lv)) m = Some v ->
    Clight.assign_loc ge (to_ctype (clight_typeof lv)) m loc ofs bf v m' ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSAssign lv rhs) Events.E0 le m' ClightBigstep.Out_normal
| esld_set : forall le m tid rhs v,
    expr_loads_defined ge e le m mem_vars rhs -> Clight.eval_expr ge e le m (to_clight_expr rhs) v ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSSet tid rhs) Events.E0 (Maps.PTree.set (pos_of_z tid) v le) m ClightBigstep.Out_normal
| esld_seq_1 : forall le m s1 s2 t1 le1 m1 t2 le2 m2 out,
    exec_stmt_loads_defined fe ge e mem_vars le m s1 t1 le1 m1 ClightBigstep.Out_normal ->
    exec_stmt_loads_defined fe ge e mem_vars le1 m1 s2 t2 le2 m2 out ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSSeq s1 s2) (Events.Eapp t1 t2) le2 m2 out
| esld_seq_2 : forall le m s1 s2 t1 le1 m1 out,
    exec_stmt_loads_defined fe ge e mem_vars le m s1 t1 le1 m1 out -> out <> ClightBigstep.Out_normal ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSSeq s1 s2) t1 le1 m1 out
| esld_ifthenelse : forall le m cond s1 s2 v1 b t le' m' out,
    expr_loads_defined ge e le m mem_vars cond -> Clight.eval_expr ge e le m (to_clight_expr cond) v1 ->
    Cop.bool_val v1 (to_ctype (clight_typeof cond)) m = Some b ->
    exec_stmt_loads_defined fe ge e mem_vars le m (if b then s1 else s2) t le' m' out ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSIf cond s1 s2) t le' m' out
| esld_loop_stop_1 : forall le m s1 s2 t le' m' out' out,
    exec_stmt_loads_defined fe ge e mem_vars le m s1 t le' m' out' -> ClightBigstep.out_break_or_return out' out ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSLoop s1 s2) t le' m' out
| esld_loop_stop_2 : forall le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out,
    exec_stmt_loads_defined fe ge e mem_vars le m s1 t1 le1 m1 out1 -> ClightBigstep.out_normal_or_continue out1 ->
    exec_stmt_loads_defined fe ge e mem_vars le1 m1 s2 t2 le2 m2 out2 -> ClightBigstep.out_break_or_return out2 out ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSLoop s1 s2) (Events.Eapp t1 t2) le2 m2 out
| esld_loop_loop : forall le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out3,
    exec_stmt_loads_defined fe ge e mem_vars le m s1 t1 le1 m1 out1 -> ClightBigstep.out_normal_or_continue out1 ->
    exec_stmt_loads_defined fe ge e mem_vars le1 m1 s2 t2 le2 m2 ClightBigstep.Out_normal ->
    exec_stmt_loads_defined fe ge e mem_vars le2 m2 (KSLoop s1 s2) t3 le3 m3 out3 ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSLoop s1 s2) (Events.Eapp t1 (Events.Eapp t2 t3)) le3 m3 out3
| esld_break : forall le m, exec_stmt_loads_defined fe ge e mem_vars le m KSBreak Events.E0 le m ClightBigstep.Out_break
| esld_continue : forall le m, exec_stmt_loads_defined fe ge e mem_vars le m KSContinue Events.E0 le m ClightBigstep.Out_continue
| esld_return_none : forall le m, exec_stmt_loads_defined fe ge e mem_vars le m (KSReturn None) Events.E0 le m (ClightBigstep.Out_return None)
| esld_return_some : forall le m a v,
    expr_loads_defined ge e le m mem_vars a -> Clight.eval_expr ge e le m (to_clight_expr a) v ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSReturn (Some a)) Events.E0 le m (ClightBigstep.Out_return (Some (v, to_ctype (clight_typeof a))))
| esld_switch : forall le m a cases v n t le' m' out,
    expr_loads_defined ge e le m mem_vars a -> Clight.eval_expr ge e le m (to_clight_expr a) v ->
    Cop.sem_switch_arg v (to_ctype (clight_typeof a)) = Some n ->
    exec_cases_loads_defined fe ge e mem_vars le m (select_switch_list n cases) t le' m' out ->
    exec_stmt_loads_defined fe ge e mem_vars le m (KSSwitch a cases) t le' m' (ClightBigstep.outcome_switch out)
with exec_cases_loads_defined (fe : clight_fn_entry) (ge : Clight.genv) (e : Clight.env) (mem_vars : list Z)
  : Clight.temp_env -> mem -> list (option Z * clight_stmt) -> Events.trace -> Clight.temp_env -> mem -> ClightBigstep.outcome -> Prop :=
| ecld_nil : forall le m, exec_cases_loads_defined fe ge e mem_vars le m nil Events.E0 le m ClightBigstep.Out_normal
| ecld_cons_1 : forall le m k b tl t1 le1 m1 t2 le2 m2 out,
    exec_stmt_loads_defined fe ge e mem_vars le m b t1 le1 m1 ClightBigstep.Out_normal ->
    exec_cases_loads_defined fe ge e mem_vars le1 m1 tl t2 le2 m2 out ->
    exec_cases_loads_defined fe ge e mem_vars le m ((k, b) :: tl) (Events.Eapp t1 t2) le2 m2 out
| ecld_cons_2 : forall le m k b tl t1 le1 m1 out,
    exec_stmt_loads_defined fe ge e mem_vars le m b t1 le1 m1 out -> out <> ClightBigstep.Out_normal ->
    exec_cases_loads_defined fe ge e mem_vars le m ((k, b) :: tl) t1 le1 m1 out.
Scheme exec_stmt_loads_defined_mut := Induction for exec_stmt_loads_defined Sort Prop
with exec_cases_loads_defined_mut := Induction for exec_cases_loads_defined Sort Prop.
Combined Scheme exec_stmt_loads_defined_comb from exec_stmt_loads_defined_mut, exec_cases_loads_defined_mut.
Lemma exec_stmt_loads_defined_to_clight : forall fe ge e mem_vars,
  (forall le m s t le' m' out,
     exec_stmt_loads_defined fe ge e mem_vars le m s t le' m' out ->
     ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) t le' m' out) /\
  (forall le m cs t le' m' out,
     exec_cases_loads_defined fe ge e mem_vars le m cs t le' m' out ->
     ClightBigstep.exec_stmt fe ge e le m (Clight.seq_of_labeled_statement (to_clight_ls cs)) t le' m' out).
Proof. intros fe ge e mem_vars; apply exec_stmt_loads_defined_comb; intros; cbn [to_clight_stmt to_clight_ls Clight.seq_of_labeled_statement];
    try (rewrite <- !to_clight_expr_typeof in *);
    first [ apply ClightBigstep.exec_Sskip | apply ClightBigstep.exec_Sbreak | apply ClightBigstep.exec_Scontinue
          | apply ClightBigstep.exec_Sreturn_none | eapply ClightBigstep.exec_Sreturn_some; eassumption
          | eapply ClightBigstep.exec_Sassign; eassumption | eapply ClightBigstep.exec_Sset; eassumption
          | eapply ClightBigstep.exec_Sseq_1; eassumption | eapply ClightBigstep.exec_Sseq_2; eassumption
          | eapply ClightBigstep.exec_Sifthenelse; [eassumption | eassumption | destruct b; assumption]
          | eapply ClightBigstep.exec_Sloop_stop1; eassumption | eapply ClightBigstep.exec_Sloop_stop2; eassumption
          | eapply ClightBigstep.exec_Sloop_loop; eassumption
          | eapply ClightBigstep.exec_Sswitch; [eassumption | eassumption | rewrite to_clight_ls_select_switch; assumption] ]. Qed.
Definition effective_entry_pc (s : clight_stmt) (entry_pc : Z) (st0 : lower_state) : Z :=
  match s with KSLoop _ _ => ls_next_pc st0 | _ => entry_pc end.
Lemma step_to_effective_entry : forall fe ge e f cfg mem_vars entry_pc next_pc bp cp s st0 st1 le_cfg m_cfg,
  lower_stmt cfg mem_vars entry_pc next_pc bp cp s st0 = VOk st1 ->
  cfg_nodes_subset (ls_nodes st1) (cg_nodes f) ->
  cfg_reachable fe ge e f (entry_pc, le_cfg, m_cfg) (effective_entry_pc s entry_pc st0, le_cfg, m_cfg).
Proof. intros fe ge e f cfg mem_vars ep np bp cp s st0 st1 le_cfg m_cfg Hlo Hsub.
  destruct s; simpl; try apply CReach_refl.
  cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [hdr st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst hdr st_a; clear Ea.
  assert (Hext : ls_extends (emit_node ep (CISkip (ls_next_pc st0)) (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0))) st1).
  { destruct (is_skip_stmt s2); [eapply lower_stmt_mono; exact Hlo|].
    destruct (alloc_pc _) as [inc st_b] eqn:Eb; unfold alloc_pc in Eb; inversion Eb; subst inc st_b; clear Eb.
    destruct (lower_stmt cfg mem_vars (ls_next_pc st0) _ _ _ s1 _) as [st4|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
    eapply ls_extends_trans; [| eapply ls_extends_trans; [eapply lower_stmt_mono; exact E1 | eapply lower_stmt_mono; exact Hlo]].
    split3; simpl; [lia | lia | intros nd Hin; exact Hin]. }
  eapply CReach_step; [apply CReach_refl | eapply CStep_skip; apply Hsub; apply (proj2 (proj2 Hext)); left; reflexivity]. Qed.
Definition stmt_sim_post (fe : clight_fn_entry) (ge : Clight.genv) (e : Clight.env) (f : cfg_func) (mem_vars : list Z) (max_id start_pc next_pc : Z) (bp cp : option Z)
  (le_cfg : Clight.temp_env) (m_cfg : mem) (le' : Clight.temp_env) (m' : mem) (out : ClightBigstep.outcome) : Prop :=
  let S := is_scalar_local_block e mem_vars max_id in
  exists pc_end le_cfg' m_cfg',
    cfg_reachable fe ge e f (start_pc, le_cfg, m_cfg) (pc_end, le_cfg', m_cfg') /\ outcome_reaches f ge e next_pc bp cp out pc_end le_cfg' m_cfg' /\
    lower_env_rel ge e mem_vars max_id le' le_cfg' m' /\ mem_equiv_addr S m' m_cfg' /\ no_scalar_ptr_env S le_cfg' /\ no_scalar_ptr_mem S m'.
Lemma lower_stmt_exec_sound_eff : forall fe ge e mem_vars,
  (forall le m s t le' m' out, exec_stmt_loads_defined fe ge e mem_vars le m s t le' m' out ->
     forall f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg,
       cfg_func_pure f -> machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
       env_blocks_disjoint ge e -> max_id_stmt s <= max_id -> 2 * max_id + 2 <= ls_next_tmp st0 ->
       lower_env_rel ge e mem_vars max_id le le_cfg m -> mem_equiv_addr (is_scalar_local_block e mem_vars max_id) m m_cfg ->
       no_scalar_ptr_env (is_scalar_local_block e mem_vars max_id) le_cfg -> no_scalar_ptr_mem (is_scalar_local_block e mem_vars max_id) m ->
       lower_stmt cfg mem_vars ep np bp cp s st0 = VOk st1 -> cfg_nodes_subset (ls_nodes st1) (cg_nodes f) ->
       stmt_sim_post fe ge e f mem_vars max_id (effective_entry_pc s ep st0) np bp cp le_cfg m_cfg le' m' out) /\
  (forall le m cs t le' m' out, exec_cases_loads_defined fe ge e mem_vars le m cs t le' m' out ->
     forall f cfg max_id np cp ps st0 st1 le_cfg m_cfg,
       cfg_func_pure f -> machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
       env_blocks_disjoint ge e -> max_id_cases cs <= max_id -> 2 * max_id + 2 <= ls_next_tmp st0 ->
       lower_env_rel ge e mem_vars max_id le le_cfg m -> mem_equiv_addr (is_scalar_local_block e mem_vars max_id) m m_cfg ->
       no_scalar_ptr_env (is_scalar_local_block e mem_vars max_id) le_cfg -> no_scalar_ptr_mem (is_scalar_local_block e mem_vars max_id) m ->
       lower_cases_fn cfg mem_vars np cp cs ps st0 = VOk st1 -> cfg_nodes_subset (ls_nodes st1) (cg_nodes f) ->
       stmt_sim_post fe ge e f mem_vars max_id (switch_suffix_pc ps np) np (Some np) cp le_cfg m_cfg le' m' out).
Proof. intros fe ge e mem_vars; apply exec_stmt_loads_defined_comb.
  - intros le m f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub; cbn [lower_stmt] in Hlo; inversion Hlo; subst.
    exists np, le_cfg, m_cfg; split; [eapply CReach_step; [apply CReach_refl | eapply CStep_skip; apply Hsub; left; reflexivity] | split5; [reflexivity | exact Hrel | exact Heq | exact Hle | exact Hmem]].
  - intros le m lv rhs loc ofs bf v2 v m' Hld_lv Hld_rhs Hlv Hev Hsc Hal f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    set (S := is_scalar_local_block e mem_vars max_id) in *; cbn [max_id_stmt] in Hmax; cbn [lower_stmt] in Hlo.
    assert (Hmem_br : lower_mem_store cfg mem_vars ep np lv rhs st0 = VOk st1 -> stmt_sim_post fe ge e f mem_vars max_id ep np bp cp le_cfg m_cfg le m' ClightBigstep.Out_normal).
    { intro Hms; unfold lower_mem_store in Hms.
      destruct (lower_lval_addr cfg mem_vars lv st0) as [[[[ae ty] loads1] st_a]|] eqn:Elv; [|discriminate]; cbn [vbind] in Hms.
      destruct (is_supported_mem_btype ty) eqn:Hsup; [|discriminate]; destruct (lower_expr cfg mem_vars rhs st_a) as [[[kr loads2] st_b]|] eqn:Erhs; [|discriminate]; cbn [vbind] in Hms.
      destruct (emit_loads ep (loads1 ++ loads2) st_b) as [after_pc st_em] eqn:Hem; injection Hms as <-; rewrite emit_loads_app in Hem; destruct (emit_loads ep loads1 st_b) as [mid_pc st_m] eqn:Em1; rename Hem into Em2.
      pose proof (lower_lval_addr_mono _ _ _ _ _ _ _ _ Elv) as [_ [Hnt_a _]]; pose proof (emit_loads_mono _ _ _ _ _ Em2) as [_ [_ Hn2]].
      assert (Hsub_m : cfg_nodes_subset (ls_nodes st_m) (cg_nodes f)) by (intros nd Hin; apply Hsub; right; apply Hn2, Hin).
      assert (Hsub_em : cfg_nodes_subset (ls_nodes st_em) (cg_nodes f)) by (intros nd Hin; apply Hsub; right; exact Hin).
      pose proof (proj1 (lower_lval_addr_typeof _ _ _ _ _ _ _ _ Elv)) as Hty_eq; subst ty.
      destruct (lower_lval_addr_sound_cfg S fe ge e f cfg mem_vars max_id lv st0 ae (clight_typeof lv) loads1 st_a ep st_b mid_pc st_m le le_cfg m m_cfg loc ofs bf Hfp Hmd Hce ltac:(lia) Hnt Hrel Heq Hle Hmem Hld_lv Elv Em1 Hsub_m Hlv) as [Hbf [le1 [m1 [Hr1 [_ [Hrel1 [Heq1 [Hle1 [Hmem1 [Hpa [Heva Hnsb]]]]]]]]]]].
      destruct (lower_expr_sound_cfg S fe ge e f cfg mem_vars max_id rhs st_a kr loads2 st_b mid_pc st_m after_pc st_em le le1 m m1 v2 Hfp Hmd Hce ltac:(lia) ltac:(lia) Hrel1 Heq1 Hle1 Hmem1 Hld_rhs Erhs Em2 Hsub_em Hev) as [le2 [m2 [Hr2 [Hag2 [Hrel2 [Heq2 [Hle2 [Hmem2 [_ [Hevk Hv2]]]]]]]]]].
      assert (Heva2 : Clight.eval_expr ge e le2 m2 (to_clight_expr ae) (Vptr loc ofs))
        by (destruct (cfg_expr_pure_eval_mem_equiv S ge e le1 m1 m2 _ _ _ Hpa (mem_equiv_addr_trans S m1 m m2 (mem_equiv_addr_sym S m m1 Heq1) Heq2) Hle1 Heva) as [Heva' _]; eapply cfg_expr_pure_eval_agree; [exact Hpa | exact Hag2 | exact Heva']).
      subst bf; pose proof (assign_loc_supported_store ge _ m loc ofs v m' Hsup Hal) as Hst_cl; destruct (sem_cast_mem_equiv_no_scalar S m m2 v2 _ _ v Heq2 Hv2 Hsc) as [Hsc2 Hv].
      assert (Hna : is_agg_btype (clight_typeof lv) = false) by (destruct (clight_typeof lv); simpl in *; try discriminate; reflexivity).
      pose proof (cast_for_assign_eval_sound ge e le2 m2 kr (clight_typeof lv) v2 v Hevk (sem_cast_lower_type _ _ _ _ _ _ _ _ _ _ _ Hna Erhs Hsc2)) as Hevc.
      destruct (mem_equiv_addr_store_outside S m m2 _ loc _ v m' Heq2 Hnsb Hst_cl) as [m2' [Hst2 Heq']].
      exists np, le2, m2'; split; [eapply CReach_step; [eapply cfg_reachable_trans; [exact Hr1 | exact Hr2] | eapply CStep_store; [apply Hsub; left; reflexivity | exact Heva2 | exact Hevc | exact Hst2]]
                                  | split5; [reflexivity | eapply lower_env_rel_store_outside; [exact Hnsb | exact Hst_cl | exact Hrel2] | exact Heq' | exact Hle2 | eapply mem_store_no_scalar_ptr; [exact Hmem2 | right; exact Hv | exact Hst_cl]]]. }
    destruct lv; try (apply Hmem_br; exact Hlo); destruct (is_mem_var mem_vars id) eqn:Hmv; cbn [negb] in Hlo; [apply Hmem_br; exact Hlo|].
    destruct (Z.gtb id 0 && is_supported_mem_btype ty) eqn:Ec; [|discriminate]; apply andb_true_iff in Ec; destruct Ec as [Hid Hsup]; apply Z.gtb_lt in Hid.
    destruct (lower_expr cfg mem_vars rhs st0) as [[[kr loads] st_a]|] eqn:Erhs; [|discriminate]; cbn [vbind] in Hlo; destruct (emit_loads ep loads st_a) as [after_pc st_em] eqn:Hem; injection Hlo as <-.
    assert (Hsub_em : cfg_nodes_subset (ls_nodes st_em) (cg_nodes f)) by (intros nd Hin; apply Hsub; right; exact Hin); cbn [max_id_expr clight_typeof] in *.
    inversion Hlv; subst; [| destruct Hrel as [_ [_ [_ [_ Hng]]]]; pose proof (Hng id ltac:(lia) Hmv ltac:(assumption)); congruence].
    assert (Hsloc : S loc) by (exists id, (to_ctype ty); split3; [lia | exact Hmv | assumption]).
    pose proof (assign_loc_supported_store ge ty m loc Ptrofs.zero v m' Hsup Hal) as Hst_cl; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hst_cl.
    destruct (lower_expr_sound_cfg S fe ge e f cfg mem_vars max_id rhs st0 kr loads st_a ep st_a after_pc st_em le le_cfg m m_cfg v2 Hfp Hmd Hce ltac:(lia) Hnt Hrel Heq Hle Hmem Hld_rhs Erhs Hem Hsub_em Hev) as [le1 [m1 [Hr1 [_ [Hrel1 [Heq1 [Hle1 [Hmem1 [_ [Hevk Hv2]]]]]]]]]].
    destruct (sem_cast_mem_equiv_no_scalar S m m1 v2 _ _ v Heq1 Hv2 Hsc) as [Hsc1 Hv]; assert (Hna : is_agg_btype ty = false) by (destruct ty; simpl in *; try discriminate; reflexivity).
    pose proof (cast_for_assign_eval_sound ge e le1 m1 kr ty v2 v Hevk (sem_cast_lower_type _ _ _ _ _ _ _ _ _ _ _ Hna Erhs Hsc1)) as Hevc.
    exists np, (Maps.PTree.set (pos_of_z (var_cfg_id id)) v le1), m1; split;
      [eapply CReach_step; [exact Hr1 | eapply CStep_set; [apply Hsub; left; reflexivity | constructor; exact Hevc]]
      | split5; [reflexivity | eapply lower_env_rel_assign_scalar with (b := loc); [exact Hed | lia | exact Hmv | exact Hsup | assumption | exact Hsc | exact Hst_cl | exact Hrel1]
                | eapply mem_equiv_addr_store_inside; [exact Heq1 | exact Hsloc | exact Hst_cl] | apply no_scalar_ptr_env_set; [exact Hle1 | exact Hv] | eapply mem_store_no_scalar_ptr; [exact Hmem1 | left; exact Hsloc | exact Hst_cl]]].
  - intros le m tid rhs v Hld_rhs Hev f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    set (S := is_scalar_local_block e mem_vars max_id) in *; cbn [max_id_stmt] in Hmax; cbn [lower_stmt] in Hlo; destruct (Z.gtb tid 0) eqn:Htid; [|discriminate]; apply Z.gtb_lt in Htid.
    destruct (lower_expr cfg mem_vars rhs st0) as [[[kr loads] st_a]|] eqn:Erhs; [|discriminate]; cbn [vbind] in Hlo; destruct (emit_loads ep loads st_a) as [after_pc st_em] eqn:Hem; injection Hlo as <-.
    assert (Hsub_em : cfg_nodes_subset (ls_nodes st_em) (cg_nodes f)) by (intros nd Hin; apply Hsub; right; exact Hin).
    destruct (lower_expr_sound_cfg S fe ge e f cfg mem_vars max_id rhs st0 kr loads st_a ep st_a after_pc st_em le le_cfg m m_cfg v Hfp Hmd Hce ltac:(lia) Hnt Hrel Heq Hle Hmem Hld_rhs Erhs Hem Hsub_em Hev) as [le1 [m1 [Hr1 [_ [Hrel1 [Heq1 [Hle1 [Hmem1 [_ [Hevk Hv]]]]]]]]]].
    exists np, (Maps.PTree.set (pos_of_z (tmp_cfg_id tid)) v le1), m1; split;
      [eapply CReach_step; [exact Hr1 | eapply CStep_set; [apply Hsub; left; reflexivity | constructor; exact Hevk]]
      | split5; [reflexivity | apply lower_env_rel_set_temp; [lia | exact Hrel1] | exact Heq1 | apply no_scalar_ptr_env_set; [exact Hle1 | exact Hv] | exact Hmem1]].
  - intros le m s1 s2 t1 le1 m1 t2 le2 m2 out H1 IH1 H2 IH2 f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    cbn [max_id_stmt] in Hmax; cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [mid st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst mid st_a; clear Ea.
    destruct (lower_stmt cfg mem_vars ep (ls_next_pc st0) bp cp s1 _) as [st_b|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt_b _]]; pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn2]].
    assert (Hsub1 : cfg_nodes_subset (ls_nodes st_b) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn2, Hin).
    destruct (IH1 f cfg max_id ep (ls_next_pc st0) bp cp (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0)) st_b le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) ltac:(cbn [ls_next_tmp]; lia) Hrel Heq Hle Hmem E1 Hsub1) as [pc1 [le_cfg1 [m_cfg1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]]; cbn [outcome_reaches] in Ho1; subst pc1.
    destruct (IH2 f cfg max_id (ls_next_pc st0) np bp cp st_b st1 le_cfg1 m_cfg1 Hfp Hmd Hce Hed ltac:(lia) ltac:(cbn [ls_next_tmp] in Hnt_b; lia) Hrel1 Heq1 Hle1 Hmem1 Hlo Hsub) as [pc2 [le_cfg2 [m_cfg2 [Hr2 [Ho2 [Hrel2 [Heq2 [Hle2 Hmem2]]]]]]]].
    exists pc2, le_cfg2, m_cfg2; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact E1 | exact Hsub1] | eapply cfg_reachable_trans; [exact Hr1 | eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Hlo | exact Hsub] | exact Hr2]]]
                                       | split5; [exact Ho2 | exact Hrel2 | exact Heq2 | exact Hle2 | exact Hmem2]].
  - intros le m s1 s2 t1 le1 m1 out H1 IH1 Hno f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    cbn [max_id_stmt] in Hmax; cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [mid st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst mid st_a; clear Ea.
    destruct (lower_stmt cfg mem_vars ep (ls_next_pc st0) bp cp s1 _) as [st_b|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo; pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn2]].
    assert (Hsub1 : cfg_nodes_subset (ls_nodes st_b) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn2, Hin).
    destruct (IH1 f cfg max_id ep (ls_next_pc st0) bp cp (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0)) st_b le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) ltac:(cbn [ls_next_tmp]; lia) Hrel Heq Hle Hmem E1 Hsub1) as [pc1 [le_cfg1 [m_cfg1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]].
    exists pc1, le_cfg1, m_cfg1; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact E1 | exact Hsub1] | exact Hr1] | split5; [destruct out; try congruence; exact Ho1 | exact Hrel1 | exact Heq1 | exact Hle1 | exact Hmem1]].
  - intros le m cond s1 s2 v1 b t le' m' out Hld_c Hev Hbv Hb IHb f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    set (S := is_scalar_local_block e mem_vars max_id) in *; cbn [max_id_stmt] in Hmax; cbn [lower_stmt] in Hlo.
    destruct (lower_expr cfg mem_vars cond st0) as [[[kc loads] st_a]|] eqn:Ec; [|discriminate]; cbn [vbind] in Hlo; destruct (emit_loads ep loads st_a) as [br_pc st_b] eqn:Hem.
    destruct (alloc_pc st_b) as [t_pc st_c] eqn:Ea1; unfold alloc_pc in Ea1; inversion Ea1; subst t_pc st_c; clear Ea1; destruct (alloc_pc _) as [f_pc st_d] eqn:Ea2; unfold alloc_pc in Ea2; inversion Ea2; subst f_pc st_d; clear Ea2.
    set (st_br := emit_branch br_pc kc (ls_next_pc st_b) (ls_next_pc st_b + 1) (mk_lower_state (ls_next_pc st_b + 1 + 1) (ls_next_tmp st_b) (ls_nodes st_b))) in *.
    destruct (lower_stmt cfg mem_vars (ls_next_pc st_b) np bp cp s1 st_br) as [st_t|] eqn:Et; [|discriminate]; cbn [vbind] in Hlo.
    pose proof (lower_expr_mono _ _ _ _ _ _ _ Ec) as [_ [Hnt_a _]]; pose proof (emit_loads_mono _ _ _ _ _ Hem) as [_ [Hnt_b _]].
    pose proof (emit_branch_mono br_pc kc (ls_next_pc st_b) (ls_next_pc st_b + 1) (mk_lower_state (ls_next_pc st_b + 1 + 1) (ls_next_tmp st_b) (ls_nodes st_b))) as [_ [Hnt_br Hn_br]].
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Et) as [_ [Hnt_t Hn_t]]; pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn_f]].
    assert (Hsub_t : cfg_nodes_subset (ls_nodes st_t) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn_f, Hin).
    assert (Hsub_br : cfg_nodes_subset (ls_nodes st_br) (cg_nodes f)) by (intros nd Hin; apply Hsub_t, Hn_t, Hin).
    assert (Hsub_b : cfg_nodes_subset (ls_nodes st_b) (cg_nodes f)) by (intros nd Hin; apply Hsub_br, Hn_br; exact Hin).
    destruct (lower_expr_sound_cfg S fe ge e f cfg mem_vars max_id cond st0 kc loads st_a ep st_a br_pc st_b le le_cfg m m_cfg v1 Hfp Hmd Hce ltac:(lia) Hnt Hrel Heq Hle Hmem Hld_c Ec Hem Hsub_b Hev) as [le1 [m1 [Hr1 [_ [Hrel1 [Heq1 [Hle1 [Hmem1 [_ [Hevk Hv1]]]]]]]]]].
    assert (Hbv1 : Cop.bool_val v1 (to_ctype (clight_typeof kc)) m1 = Some b) by (rewrite <- (bool_val_mem_equiv S m m1 v1 _ Heq1 Hv1); eapply bool_val_lower_type; [exact Ec | exact Hbv]).
    pose proof (emit_branch_step_sound fe ge e f br_pc kc (ls_next_pc st_b) (ls_next_pc st_b + 1) _ st_br le1 m1 v1 b eq_refl Hsub_br Hevk Hbv1) as Hstep_br.
    destruct b;
      [destruct (IHb f cfg max_id (ls_next_pc st_b) np bp cp st_br st_t le1 m1 Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st_br; cbn [ls_next_tmp] in Hnt_br; lia) Hrel1 Heq1 Hle1 Hmem1 Et Hsub_t) as [pc2 [le2 [m2 [Hr2 [Ho2 [Hrel2 [Heq2 [Hle2 Hmem2]]]]]]]];
       exists pc2, le2, m2; split; [eapply cfg_reachable_trans; [eapply CReach_step; [exact Hr1 | exact Hstep_br] | eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Et | exact Hsub_t] | exact Hr2]] | split5; [exact Ho2 | exact Hrel2 | exact Heq2 | exact Hle2 | exact Hmem2]]
      | destruct (IHb f cfg max_id (ls_next_pc st_b + 1) np bp cp st_t st1 le1 m1 Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st_br in Hnt_t; cbn [ls_next_tmp] in Hnt_br; lia) Hrel1 Heq1 Hle1 Hmem1 Hlo Hsub) as [pc2 [le2 [m2 [Hr2 [Ho2 [Hrel2 [Heq2 [Hle2 Hmem2]]]]]]]];
        exists pc2, le2, m2; split; [eapply cfg_reachable_trans; [eapply CReach_step; [exact Hr1 | exact Hstep_br] | eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Hlo | exact Hsub] | exact Hr2]] | split5; [exact Ho2 | exact Hrel2 | exact Heq2 | exact Hle2 | exact Hmem2]]].
  - intros le m s1 s2 t le' m' out' out H1 IH1 Hbr f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    cbn [max_id_stmt] in Hmax; cbn [effective_entry_pc]; cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [hdr st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst hdr st_a; clear Ea.
    set (st2 := emit_node ep (CISkip (ls_next_pc st0)) (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0))) in *; destruct (is_skip_stmt s2).
    + destruct (IH1 f cfg max_id (ls_next_pc st0) (ls_next_pc st0) (Some np) (Some (ls_next_pc st0)) st2 st1 le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st2; cbn [emit_node ls_next_tmp]; lia) Hrel Heq Hle Hmem Hlo Hsub) as [pc1 [le1 [m1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]].
      exists pc1, le1, m1; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Hlo | exact Hsub] | exact Hr1] | split5; [inversion Hbr; subst; simpl in *; [inversion Ho1; reflexivity | exact Ho1] | exact Hrel1 | exact Heq1 | exact Hle1 | exact Hmem1]].
    + destruct (alloc_pc st2) as [inc st_b] eqn:Eb; unfold alloc_pc in Eb; inversion Eb; subst inc st_b; clear Eb; set (st3 := mk_lower_state (ls_next_pc st0 + 1 + 1) (ls_next_tmp st0) (mk_cfg_node ep (CISkip (ls_next_pc st0)) :: ls_nodes st0)) in *.
      destruct (lower_stmt cfg mem_vars (ls_next_pc st0) (ls_next_pc st0 + 1) (Some np) (Some (ls_next_pc st0 + 1)) s1 st3) as [st4|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
      pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn2]]; assert (Hsub1 : cfg_nodes_subset (ls_nodes st4) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn2, Hin).
      destruct (IH1 f cfg max_id (ls_next_pc st0) (ls_next_pc st0 + 1) (Some np) (Some (ls_next_pc st0 + 1)) st3 st4 le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st3; cbn [ls_next_tmp]; lia) Hrel Heq Hle Hmem E1 Hsub1) as [pc1 [le1 [m1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]].
      exists pc1, le1, m1; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact E1 | exact Hsub1] | exact Hr1] | split5; [inversion Hbr; subst; simpl in *; [inversion Ho1; reflexivity | exact Ho1] | exact Hrel1 | exact Heq1 | exact Hle1 | exact Hmem1]].
  - intros le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out H1 IH1 Hout1 H2 IH2 Hbr f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    cbn [max_id_stmt] in Hmax; cbn [effective_entry_pc]; cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [hdr st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst hdr st_a; clear Ea.
    set (st2 := emit_node ep (CISkip (ls_next_pc st0)) (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0))) in *; destruct (is_skip_stmt s2) eqn:Esk; [apply is_skip_stmt_true in Esk; subst s2; inversion H2; subst; inversion Hbr|].
    destruct (alloc_pc st2) as [inc st_b] eqn:Eb; unfold alloc_pc in Eb; inversion Eb; subst inc st_b; clear Eb; set (st3 := mk_lower_state (ls_next_pc st0 + 1 + 1) (ls_next_tmp st0) (mk_cfg_node ep (CISkip (ls_next_pc st0)) :: ls_nodes st0)) in *.
    destruct (lower_stmt cfg mem_vars (ls_next_pc st0) (ls_next_pc st0 + 1) (Some np) (Some (ls_next_pc st0 + 1)) s1 st3) as [st4|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt4 _]]; pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn2]]; assert (Hsub1 : cfg_nodes_subset (ls_nodes st4) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn2, Hin).
    destruct (IH1 f cfg max_id (ls_next_pc st0) (ls_next_pc st0 + 1) (Some np) (Some (ls_next_pc st0 + 1)) st3 st4 le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st3; cbn [ls_next_tmp]; lia) Hrel Heq Hle Hmem E1 Hsub1) as [pc1 [le_cfg1 [m_cfg1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]].
    assert (Hpc1 : pc1 = ls_next_pc st0 + 1) by (inversion Hout1; subst; simpl in Ho1; [exact Ho1 | inversion Ho1; reflexivity]); subst pc1.
    destruct (IH2 f cfg max_id (ls_next_pc st0 + 1) (ls_next_pc st0) (Some np) (Some (ls_next_pc st0)) st4 st1 le_cfg1 m_cfg1 Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st3 in Hnt4; cbn [ls_next_tmp] in Hnt4; lia) Hrel1 Heq1 Hle1 Hmem1 Hlo Hsub) as [pc2 [le_cfg2 [m_cfg2 [Hr2 [Ho2 [Hrel2 [Heq2 [Hle2 Hmem2]]]]]]]].
    exists pc2, le_cfg2, m_cfg2; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact E1 | exact Hsub1] | eapply cfg_reachable_trans; [exact Hr1 | eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Hlo | exact Hsub] | exact Hr2]]]
                                       | split5; [inversion Hbr; subst; simpl in *; [inversion Ho2; reflexivity | exact Ho2] | exact Hrel2 | exact Heq2 | exact Hle2 | exact Hmem2]].
  - intros le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out3 H1 IH1 Hout1 H2 IH2 H3 IH3 f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    cbn [max_id_stmt] in Hmax; cbn [effective_entry_pc]; pose proof Hlo as Hlo_orig; cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [hdr st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst hdr st_a; clear Ea.
    set (st2 := emit_node ep (CISkip (ls_next_pc st0)) (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0))) in *; destruct (is_skip_stmt s2) eqn:Esk.
    + apply is_skip_stmt_true in Esk; subst s2; inversion H2; subst.
      destruct (IH1 f cfg max_id (ls_next_pc st0) (ls_next_pc st0) (Some np) (Some (ls_next_pc st0)) st2 st1 le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st2; cbn [emit_node ls_next_tmp]; lia) Hrel Heq Hle Hmem Hlo Hsub) as [pc1 [le_cfg1 [m_cfg1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]].
      assert (Hpc1 : pc1 = ls_next_pc st0) by (inversion Hout1; subst; simpl in Ho1; [exact Ho1 | inversion Ho1; reflexivity]); subst pc1.
      destruct (IH3 f cfg max_id ep np bp cp st0 st1 le_cfg1 m_cfg1 Hfp Hmd Hce Hed Hmax Hnt Hrel1 Heq1 Hle1 Hmem1 Hlo_orig Hsub) as [pc3 [le_cfg3 [m_cfg3 [Hr3 [Ho3 [Hrel3 [Heq3 [Hle3 Hmem3]]]]]]]]; cbn [effective_entry_pc] in Hr3.
      exists pc3, le_cfg3, m_cfg3; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Hlo | exact Hsub] | eapply cfg_reachable_trans; [exact Hr1 | exact Hr3]] | split5; [exact Ho3 | exact Hrel3 | exact Heq3 | exact Hle3 | exact Hmem3]].
    + destruct (alloc_pc st2) as [inc st_b] eqn:Eb; unfold alloc_pc in Eb; inversion Eb; subst inc st_b; clear Eb; set (st3 := mk_lower_state (ls_next_pc st0 + 1 + 1) (ls_next_tmp st0) (mk_cfg_node ep (CISkip (ls_next_pc st0)) :: ls_nodes st0)) in *.
      destruct (lower_stmt cfg mem_vars (ls_next_pc st0) (ls_next_pc st0 + 1) (Some np) (Some (ls_next_pc st0 + 1)) s1 st3) as [st4|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
      pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt4 _]]; pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn2]]; assert (Hsub1 : cfg_nodes_subset (ls_nodes st4) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn2, Hin).
      destruct (IH1 f cfg max_id (ls_next_pc st0) (ls_next_pc st0 + 1) (Some np) (Some (ls_next_pc st0 + 1)) st3 st4 le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st3; cbn [ls_next_tmp]; lia) Hrel Heq Hle Hmem E1 Hsub1) as [pc1 [le_cfg1 [m_cfg1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]].
      assert (Hpc1 : pc1 = ls_next_pc st0 + 1) by (inversion Hout1; subst; simpl in Ho1; [exact Ho1 | inversion Ho1; reflexivity]); subst pc1.
      destruct (IH2 f cfg max_id (ls_next_pc st0 + 1) (ls_next_pc st0) (Some np) (Some (ls_next_pc st0)) st4 st1 le_cfg1 m_cfg1 Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st3 in Hnt4; cbn [ls_next_tmp] in Hnt4; lia) Hrel1 Heq1 Hle1 Hmem1 Hlo Hsub) as [pc2 [le_cfg2 [m_cfg2 [Hr2 [Ho2 [Hrel2 [Heq2 [Hle2 Hmem2]]]]]]]]; cbn [outcome_reaches] in Ho2; subst pc2.
      destruct (IH3 f cfg max_id ep np bp cp st0 st1 le_cfg2 m_cfg2 Hfp Hmd Hce Hed Hmax Hnt Hrel2 Heq2 Hle2 Hmem2 Hlo_orig Hsub) as [pc3 [le_cfg3 [m_cfg3 [Hr3 [Ho3 [Hrel3 [Heq3 [Hle3 Hmem3]]]]]]]]; cbn [effective_entry_pc] in Hr3.
      exists pc3, le_cfg3, m_cfg3; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact E1 | exact Hsub1] | eapply cfg_reachable_trans; [exact Hr1 | eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Hlo | exact Hsub] | eapply cfg_reachable_trans; [exact Hr2 | exact Hr3]]]]
                                          | split5; [exact Ho3 | exact Hrel3 | exact Heq3 | exact Hle3 | exact Hmem3]].
  - intros le m f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub; cbn [lower_stmt] in Hlo; destruct bp as [bpc|]; [|discriminate]; injection Hlo as <-.
    exists bpc, le_cfg, m_cfg; split; [eapply CReach_step; [apply CReach_refl | eapply CStep_skip; apply Hsub; left; reflexivity] | split5; [reflexivity | exact Hrel | exact Heq | exact Hle | exact Hmem]].
  - intros le m f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub; cbn [lower_stmt] in Hlo; destruct cp as [cpc|]; [|discriminate]; injection Hlo as <-.
    exists cpc, le_cfg, m_cfg; split; [eapply CReach_step; [apply CReach_refl | eapply CStep_skip; apply Hsub; left; reflexivity] | split5; [reflexivity | exact Hrel | exact Heq | exact Hle | exact Hmem]].
  - intros le m f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub; cbn [lower_stmt] in Hlo; injection Hlo as <-.
    exists ep, le_cfg, m_cfg; split; [apply CReach_refl | split5; [apply Hsub; left; reflexivity | exact Hrel | exact Heq | exact Hle | exact Hmem]].
  - intros le m a v Hld_a Hev f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    set (S := is_scalar_local_block e mem_vars max_id) in *; cbn [max_id_stmt] in Hmax; cbn [lower_stmt] in Hlo; destruct (lower_expr cfg mem_vars a st0) as [[[ke loads] st_a]|] eqn:Ea; [|discriminate]; cbn [vbind] in Hlo.
    destruct (emit_loads ep loads st_a) as [after_pc st_em] eqn:Hem; injection Hlo as <-; assert (Hsub_em : cfg_nodes_subset (ls_nodes st_em) (cg_nodes f)) by (intros nd Hin; apply Hsub; right; exact Hin).
    destruct (lower_expr_sound_cfg S fe ge e f cfg mem_vars max_id a st0 ke loads st_a ep st_a after_pc st_em le le_cfg m m_cfg v Hfp Hmd Hce ltac:(lia) Hnt Hrel Heq Hle Hmem Hld_a Ea Hem Hsub_em Hev) as [le1 [m1 [Hr1 [_ [Hrel1 [Heq1 [Hle1 [Hmem1 [_ [Hevk _]]]]]]]]]].
    exists after_pc, le1, m1; split; [exact Hr1 | split5; [exists ke; split3; [apply Hsub; left; reflexivity | exact Hevk | intros dst_ty v_cast Hna Hsc; eapply sem_cast_lower_type; [exact Hna | exact Ea | exact Hsc]] | exact Hrel1 | exact Heq1 | exact Hle1 | exact Hmem1]].
  - intros le m a cases v n t le' m' out Hld_a Hev Hsw Hcs IHcs f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    set (S := is_scalar_local_block e mem_vars max_id) in *; cbn [max_id_stmt] in Hmax; cbn [lower_stmt] in Hlo; destruct (switch_cases_valid nil false cases); cbn [negb] in Hlo; [|discriminate].
    destruct (lower_expr cfg mem_vars a st0) as [[[kscrut loads] st_a]|] eqn:Ea; [|discriminate]; cbn [vbind] in Hlo; destruct (emit_loads ep loads st_a) as [sw_pc st_b] eqn:Hem; destruct (alloc_n_pcs cases st_b) as [pcs st_c] eqn:En.
    destruct (build_switch_targets cases pcs np) as [targets def_pc] eqn:Eb; rewrite lower_cases_fn_switch_eq in Hlo; pose proof (lower_expr_mono _ _ _ _ _ _ _ Ea) as [_ [Hnt_a _]]; pose proof (emit_loads_mono _ _ _ _ _ Hem) as [_ [Hnt_b _]].
    destruct (alloc_n_pcs_nodes _ _ _ _ _ En) as [Hn_c [Hnt_c Hlen]]; set (st4 := emit_node sw_pc (CISwitch kscrut targets def_pc) st_c) in *; pose proof (lower_cases_fn_mono _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn_cs]].
    assert (Hsub4 : cfg_nodes_subset (ls_nodes st4) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn_cs, Hin); assert (Hsub_b : cfg_nodes_subset (ls_nodes st_b) (cg_nodes f)) by (intros nd Hin; apply Hsub4; right; rewrite Hn_c; exact Hin).
    destruct (lower_expr_sound_cfg S fe ge e f cfg mem_vars max_id a st0 kscrut loads st_a ep st_a sw_pc st_b le le_cfg m m_cfg v Hfp Hmd Hce ltac:(lia) Hnt Hrel Heq Hle Hmem Hld_a Ea Hem Hsub_b Hev) as [le1 [m1 [Hr1 [_ [Hrel1 [Heq1 [Hle1 [Hmem1 [_ [Hevk _]]]]]]]]]].
    pose proof (sem_switch_arg_lower_type _ _ _ _ _ _ _ v n Ea Hsw) as Hsw_k; destruct (select_switch_suffix cfg mem_vars np cp n cases pcs targets def_pc st4 st1 (eq_sym Hlen) Eb Hlo) as [ps' [st_a' [st_b' [Ht [Hlo' [Hnt' [Hext' Hmax']]]]]]].
    assert (Hsub' : cfg_nodes_subset (ls_nodes st_b') (cg_nodes f)) by (intros nd Hin; apply Hsub, (proj2 (proj2 Hext')), Hin); assert (Hmax_cs : max_id_cases cases <= max_id) by (clear - Hmax; induction cases as [|[? b] tl IH]; simpl in *; lia).
    destruct (IHcs f cfg max_id np cp ps' st_a' st_b' le1 m1 Hfp Hmd Hce Hed ltac:(lia) ltac:(unfold st4 in Hnt'; cbn [emit_node ls_next_tmp] in Hnt'; lia) Hrel1 Heq1 Hle1 Hmem1 Hlo' Hsub') as [pc2 [le2 [m2 [Hr2 [Ho2 [Hrel2 [Heq2 [Hle2 Hmem2]]]]]]]].
    exists pc2, le2, m2; split; [eapply cfg_reachable_trans; [eapply CReach_step; [exact Hr1 | eapply CStep_switch; [apply Hsub4; left; reflexivity | exact Hevk | exact Hsw_k]] | rewrite Ht; exact Hr2]
                                | split5; [destruct out; simpl in *; try exact Ho2; inversion Ho2; reflexivity | exact Hrel2 | exact Heq2 | exact Hle2 | exact Hmem2]].
  - intros le m f cfg max_id np cp ps st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub; destruct ps; [|discriminate]; exists np, le_cfg, m_cfg; split; [apply CReach_refl | split5; [reflexivity | exact Hrel | exact Heq | exact Hle | exact Hmem]].
  - intros le m k b tl t1 le1 m1 t2 le2 m2 out H1 IH1 H2 IH2 f cfg max_id np cp ps st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    destruct ps as [|cpc ptl]; [discriminate|]; cbn [max_id_cases] in Hmax; cbn [lower_cases_fn] in Hlo; cbn [switch_suffix_pc].
    destruct (lower_stmt cfg mem_vars cpc (switch_suffix_pc ptl np) (Some np) cp b st0) as [st_b|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt_b _]]; pose proof (lower_cases_fn_mono _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn2]]; assert (Hsub1 : cfg_nodes_subset (ls_nodes st_b) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn2, Hin).
    destruct (IH1 f cfg max_id cpc (switch_suffix_pc ptl np) (Some np) cp st0 st_b le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) Hnt Hrel Heq Hle Hmem E1 Hsub1) as [pc1 [le_cfg1 [m_cfg1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]]; cbn [outcome_reaches] in Ho1; subst pc1.
    destruct (IH2 f cfg max_id np cp ptl st_b st1 le_cfg1 m_cfg1 Hfp Hmd Hce Hed ltac:(lia) ltac:(lia) Hrel1 Heq1 Hle1 Hmem1 Hlo Hsub) as [pc2 [le_cfg2 [m_cfg2 [Hr2 [Ho2 [Hrel2 [Heq2 [Hle2 Hmem2]]]]]]]].
    exists pc2, le_cfg2, m_cfg2; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact E1 | exact Hsub1] | eapply cfg_reachable_trans; [exact Hr1 | exact Hr2]] | split5; [exact Ho2 | exact Hrel2 | exact Heq2 | exact Hle2 | exact Hmem2]].
  - intros le m k b tl t1 le1 m1 out H1 IH1 Hno f cfg max_id np cp ps st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub.
    destruct ps as [|cpc ptl]; [discriminate|]; cbn [max_id_cases] in Hmax; cbn [lower_cases_fn] in Hlo; cbn [switch_suffix_pc].
    destruct (lower_stmt cfg mem_vars cpc (switch_suffix_pc ptl np) (Some np) cp b st0) as [st_b|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo; pose proof (lower_cases_fn_mono _ _ _ _ _ _ _ _ Hlo) as [_ [_ Hn2]].
    assert (Hsub1 : cfg_nodes_subset (ls_nodes st_b) (cg_nodes f)) by (intros nd Hin; apply Hsub, Hn2, Hin).
    destruct (IH1 f cfg max_id cpc (switch_suffix_pc ptl np) (Some np) cp st0 st_b le_cfg m_cfg Hfp Hmd Hce Hed ltac:(lia) Hnt Hrel Heq Hle Hmem E1 Hsub1) as [pc1 [le_cfg1 [m_cfg1 [Hr1 [Ho1 [Hrel1 [Heq1 [Hle1 Hmem1]]]]]]]].
    exists pc1, le_cfg1, m_cfg1; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact E1 | exact Hsub1] | exact Hr1] | split5; [destruct out; try congruence; exact Ho1 | exact Hrel1 | exact Heq1 | exact Hle1 | exact Hmem1]].
Qed.

Theorem lower_stmt_exec_sound_defined : forall fe ge e f cfg mem_vars max_id ep np bp cp s st0 st1 le_cl le_cfg m_cl m_cfg tr le_cl' m_cl' out,
  cfg_func_pure f -> machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
  env_blocks_disjoint ge e -> lc_pure_externs cfg = nil -> lc_verified_callees cfg = nil ->
  max_id_stmt s <= max_id -> 2 * max_id + 2 <= ls_next_tmp st0 -> lower_env_rel ge e mem_vars max_id le_cl le_cfg m_cl ->
  mem_equiv_addr (is_scalar_local_block e mem_vars max_id) m_cl m_cfg ->
  no_scalar_ptr_env (is_scalar_local_block e mem_vars max_id) le_cfg -> no_scalar_ptr_mem (is_scalar_local_block e mem_vars max_id) m_cl ->
  lower_stmt cfg mem_vars ep np bp cp s st0 = VOk st1 -> cfg_nodes_subset (ls_nodes st1) (cg_nodes f) ->
  exec_stmt_loads_defined fe ge e mem_vars le_cl m_cl s tr le_cl' m_cl' out ->
  stmt_sim_post fe ge e f mem_vars max_id ep np bp cp le_cfg m_cfg le_cl' m_cl' out.
Proof. intros fe ge e f cfg mem_vars max_id ep np bp cp s st0 st1 le_cl le_cfg m_cl m_cfg tr le_cl' m_cl' out Hfp Hmd Hce Hed Hpe Hvc Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub Hexec.
  destruct (proj1 (lower_stmt_exec_sound_eff fe ge e mem_vars) _ _ _ _ _ _ _ Hexec f cfg max_id ep np bp cp st0 st1 le_cfg m_cfg Hfp Hmd Hce Hed Hmax Hnt Hrel Heq Hle Hmem Hlo Hsub) as [pc_end [le_cfg' [m_cfg' [Hr [Ho [Hrel' [Heq' [Hle' Hmem']]]]]]]].
  exists pc_end, le_cfg', m_cfg'; split; [eapply cfg_reachable_trans; [eapply step_to_effective_entry; [exact Hlo | exact Hsub] | exact Hr] | split5; [exact Ho | exact Hrel' | exact Heq' | exact Hle' | exact Hmem']]. Qed.

(* ========================================================================= *)
(* 4b. Concrete addressable memory bridge and plain ClightBigstep theorem    *)
(* ========================================================================= *)

Definition mem_concrete_outside (S : block -> Prop) (m : mem) : Prop :=
  forall b ofs, ~ S b -> Mem.perm m b ofs Cur Readable ->
    exists byte, Maps.ZMap.get ofs (Mem.mem_contents m)!!b = Memdata.Byte byte.
Definition is_nonbool_supported_btype (ty : btype) : bool :=
  match ty with
  | BTint BI8 _ false | BTint BI16 _ false | BTint BI32 _ false
  | BTlong _ false | BTfloat _ false | BTpointer _ false => true
  | _ => false
  end.
Definition is_nonptr_assign_types (t_src t_dst : btype) : bool :=
  match t_dst with
  | BTint _ _ false | BTfloat _ false => true
  | BTlong _ false => match t_src with BTint _ _ _ | BTfloat _ _ => true | _ => false end
  | _ => false
  end.
Fixpoint expr_no_bool_mem_load (mem_vars : list Z) (ex : clight_expr) : bool :=
  match ex with
  | KEConstInt _ _ | KEConstLong _ _ | KEConstFloat32 _ _ | KEConstFloat64 _ _
  | KETemp _ _ | KESizeof _ _ | KEAlignof _ _ => true
  | KEVar vid ty => if is_mem_var mem_vars vid then negb (is_supported_mem_btype ty) || is_nonbool_supported_btype ty else true
  | KEAddrof inner _ => lval_no_bool_mem_load mem_vars inner
  | KEDeref pe ty => expr_no_bool_mem_load mem_vars pe && (negb (is_supported_mem_btype ty) || is_nonbool_supported_btype ty)
  | KEField base _ fty => lval_no_bool_mem_load mem_vars base && (negb (is_supported_mem_btype fty) || is_nonbool_supported_btype fty)
  | KEUnop _ a _ | KECast a _ => expr_no_bool_mem_load mem_vars a
  | KEBinop _ a b _ => expr_no_bool_mem_load mem_vars a && expr_no_bool_mem_load mem_vars b
  end
with lval_no_bool_mem_load (mem_vars : list Z) (lv : clight_expr) : bool :=
  match lv with
  | KEVar _ _ => true
  | KEDeref pe _ => expr_no_bool_mem_load mem_vars pe
  | KEField base _ _ => lval_no_bool_mem_load mem_vars base
  | _ => false
  end.
Fixpoint stmt_no_ptr_mem_store (mem_vars : list Z) (s : clight_stmt) : bool :=
  match s with
  | KSSkip | KSBreak | KSContinue | KSReturn None => true
  | KSReturn (Some e) | KSSet _ e => expr_no_bool_mem_load mem_vars e
  | KSAssign lv rhs =>
      lval_no_bool_mem_load mem_vars lv && expr_no_bool_mem_load mem_vars rhs &&
      match lv with
      | KEVar vid _ => if is_mem_var mem_vars vid then is_nonptr_assign_types (clight_typeof rhs) (clight_typeof lv) else true
      | _ => is_nonptr_assign_types (clight_typeof rhs) (clight_typeof lv)
      end
  | KSSeq s1 s2 | KSLoop s1 s2 => stmt_no_ptr_mem_store mem_vars s1 && stmt_no_ptr_mem_store mem_vars s2
  | KSIf c s1 s2 => expr_no_bool_mem_load mem_vars c && stmt_no_ptr_mem_store mem_vars s1 && stmt_no_ptr_mem_store mem_vars s2
  | KSSwitch a cs => expr_no_bool_mem_load mem_vars a && forallb (fun p => stmt_no_ptr_mem_store mem_vars (snd p)) cs
  | KSCall _ _ _ | KSGoto _ | KSLabel _ _ | KSAsm _ | KSVolatileLoad _ _ _ | KSVolatileStore _ _ _ => false
  end.
Lemma mem_concrete_outside_load_defined : forall S m ty b ofs v,
  mem_concrete_outside S m -> ~ S b -> is_nonbool_supported_btype ty = true ->
  Mem.load (chunk_of_btype ty) m b ofs = Some v -> val_is_defined_for_btype ty v.
Proof. intros S m ty b ofs v Hconc Hns Hnb Hld; pose proof (Mem.load_valid_access _ _ _ _ _ Hld) as [Hrp _].
  assert (Hpb : forall n o, (forall x, o <= x < o + Z.of_nat n -> Mem.perm m b x Cur Readable) ->
            exists bl, Memdata.proj_bytes (Mem.getN n o (Mem.mem_contents m)!!b) = Some bl).
  { induction n as [|n IH]; intros o Ho; simpl; [exists nil; reflexivity|].
    destruct (Hconc b o Hns (Ho o ltac:(lia))) as [by0 Hget0]; rewrite Hget0.
    destruct (IH (o + 1) (fun x Hx => Ho x ltac:(lia))) as [bl Hbl]; rewrite Hbl; exists (by0 :: bl); reflexivity. }
  destruct (Hpb (size_chunk_nat (chunk_of_btype ty)) ofs (fun x Hx => Hrp x (ltac:(rewrite size_chunk_conv; exact Hx)))) as [bl Hbl].
  rewrite (Mem.load_result _ _ _ _ _ Hld); unfold Memdata.decode_val; rewrite Hbl.
  destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; simpl in Hnb; try discriminate;
    try destruct sz; try destruct sg; try destruct fsz; try destruct vol; try discriminate; simpl;
    try exact I; try (unfold Mptr; change Archi.ptr64 with true; discriminate). Qed.
Lemma sem_cast_nonptr_store_concrete : forall S m t_src t_dst v2 v chunk b ofs m',
  mem_concrete_outside S m -> is_supported_mem_btype t_dst = true -> is_nonptr_assign_types t_src t_dst = true ->
  chunk = chunk_of_btype t_dst -> Cop.sem_cast v2 (to_ctype t_src) (to_ctype t_dst) m = Some v ->
  Mem.store chunk m b ofs v = Some m' -> mem_concrete_outside S m'.
Proof. intros S m t_src t_dst v2 v chunk b ofs m' Hconc Hsup Hnp -> Hsc Hst b' o' Hns' Hpm'.
  pose proof (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ Hpm') as Hpm; rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst).
  destruct (Pos.eq_dec b' b) as [->|Hne]; [| rewrite Maps.PMap.gso by exact Hne; apply Hconc; assumption].
  rewrite Maps.PMap.gss.
  assert (HsetN : forall vl o0 c, (exists by0, Maps.ZMap.get o' c = Memdata.Byte by0) ->
            (forall mv, In mv vl -> exists by0, mv = Memdata.Byte by0) ->
            exists by0, Maps.ZMap.get o' (Mem.setN vl o0 c) = Memdata.Byte by0).
  { induction vl as [|mv tl IH]; intros o0 c Hc Hvl; simpl; [exact Hc|].
    apply IH; [destruct (Z.eq_dec o' o0) as [->|Hneo]; [rewrite Maps.ZMap.gss; apply Hvl; left; reflexivity | rewrite Maps.ZMap.gso by exact Hneo; exact Hc]
              | intros mv' Hin; apply Hvl; right; exact Hin]. }
  apply HsetN; [apply Hconc; assumption | intros mv Hin].
  assert (Hinj : forall bs x, In x (Memdata.inj_bytes bs) -> exists by0, x = Memdata.Byte by0)
    by (intros bs x Hx; apply in_map_iff in Hx; destruct Hx as [by0 [<- _]]; exists by0; reflexivity).
  destruct t_dst as [|sz sg vol|sg vol|fsz vol| | | | |]; simpl in Hsup, Hnp; try discriminate; destruct vol; try discriminate.
  - destruct sz; destruct sg; unfold Cop.sem_cast in Hsc; destruct t_src as [|? ? ?|? ?|fsz1 ?| | | | |]; try destruct fsz1;
      cbn [Cop.classify_cast to_ctype to_intsize to_signedness to_floatsize] in Hsc; change Archi.ptr64 with true in Hsc;
      try (destruct (Ctypes.intsize_eq _ _) in Hsc; try congruence); cbn beta iota in Hsc; destruct v2; try discriminate;
      try (destruct (Cop.cast_float_int _ _) in Hsc; try discriminate); try (destruct (Cop.cast_single_int _ _) in Hsc; try discriminate);
      try (destruct (Mem.weak_valid_pointer _ _ _) in Hsc; try discriminate); injection Hsc as <-;
      cbn [chunk_of_btype Memdata.encode_val] in Hin; eapply Hinj; exact Hin.
  - destruct t_src as [|? ? ?|? ?|fsz1 ?| | | | |]; simpl in Hnp; try discriminate; try destruct fsz1;
      unfold Cop.sem_cast in Hsc; cbn [Cop.classify_cast to_ctype to_intsize to_signedness to_floatsize] in Hsc;
      change Archi.ptr64 with true in Hsc; cbn beta iota in Hsc; destruct v2; try discriminate;
      try (destruct (Cop.cast_float_long _ _) in Hsc; try discriminate); try (destruct (Cop.cast_single_long _ _) in Hsc; try discriminate);
      injection Hsc as <-; cbn [chunk_of_btype Memdata.encode_val] in Hin; eapply Hinj; exact Hin.
  - destruct fsz; unfold Cop.sem_cast in Hsc; destruct t_src as [|? ? ?|? ?|fsz1 ?| | | | |]; try destruct fsz1;
      cbn [Cop.classify_cast to_ctype to_intsize to_signedness to_floatsize] in Hsc; cbn beta iota in Hsc; destruct v2; try discriminate;
      injection Hsc as <-; cbn [chunk_of_btype Memdata.encode_val] in Hin; eapply Hinj; exact Hin. Qed.
Lemma mem_concrete_outside_store_inside : forall S m chunk b ofs v m',
  mem_concrete_outside S m -> S b -> Mem.store chunk m b ofs v = Some m' -> mem_concrete_outside S m'.
Proof. intros S m chunk b ofs v m' Hconc Hs Hst b' o' Hns' Hpm'; rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst), Maps.PMap.gso by (intro; subst; contradiction).
  apply Hconc; [exact Hns' | eapply Mem.perm_store_2; eassumption]. Qed.
Lemma mem_concrete_outside_expr_lval_defined : forall cfg mem_vars ge e max_id le_cl le_cfg m ex,
  env_blocks_disjoint ge e -> max_id_expr ex <= max_id ->
  lower_env_rel ge e mem_vars max_id le_cl le_cfg m ->
  no_scalar_ptr_env (is_scalar_local_block e mem_vars max_id) le_cfg ->
  no_scalar_ptr_mem (is_scalar_local_block e mem_vars max_id) m ->
  mem_concrete_outside (is_scalar_local_block e mem_vars max_id) m ->
  (forall st ke loads st',
     lower_expr cfg mem_vars ex st = VOk (ke, loads, st') ->
     (forall v, Clight.eval_expr ge e le_cl m (to_clight_expr ex) v -> no_scalar_ptr_val (is_scalar_local_block e mem_vars max_id) v) /\
     (expr_no_bool_mem_load mem_vars ex = true -> expr_loads_defined ge e le_cl m mem_vars ex)) /\
  (forall st ae ty loads st',
     lower_lval_addr cfg mem_vars ex st = VOk (ae, ty, loads, st') ->
     (forall b ofs bf, Clight.eval_lvalue ge e le_cl m (to_clight_expr ex) b ofs bf -> ~ is_scalar_local_block e mem_vars max_id b) /\
     (lval_no_bool_mem_load mem_vars ex = true -> lval_loads_defined ge e le_cl m mem_vars ex)).
Proof. intros cfg mem_vars ge e max_id le_cl le_cfg m ex Hed; set (S := is_scalar_local_block e mem_vars max_id) in *.
  assert (Hdl_nptr : forall ty b ofs bf v, no_scalar_ptr_mem S m -> ~ S b -> Clight.deref_loc ty m b ofs bf v -> no_scalar_ptr_val S v).
  { intros ty b ofs bf v Hmem Hns Hdl; inversion Hdl; subst;
      [ unfold Mem.loadv in H0; destruct (zle _ _); [|discriminate]; eapply mem_load_no_scalar_ptr; [exact Hmem | exact Hns | exact H0]
      | intros b0 o0 Heq; injection Heq as <- _; exact Hns
      | intros b0 o0 Heq; injection Heq as <- _; exact Hns
      | inversion H; subst; intros ? ? Hc; discriminate ]. }
  induction ex; intros Hmax Hrel Hle Hmem Hconc; cbn [max_id_expr] in Hmax; split;
    (try now (intros ? ? ? ? ? Hlo; cbn [lower_lval_addr] in Hlo; discriminate));
    (try now (intros ? ? ? ? Hlo; split;
         [intros v0 Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; [intros ? ? Hc; try (unfold Vptrofs in Hc; change Archi.ptr64 with true in Hc); discriminate | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end]
         | intro; simpl; exact I])).
  - (* KEVar expr *)
    intros st ke loads st' Hlo; cbn [lower_expr] in Hlo.
    destruct (Z.gtb id 0) eqn:Hid; cbn [negb] in Hlo; [|discriminate]; apply Z.gtb_lt in Hid.
    assert (Hmv_ns : forall b ofs bf, is_mem_var mem_vars id = true -> Clight.eval_lvalue ge e le_cl m (to_clight_expr (KEVar id ty)) b ofs bf -> ~ S b)
      by (intros b ofs bf Hmv Hlv; cbn [to_clight_expr] in Hlv; inversion Hlv; subst;
          [intros [v0 [t0 [Hv0 [Hmv0 Hg0]]]]; match goal with Hget : Maps.PTree.get (pos_of_z id) e = Some _ |- _ => pose proof (proj1 Hed _ _ _ _ _ Hget Hg0) as Heq end; apply pos_of_z_inj in Heq; [subst; congruence | lia | lia]
          | intros [v0 [t0 [_ [_ Hg0]]]]; eapply (proj2 Hed); [exact Hg0 | eassumption]]).
    split.
    + intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; destruct (is_mem_var mem_vars id) eqn:Hmv;
        [eapply Hdl_nptr; [exact Hmem | eapply Hmv_ns; [reflexivity | exact H] | exact H0]|].
      destruct (btype_volatile ty); [discriminate|].
      destruct (is_supported_mem_btype ty) eqn:Hsup; [|destruct ty; simpl in Hlo; try destruct vol; try discriminate].
      match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hlv; subst end;
        [| destruct Hrel as [_ [_ [_ [_ Hng]]]]; pose proof (Hng id ltac:(lia) Hmv ltac:(assumption)); congruence].
      pose proof (access_mode_supported_btype ty Hsup) as Ham; cbn [Clight.typeof] in *; match goal with Hdl : Clight.deref_loc _ _ _ _ _ _ |- _ => inversion Hdl; subst end; try congruence.
      match goal with Ha : Ctypes.access_mode _ = _ |- _ => rewrite Ham in Ha; injection Ha as <- end.
      match goal with Hldv : Mem.loadv _ _ _ = _ |- _ => unfold Mem.loadv in Hldv; destruct (zle _ _); [|discriminate]; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hldv end.
      destruct Hrel as [_ [Hnm _]]; eapply Hle; eapply Hnm with (vid := id); [lia | exact Hmv | exact Hsup | eassumption | eassumption].
    + intros Hnb Hmv Hsup b v Hlv Hld; simpl in Hnb; rewrite Hmv, Hsup in Hnb; simpl in Hnb.
      eapply mem_concrete_outside_load_defined; [exact Hconc | eapply Hmv_ns; eassumption | exact Hnb | exact Hld].
  - intros st ae ty' loads st' Hlo; cbn [lower_lval_addr] in Hlo; destruct (Z.gtb id 0 && negb (btype_volatile ty) && is_mem_var mem_vars id) eqn:Ec; [|discriminate].
    apply andb_true_iff in Ec; destruct Ec as [Ec Hmv]; apply andb_true_iff in Ec; destruct Ec as [Hid _]; apply Z.gtb_lt in Hid; split; [|intro; exact I].
    intros b ofs bf Hlv; cbn [to_clight_expr] in Hlv; inversion Hlv; subst; [intros [v0 [t0 [Hv0 [Hmv0 Hg0]]]]; match goal with Hget : Maps.PTree.get (pos_of_z id) e = Some _ |- _ => pose proof (proj1 Hed _ _ _ _ _ Hget Hg0) as Heq end; apply pos_of_z_inj in Heq; [subst; congruence | lia | lia] | intros [v0 [t0 [_ [_ Hg0]]]]; eapply (proj2 Hed); [exact Hg0 | eassumption]].
  - intros st ke loads st' Hlo; cbn [lower_expr] in Hlo; destruct (Z.gtb tid 0 && negb (btype_volatile ty)) eqn:Ec; [|discriminate]; apply andb_true_iff in Ec; destruct Ec as [Htid _]; apply Z.gtb_lt in Htid; split; [|intro; exact I].
    intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end]; destruct Hrel as [Ht _]; match goal with Hg : Maps.PTree.get _ le_cl = Some v |- _ => rewrite Ht in Hg by lia; eapply Hle, Hg end.
  - intros st ke loads st' Hlo; cbn [lower_expr] in Hlo; destruct (is_supported_mem_btype ty) eqn:Hsup; [|discriminate]; destruct (lower_expr cfg mem_vars ex st) as [[[kptr l1] st1]|] eqn:El; [|discriminate]; destruct (proj1 (IHex ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ El) as [IHev IHdf]; split;
      [intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hlv; subst end; match goal with Hevp : Clight.eval_expr _ _ _ _ (to_clight_expr ex) (Vptr _ _), Hdl : Clight.deref_loc _ _ _ _ _ _ |- _ => eapply Hdl_nptr; [exact Hmem | exact (IHev _ Hevp _ _ eq_refl) | exact Hdl] end
      | intros Hnb; simpl in Hnb; apply andb_true_iff in Hnb; destruct Hnb as [Hnb1 Hnb2]; rewrite Hsup in Hnb2; simpl in Hnb2; split; [apply IHdf, Hnb1 | intros _ b ofs v Hevp Hld; eapply mem_concrete_outside_load_defined; [exact Hconc | exact (IHev _ Hevp b ofs eq_refl) | exact Hnb2 | exact Hld]]].
  - intros st ae ty' loads st' Hlo; cbn [lower_lval_addr] in Hlo; destruct (btype_volatile ty); [discriminate|]; destruct (lower_expr cfg mem_vars ex st) as [[[kptr l1] st1]|] eqn:El; [|discriminate]; destruct (proj1 (IHex ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ El) as [IHev IHdf]; split;
      [intros b ofs bf Hlv; cbn [to_clight_expr] in Hlv; inversion Hlv; subst; eapply IHev; [eassumption | reflexivity] | intros Hnb; simpl in Hnb; apply IHdf, Hnb].
  - intros st ke loads st' Hlo; cbn [lower_expr] in Hlo; destruct ty; try discriminate; destruct vol; try discriminate; destruct (lower_lval_addr cfg mem_vars ex st) as [[[[ae ty0] l1] st1]|] eqn:El; [|discriminate]; destruct (proj2 (IHex ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ _ El) as [IHlv IHdf]; split;
      [intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; [intros b' o' Heq; injection Heq as <- _; eapply IHlv; eassumption | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end] | intros Hnb; simpl in Hnb; apply IHdf, Hnb].
  - intros st ke loads st' Hlo; cbn [lower_expr] in Hlo; destruct op; try discriminate; (destruct (btype_volatile ty); [discriminate|]); (destruct (lower_expr cfg mem_vars ex st) as [[[ka l1] st1]|] eqn:El; [|discriminate]); destruct (proj1 (IHex ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ El) as [IHev IHdf]; (split;
      [intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; [exact (proj2 (sem_unary_op_mem_equiv_no_scalar S m m _ _ _ _ (mem_equiv_addr_refl S m) (IHev _ ltac:(eassumption)) ltac:(eassumption))) | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end] | intros Hnb; apply IHdf, Hnb]).
  - intros st ke loads st' Hlo; cbn [lower_expr] in Hlo; destruct (btype_volatile ty); [discriminate|]; destruct (lower_expr cfg mem_vars ex1 st) as [[[ka l1] st1]|] eqn:El1; [|discriminate]; cbn [vbind] in Hlo; destruct (lower_expr cfg mem_vars ex2 st1) as [[[kb l2] st2]|] eqn:El2; [|discriminate];
      destruct (proj1 (IHex1 ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ El1) as [IHev1 IHdf1]; destruct (proj1 (IHex2 ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ El2) as [IHev2 IHdf2]; split;
      [intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; [match goal with H1 : Clight.eval_expr _ _ _ _ (to_clight_expr ex1) _, H2 : Clight.eval_expr _ _ _ _ (to_clight_expr ex2) _, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => exact (proj2 (sem_binary_op_mem_equiv_no_scalar S ge m m _ _ _ _ _ _ (mem_equiv_addr_refl S m) (IHev1 _ H1) (IHev2 _ H2) Hs)) end | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end]
      | intros Hnb; simpl in Hnb; apply andb_true_iff in Hnb; destruct Hnb as [H1 H2]; split; [apply IHdf1, H1 | apply IHdf2, H2]].
  - intros st ke loads st' Hlo; cbn [lower_expr] in Hlo; destruct (btype_volatile ty); [discriminate|]; destruct (is_agg_btype ty); [discriminate|]; destruct (lower_expr cfg mem_vars ex st) as [[[ka l1] st1]|] eqn:El; [|discriminate]; destruct (proj1 (IHex ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ El) as [IHev IHdf]; split;
      [intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; [exact (proj2 (sem_cast_mem_equiv_no_scalar S m m _ _ _ _ (mem_equiv_addr_refl S m) (IHev _ ltac:(eassumption)) ltac:(eassumption))) | match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end] | intros Hnb; apply IHdf, Hnb].
  - intros st ke loads st' Hlo; cbn [lower_expr] in Hlo; destruct (lower_lval_addr cfg mem_vars ex st) as [[[[bp bt] l1] st1]|] eqn:El; [|discriminate]; destruct (proj2 (IHex ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ _ El) as [IHlv IHdf].
    assert (Hfl_ns : forall b ofs bf, Clight.eval_lvalue ge e le_cl m (to_clight_expr (KEField ex fid ty)) b ofs bf -> ~ S b) by (intros b ofs bf Hlv; cbn [to_clight_expr] in Hlv; inversion Hlv; subst; match goal with Hevb : Clight.eval_expr _ _ _ _ (to_clight_expr ex) (Vptr b _) |- _ => destruct (lval_eval_expr_to_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ El Hevb) as [b0 [o0 [bf0 [Hlv0 Hdl0]]]]; eapply Hdl_nptr; [exact Hmem | eapply IHlv; exact Hlv0 | exact Hdl0 | reflexivity] end).
    split; [intros v Hev; cbn [to_clight_expr] in Hev; inversion Hev; subst; match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _, Hdl : Clight.deref_loc _ _ _ _ _ _ |- _ => eapply Hdl_nptr; [exact Hmem | eapply Hfl_ns; exact Hlv | exact Hdl] end
           | intros Hnb; simpl in Hnb; apply andb_true_iff in Hnb; destruct Hnb as [Hnb1 Hnb2]; split; [apply IHdf, Hnb1 | intros Hsup b ofs v Hlv Hld; rewrite Hsup in Hnb2; simpl in Hnb2; eapply mem_concrete_outside_load_defined; [exact Hconc | eapply Hfl_ns; exact Hlv | exact Hnb2 | exact Hld]]].
  - intros st ae ty' loads st' Hlo; cbn [lower_lval_addr] in Hlo; destruct (lower_lval_addr cfg mem_vars ex st) as [[[[bp bt] l1] st1]|] eqn:El; [|discriminate]; destruct (proj2 (IHex ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ _ El) as [IHlv IHdf]; split; [| intros Hnb; apply IHdf, Hnb].
    intros b ofs bf Hlv; cbn [to_clight_expr] in Hlv; inversion Hlv; subst; match goal with Hevb : Clight.eval_expr _ _ _ _ (to_clight_expr ex) (Vptr b _) |- _ => destruct (lval_eval_expr_to_lvalue _ _ _ _ _ _ _ _ _ _ _ _ _ El Hevb) as [b0 [o0 [bf0 [Hlv0 Hdl0]]]]; eapply Hdl_nptr; [exact Hmem | eapply IHlv; exact Hlv0 | exact Hdl0 | reflexivity] end. Qed.
Lemma exec_stmt_loads_defined_seq_of_cases : forall fe ge e mem_vars cs le m t le' m' out,
  exec_stmt_loads_defined fe ge e mem_vars le m (seq_of_cases cs) t le' m' out ->
  exec_cases_loads_defined fe ge e mem_vars le m cs t le' m' out.
Proof. intros fe ge e mem_vars cs; induction cs as [|[k b] tl IH];
    [ intros le m t le' m' out H; simpl in H; inversion H; subst; constructor
    | intros le m t le' m' out H; simpl in H; inversion H; subst; [eapply ecld_cons_1; [eassumption | apply IH; eassumption] | eapply ecld_cons_2; eassumption] ]. Qed.
Lemma stmt_no_ptr_mem_store_switch_suffix : forall mem_vars n cs,
  forallb (fun p => stmt_no_ptr_mem_store mem_vars (snd p)) cs = true ->
  stmt_no_ptr_mem_store mem_vars (seq_of_cases (select_switch_list n cs)) = true.
Proof. intros mem_vars n cs Hfa.
  assert (Hseq : forall cs0, forallb (fun p => stmt_no_ptr_mem_store mem_vars (snd p)) cs0 = true -> stmt_no_ptr_mem_store mem_vars (seq_of_cases cs0) = true)
    by (induction cs0 as [|[k b] tl IH]; intro H; simpl in *; [reflexivity | apply andb_true_iff in H; destruct H as [H1 H2]; rewrite H1, (IH H2); reflexivity]).
  apply Hseq; unfold select_switch_list.
  assert (Hc : forall cs0 cs', forallb (fun p => stmt_no_ptr_mem_store mem_vars (snd p)) cs0 = true -> select_switch_case_list n cs0 = Some cs' -> forallb (fun p => stmt_no_ptr_mem_store mem_vars (snd p)) cs' = true)
    by (induction cs0 as [|[[c|] b] tl IH]; intros cs' H Hs; simpl in *; try discriminate;
        apply andb_true_iff in H; destruct H as [H1 H2]; [destruct (Z.eqb c n); [inversion Hs; subst; simpl; rewrite H1, H2; reflexivity | eapply IH; eassumption] | eapply IH; eassumption]).
  assert (Hd : forall cs0, forallb (fun p => stmt_no_ptr_mem_store mem_vars (snd p)) cs0 = true -> forallb (fun p => stmt_no_ptr_mem_store mem_vars (snd p)) (select_switch_default_list cs0) = true)
    by (induction cs0 as [|[[c|] b] tl IH]; intro H; simpl in *; [reflexivity | apply andb_true_iff in H; apply IH, (proj2 H) | exact H]).
  destruct (select_switch_case_list n cs) as [cs'|] eqn:E; [eapply Hc; eassumption | apply Hd, Hfa]. Qed.
Definition stmt_lowered (cfg : lower_config) (mem_vars : list Z) (max_id : Z) (s : clight_stmt) : Prop :=
  (exists ep np bp cp st0 st1, 2 * max_id + 2 <= ls_next_tmp st0 /\ lower_stmt cfg mem_vars ep np bp cp s st0 = VOk st1) \/
  (exists cs np cp ps st0 st1, s = seq_of_cases cs /\ 2 * max_id + 2 <= ls_next_tmp st0 /\ lower_cases_fn cfg mem_vars np cp cs ps st0 = VOk st1).
Lemma stmt_lowered_seq : forall cfg mem_vars max_id sa sb,
  stmt_lowered cfg mem_vars max_id (KSSeq sa sb) ->
  stmt_lowered cfg mem_vars max_id sa /\ stmt_lowered cfg mem_vars max_id sb.
Proof. intros cfg mem_vars max_id sa sb [[ep [np [bp [cp [st0 [st1 [Hnt Hlo]]]]]]] | [cs [np [cp [ps [st0 [st1 [Heq [Hnt Hlo]]]]]]]]].
  - cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [mid st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst mid st_a; clear Ea.
    destruct (lower_stmt cfg mem_vars ep (ls_next_pc st0) bp cp sa _) as [st_b|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt_b _]]; split;
      [left; exists ep, (ls_next_pc st0), bp, cp, (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0)), st_b; split; [cbn [ls_next_tmp]; lia | exact E1]
      | left; exists (ls_next_pc st0), np, bp, cp, st_b, st1; split; [cbn [ls_next_tmp] in Hnt_b; lia | exact Hlo]].
  - destruct cs as [|[k b] ctl]; [discriminate|]; destruct ps as [|cpc ptl]; [discriminate|]; simpl in Heq; injection Heq as -> ->.
    cbn [lower_cases_fn] in Hlo; destruct (lower_stmt cfg mem_vars cpc (switch_suffix_pc ptl np) (Some np) cp b st0) as [st_b|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt_b _]]; split;
      [left; exists cpc, (switch_suffix_pc ptl np), (Some np), cp, st0, st_b; split; [exact Hnt | exact E1]
      | right; exists ctl, np, cp, ptl, st_b, st1; split3; [reflexivity | lia | exact Hlo]]. Qed.
Lemma stmt_lowered_loop : forall cfg mem_vars max_id sa sb,
  stmt_lowered cfg mem_vars max_id (KSLoop sa sb) ->
  stmt_lowered cfg mem_vars max_id sa /\ stmt_lowered cfg mem_vars max_id sb.
Proof. intros cfg mem_vars max_id sa sb [[ep [np [bp [cp [st0 [st1 [Hnt Hlo]]]]]]] | [cs [? [? [? [? [? [Heq _]]]]]]]]; [|destruct cs as [|[? ?] ?]; discriminate].
  cbn [lower_stmt] in Hlo; destruct (alloc_pc st0) as [hdr st_a] eqn:Ea; unfold alloc_pc in Ea; inversion Ea; subst hdr st_a; clear Ea.
  set (st2 := emit_node ep (CISkip (ls_next_pc st0)) (mk_lower_state (ls_next_pc st0 + 1) (ls_next_tmp st0) (ls_nodes st0))) in *.
  destruct (is_skip_stmt sb) eqn:Esk; [apply is_skip_stmt_true in Esk; subst sb; split; [left; exists (ls_next_pc st0), (ls_next_pc st0), (Some np), (Some (ls_next_pc st0)), st2, st1; split; [unfold st2; cbn [emit_node ls_next_tmp]; lia | exact Hlo] | left; exists 0, 1, None, None, st0, (emit_node 0 (CISkip 1) st0); split; [exact Hnt | reflexivity]]|].
  destruct (alloc_pc st2) as [inc st_b] eqn:Eb; unfold alloc_pc in Eb; inversion Eb; subst inc st_b; clear Eb.
  set (st3 := mk_lower_state (ls_next_pc st0 + 1 + 1) (ls_next_tmp st0) (mk_cfg_node ep (CISkip (ls_next_pc st0)) :: ls_nodes st0)) in *.
  destruct (lower_stmt cfg mem_vars (ls_next_pc st0) (ls_next_pc st0 + 1) (Some np) (Some (ls_next_pc st0 + 1)) sa st3) as [st4|] eqn:E1; [|discriminate]; cbn [vbind] in Hlo.
  pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ E1) as [_ [Hnt4 _]]; split;
    [left; exists (ls_next_pc st0), (ls_next_pc st0 + 1), (Some np), (Some (ls_next_pc st0 + 1)), st3, st4; split; [unfold st3; cbn [ls_next_tmp]; lia | exact E1]
    | left; exists (ls_next_pc st0 + 1), (ls_next_pc st0), (Some np), (Some (ls_next_pc st0)), st4, st1; split; [unfold st3 in Hnt4; cbn [ls_next_tmp] in Hnt4; lia | exact Hlo]]. Qed.
Lemma exec_stmt_concrete_mem_defined : forall fe ge e mem_vars cfg max_id le m c_s t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m c_s t le' m' out ->
  forall s le_cfg, c_s = to_clight_stmt s -> machdep_ok_lp64 (lc_machdep cfg) ->
    check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt -> env_blocks_disjoint ge e ->
    max_id_stmt s <= max_id -> stmt_lowered cfg mem_vars max_id s -> stmt_no_ptr_mem_store mem_vars s = true ->
    lower_env_rel ge e mem_vars max_id le le_cfg m -> no_scalar_ptr_env (is_scalar_local_block e mem_vars max_id) le_cfg ->
    no_scalar_ptr_mem (is_scalar_local_block e mem_vars max_id) m -> mem_concrete_outside (is_scalar_local_block e mem_vars max_id) m ->
    exec_stmt_loads_defined fe ge e mem_vars le m s t le' m' out /\ mem_concrete_outside (is_scalar_local_block e mem_vars max_id) m' /\
    (exists le_cfg', lower_env_rel ge e mem_vars max_id le' le_cfg' m' /\ no_scalar_ptr_env (is_scalar_local_block e mem_vars max_id) le_cfg' /\ no_scalar_ptr_mem (is_scalar_local_block e mem_vars max_id) m').
Proof. intros fe ge e mem_vars cfg max_id le m c_s t le' m' out Hexec.
  induction Hexec; intros s0 le_cfg Hcs Hmd Hce Hed Hmax Hlo Hnp Hrel Hle Hmem Hconc; set (S := is_scalar_local_block e mem_vars max_id) in *.
  - destruct s0; simpl in Hcs, Hnp; try discriminate; split3; [constructor | exact Hconc | exists le_cfg; split3; assumption].
  - destruct s0 as [|lv rhs| | | | | | | | | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; rewrite !to_clight_expr_typeof in H1; rewrite !to_clight_expr_typeof in H2.
    destruct Hlo as [[ep [np [bp [cp [st0 [st1 [Hnt Hlo]]]]]]] | [cs [? [? [? [? [? [Heq _]]]]]]]]; [|destruct cs as [|[? ?] ?]; discriminate].
    cbn [lower_stmt] in Hlo; apply andb_true_iff in Hnp; destruct Hnp as [Hnp1 Hnp2]; apply andb_true_iff in Hnp1; destruct Hnp1 as [Hnp_lv Hnp_rhs].
    assert (Hmem_case : lower_mem_store cfg mem_vars ep np lv rhs st0 = VOk st1 -> is_nonptr_assign_types (clight_typeof rhs) (clight_typeof lv) = true ->
      exec_stmt_loads_defined fe ge e mem_vars le m (KSAssign lv rhs) Events.E0 le m' ClightBigstep.Out_normal /\ mem_concrete_outside S m' /\
      exists le_cfg', lower_env_rel ge e mem_vars max_id le le_cfg' m' /\ no_scalar_ptr_env S le_cfg' /\ no_scalar_ptr_mem S m').
    { intros Hms Hnp_ty; unfold lower_mem_store in Hms.
      destruct (lower_lval_addr cfg mem_vars lv st0) as [[[[ae ty] loads1] st_a]|] eqn:Elv; [|discriminate]; cbn [vbind] in Hms.
      destruct (is_supported_mem_btype ty) eqn:Hsup; [|discriminate]; destruct (lower_expr cfg mem_vars rhs st_a) as [[[kr loads2] st_b]|] eqn:Erhs; [|discriminate].
      pose proof (proj1 (lower_lval_addr_typeof _ _ _ _ _ _ _ _ Elv)) as Htyeq; subst ty.
      destruct (proj2 (mem_concrete_outside_expr_lval_defined cfg mem_vars ge e max_id le le_cfg m lv Hed ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ _ Elv) as [Hns_lv Hdf_lv].
      destruct (proj1 (mem_concrete_outside_expr_lval_defined cfg mem_vars ge e max_id le le_cfg m rhs Hed ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ Erhs) as [Hnsp_rhs Hdf_rhs].
      pose proof (Hns_lv _ _ _ H) as Hnsb; pose proof (proj2 (sem_cast_mem_equiv_no_scalar S m m _ _ _ _ (mem_equiv_addr_refl S m) (Hnsp_rhs _ H0) H1)) as Hv_nptr.
      destruct (emit_loads 0 loads1 st_a) as [ap_l st_l] eqn:Eml.
      destruct (lower_lval_addr_sound fe ge e (mk_cfg_func 0 nil (ls_nodes st_l)) cfg mem_vars max_id lv st0 ae (clight_typeof lv) loads1 st_a 0 st_a ap_l st_l le le_cfg m loc ofs bf Hmd Hce ltac:(lia) Hnt Hrel (Hdf_lv Hnp_lv) Elv Eml (fun _ h => h) H) as [Hbf _]; subst bf.
      pose proof (assign_loc_supported_store ge _ m loc ofs v m' Hsup H2) as Hst_cl.
      split3; [eapply esld_assign; [apply Hdf_lv, Hnp_lv | apply Hdf_rhs, Hnp_rhs | exact H | exact H0 | exact H1 | exact H2]
              | eapply sem_cast_nonptr_store_concrete; [exact Hconc | exact Hsup | exact Hnp_ty | reflexivity | exact H1 | exact Hst_cl]
              | exists le_cfg; split3; [eapply lower_env_rel_store_outside; [exact Hnsb | exact Hst_cl | exact Hrel] | exact Hle | eapply mem_store_no_scalar_ptr; [exact Hmem | right; exact Hv_nptr | exact Hst_cl]]]. }
    destruct lv; try (apply Hmem_case; assumption); destruct (is_mem_var mem_vars id) eqn:Hmv; cbn [negb] in Hlo; [apply Hmem_case; assumption|].
    destruct (Z.gtb id 0 && is_supported_mem_btype ty) eqn:Ec; [|discriminate]; apply andb_true_iff in Ec; destruct Ec as [Hid Hsup]; apply Z.gtb_lt in Hid.
    destruct (lower_expr cfg mem_vars rhs st0) as [[[kr loads] st_a]|] eqn:Erhs; [|discriminate].
    destruct (proj1 (mem_concrete_outside_expr_lval_defined cfg mem_vars ge e max_id le le_cfg m rhs Hed ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ Erhs) as [Hnsp_rhs Hdf_rhs].
    pose proof (proj2 (sem_cast_mem_equiv_no_scalar S m m _ _ _ _ (mem_equiv_addr_refl S m) (Hnsp_rhs _ H0) H1)) as Hv_nptr; cbn [max_id_expr clight_typeof] in *.
    inversion H; subst; [| destruct Hrel as [_ [_ [_ [_ Hng]]]]; pose proof (Hng id ltac:(lia) Hmv ltac:(assumption)); congruence].
    assert (Hsloc : S loc) by (exists id, (to_ctype ty); split3; [lia | exact Hmv | assumption]).
    pose proof (assign_loc_supported_store ge ty m loc Ptrofs.zero v m' Hsup H2) as Hst_cl; change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hst_cl.
    split3; [eapply esld_assign; [exact I | apply Hdf_rhs, Hnp_rhs | exact H | exact H0 | exact H1 | exact H2]
            | eapply mem_concrete_outside_store_inside; [exact Hconc | exact Hsloc | exact Hst_cl]
            | exists (Maps.PTree.set (pos_of_z (var_cfg_id id)) v le_cfg); split3;
              [eapply lower_env_rel_assign_scalar with (b := loc); [exact Hed | lia | exact Hmv | exact Hsup | assumption | exact H1 | exact Hst_cl | exact Hrel]
              | apply no_scalar_ptr_env_set; [exact Hle | exact Hv_nptr] | eapply mem_store_no_scalar_ptr; [exact Hmem | left; exact Hsloc | exact Hst_cl]]].
  - destruct s0 as [| |tid rhs| | | | | | | | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; destruct Hlo as [[ep [np [bp [cp [st0 [st1 [Hnt Hlo]]]]]]] | [cs [? [? [? [? [? [Heq _]]]]]]]]; [|destruct cs as [|[? ?] ?]; discriminate].
    cbn [lower_stmt] in Hlo; destruct (Z.gtb tid 0) eqn:Htid; [|discriminate]; apply Z.gtb_lt in Htid.
    destruct (lower_expr cfg mem_vars rhs st0) as [[[kr loads] st_a]|] eqn:Erhs; [|discriminate].
    destruct (proj1 (mem_concrete_outside_expr_lval_defined cfg mem_vars ge e max_id le le_cfg m rhs Hed ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ Erhs) as [Hnsp_rhs Hdf_rhs].
    split3; [eapply esld_set; [apply Hdf_rhs, Hnp | exact H] | exact Hconc
            | exists (Maps.PTree.set (pos_of_z (tmp_cfg_id tid)) v le_cfg); split3; [apply lower_env_rel_set_temp; [lia | exact Hrel] | apply no_scalar_ptr_env_set; [exact Hle | apply Hnsp_rhs, H] | exact Hmem]].
  - destruct s0; simpl in Hcs, Hnp; discriminate.
  - destruct s0; simpl in Hcs, Hnp; discriminate.
  - destruct s0 as [| | | | | |sa sb| | | | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; apply andb_true_iff in Hnp; destruct Hnp as [Hnp1 Hnp2]; destruct (stmt_lowered_seq _ _ _ _ _ Hlo) as [Hlo1 Hlo2].
    destruct (IHHexec1 sa le_cfg eq_refl Hmd Hce Hed ltac:(lia) Hlo1 Hnp1 Hrel Hle Hmem Hconc) as [Hd1 [Hc1 [le_cfg1 [Hr1 [Hle1 Hm1]]]]].
    destruct (IHHexec2 sb le_cfg1 eq_refl Hmd Hce Hed ltac:(lia) Hlo2 Hnp2 Hr1 Hle1 Hm1 Hc1) as [Hd2 [Hc2 Hex2]].
    split3; [eapply esld_seq_1; [exact Hd1 | exact Hd2] | exact Hc2 | exact Hex2].
  - destruct s0 as [| | | | | |sa sb| | | | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; apply andb_true_iff in Hnp; destruct Hnp as [Hnp1 _]; destruct (stmt_lowered_seq _ _ _ _ _ Hlo) as [Hlo1 _].
    destruct (IHHexec sa le_cfg eq_refl Hmd Hce Hed ltac:(lia) Hlo1 Hnp1 Hrel Hle Hmem Hconc) as [Hd1 [Hc1 Hex1]].
    split3; [eapply esld_seq_2; [exact Hd1 | exact H] | exact Hc1 | exact Hex1].
  - destruct s0 as [| | | | | | |c sa sb| | | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> -> ->; rewrite to_clight_expr_typeof in H0; apply andb_true_iff in Hnp; destruct Hnp as [Hnp1 Hnp_b]; apply andb_true_iff in Hnp1; destruct Hnp1 as [Hnp_c Hnp_a].
    destruct Hlo as [[ep [np [bp [cp [st0 [st1 [Hnt Hlo]]]]]]] | [cs [? [? [? [? [? [Heq _]]]]]]]]; [|destruct cs as [|[? ?] ?]; discriminate].
    cbn [lower_stmt] in Hlo; destruct (lower_expr cfg mem_vars c st0) as [[[kc loads] st_a]|] eqn:Ec; [|discriminate]; cbn [vbind] in Hlo.
    destruct (emit_loads ep loads st_a) as [br_pc st_b] eqn:Hem; destruct (alloc_pc st_b) as [t_pc st_c] eqn:Ea1; unfold alloc_pc in Ea1; inversion Ea1; subst t_pc st_c; clear Ea1.
    destruct (alloc_pc _) as [f_pc st_d] eqn:Ea2; unfold alloc_pc in Ea2; inversion Ea2; subst f_pc st_d; clear Ea2.
    set (st_br := emit_branch br_pc kc (ls_next_pc st_b) (ls_next_pc st_b + 1) (mk_lower_state (ls_next_pc st_b + 1 + 1) (ls_next_tmp st_b) (ls_nodes st_b))) in *.
    destruct (lower_stmt cfg mem_vars (ls_next_pc st_b) np bp cp sa st_br) as [st_t|] eqn:Et; [|discriminate]; cbn [vbind] in Hlo.
    pose proof (lower_expr_mono _ _ _ _ _ _ _ Ec) as [_ [Hnt_a _]]; pose proof (emit_loads_mono _ _ _ _ _ Hem) as [_ [Hnt_b _]].
    pose proof (emit_branch_mono br_pc kc (ls_next_pc st_b) (ls_next_pc st_b + 1) (mk_lower_state (ls_next_pc st_b + 1 + 1) (ls_next_tmp st_b) (ls_nodes st_b))) as [_ [Hnt_br _]].
    pose proof (lower_stmt_mono _ _ _ _ _ _ _ _ _ Et) as [_ [Hnt_t _]].
    destruct (proj1 (mem_concrete_outside_expr_lval_defined cfg mem_vars ge e max_id le le_cfg m c Hed ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ Ec) as [_ Hdf_c].
    assert (Hbr : stmt_lowered cfg mem_vars max_id (if b then sa else sb) /\ stmt_no_ptr_mem_store mem_vars (if b then sa else sb) = true /\ max_id_stmt (if b then sa else sb) <= max_id)
      by (destruct b; split3; [left; exists (ls_next_pc st_b), np, bp, cp, st_br, st_t; split; [unfold st_br; cbn [ls_next_tmp] in Hnt_br; lia | exact Et] | exact Hnp_a | lia
                              | left; exists (ls_next_pc st_b + 1), np, bp, cp, st_t, st1; split; [unfold st_br in Hnt_t; cbn [ls_next_tmp] in Hnt_br; lia | exact Hlo] | exact Hnp_b | lia]).
    destruct Hbr as [Hlo_b [Hnp_br Hmax_b]]; destruct (IHHexec (if b then sa else sb) le_cfg (ltac:(destruct b; reflexivity)) Hmd Hce Hed Hmax_b Hlo_b Hnp_br Hrel Hle Hmem Hconc) as [Hdb [Hcb Hexb]].
    split3; [eapply esld_ifthenelse; [apply Hdf_c, Hnp_c | exact H | exact H0 | exact Hdb] | exact Hcb | exact Hexb].
  - destruct s0 as [| | | | | | | | | | | |[a0|]| | |]; simpl in Hcs, Hnp; try discriminate; split3; [constructor | exact Hconc | exists le_cfg; split3; assumption].
  - destruct s0 as [| | | | | | | | | | | |[a0|]| | |]; simpl in Hcs, Hnp, Hmax; try discriminate; injection Hcs as ->.
    destruct Hlo as [[ep [np [bp [cp [st0 [st1 [Hnt Hlo]]]]]]] | [cs [? [? [? [? [? [Heq _]]]]]]]]; [|destruct cs as [|[? ?] ?]; discriminate].
    cbn [lower_stmt] in Hlo; destruct (lower_expr cfg mem_vars a0 st0) as [[[ke loads] st_a]|] eqn:Ea; [|discriminate].
    destruct (proj1 (mem_concrete_outside_expr_lval_defined cfg mem_vars ge e max_id le le_cfg m a0 Hed ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ Ea) as [_ Hdf_a].
    rewrite to_clight_expr_typeof; split3; [eapply esld_return_some; [apply Hdf_a, Hnp | exact H] | exact Hconc | exists le_cfg; split3; assumption].
  - destruct s0; simpl in Hcs, Hnp; try discriminate; split3; [constructor | exact Hconc | exists le_cfg; split3; assumption].
  - destruct s0; simpl in Hcs, Hnp; try discriminate; split3; [constructor | exact Hconc | exists le_cfg; split3; assumption].
  - destruct s0 as [| | | | | | | |sa sb| | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; apply andb_true_iff in Hnp; destruct Hnp as [Hnp1 _]; destruct (stmt_lowered_loop _ _ _ _ _ Hlo) as [Hlo1 _].
    destruct (IHHexec sa le_cfg eq_refl Hmd Hce Hed ltac:(lia) Hlo1 Hnp1 Hrel Hle Hmem Hconc) as [Hd1 [Hc1 Hex1]].
    split3; [eapply esld_loop_stop_1; [exact Hd1 | exact H] | exact Hc1 | exact Hex1].
  - destruct s0 as [| | | | | | | |sa sb| | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; apply andb_true_iff in Hnp; destruct Hnp as [Hnp1 Hnp2]; destruct (stmt_lowered_loop _ _ _ _ _ Hlo) as [Hlo1 Hlo2].
    destruct (IHHexec1 sa le_cfg eq_refl Hmd Hce Hed ltac:(lia) Hlo1 Hnp1 Hrel Hle Hmem Hconc) as [Hd1 [Hc1 [le_cfg1 [Hr1 [Hle1 Hm1]]]]].
    destruct (IHHexec2 sb le_cfg1 eq_refl Hmd Hce Hed ltac:(lia) Hlo2 Hnp2 Hr1 Hle1 Hm1 Hc1) as [Hd2 [Hc2 Hex2]].
    split3; [eapply esld_loop_stop_2; [exact Hd1 | exact H | exact Hd2 | exact H0] | exact Hc2 | exact Hex2].
  - destruct s0 as [| | | | | | | |sa sb| | | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; pose proof Hnp as Hnp_orig; apply andb_true_iff in Hnp; destruct Hnp as [Hnp1 Hnp2]; destruct (stmt_lowered_loop _ _ _ _ _ Hlo) as [Hlo1 Hlo2].
    destruct (IHHexec1 sa le_cfg eq_refl Hmd Hce Hed ltac:(lia) Hlo1 Hnp1 Hrel Hle Hmem Hconc) as [Hd1 [Hc1 [le_cfg1 [Hr1 [Hle1 Hm1]]]]].
    destruct (IHHexec2 sb le_cfg1 eq_refl Hmd Hce Hed ltac:(lia) Hlo2 Hnp2 Hr1 Hle1 Hm1 Hc1) as [Hd2 [Hc2 [le_cfg2 [Hr2 [Hle2 Hm2]]]]].
    destruct (IHHexec3 (KSLoop sa sb) le_cfg2 eq_refl Hmd Hce Hed Hmax Hlo Hnp_orig Hr2 Hle2 Hm2 Hc2) as [Hd3 [Hc3 Hex3]].
    split3; [eapply esld_loop_loop; [exact Hd1 | exact H | exact Hd2 | exact Hd3] | exact Hc3 | exact Hex3].
  - destruct s0 as [| | | | | | | | |a0 cs0| | | | | |]; simpl in Hcs, Hnp, Hmax; try discriminate.
    injection Hcs as -> ->; rewrite to_clight_expr_typeof in H0; apply andb_true_iff in Hnp; destruct Hnp as [Hnp_a Hnp_cs].
    destruct Hlo as [[ep [np [bp [cp [st0 [st1 [Hnt Hlo]]]]]]] | [cs [? [? [? [? [? [Heq _]]]]]]]]; [|destruct cs as [|[? ?] ?]; discriminate].
    cbn [lower_stmt] in Hlo; destruct (switch_cases_valid nil false cs0); cbn [negb] in Hlo; [|discriminate].
    destruct (lower_expr cfg mem_vars a0 st0) as [[[kscrut loads] st_a]|] eqn:Ea; [|discriminate]; cbn [vbind] in Hlo.
    destruct (emit_loads ep loads st_a) as [sw_pc st_b] eqn:Hem; destruct (alloc_n_pcs cs0 st_b) as [pcs st_c] eqn:En.
    destruct (build_switch_targets cs0 pcs np) as [targets def_pc] eqn:Eb; rewrite lower_cases_fn_switch_eq in Hlo.
    pose proof (lower_expr_mono _ _ _ _ _ _ _ Ea) as [_ [Hnt_a _]]; pose proof (emit_loads_mono _ _ _ _ _ Hem) as [_ [Hnt_b _]].
    destruct (alloc_n_pcs_nodes _ _ _ _ _ En) as [_ [Hnt_c Hlen]]; set (st4 := emit_node sw_pc (CISwitch kscrut targets def_pc) st_c) in *.
    destruct (select_switch_suffix cfg mem_vars np cp n cs0 pcs targets def_pc st4 st1 (eq_sym Hlen) Eb Hlo) as [ps' [st_a' [st_b' [_ [Hlo' [Hnt' [_ Hmax']]]]]]].
    destruct (proj1 (mem_concrete_outside_expr_lval_defined cfg mem_vars ge e max_id le le_cfg m a0 Hed ltac:(lia) Hrel Hle Hmem Hconc) _ _ _ _ Ea) as [_ Hdf_a].
    assert (Hmax_cs : max_id_cases cs0 <= max_id) by (clear - Hmax; induction cs0 as [|[? b] tl IH]; simpl in *; lia).
    assert (Hmax_seq : max_id_stmt (seq_of_cases (select_switch_list n cs0)) <= max_id)
      by (assert (Hsc : forall l, max_id_stmt (seq_of_cases l) = max_id_cases l) by (induction l as [|[? b] tl IH]; simpl; [reflexivity | lia]); rewrite Hsc; lia).
    assert (Hlo_seq : stmt_lowered cfg mem_vars max_id (seq_of_cases (select_switch_list n cs0)))
      by (right; exists (select_switch_list n cs0), np, cp, ps', st_a', st_b'; split3; [reflexivity | unfold st4 in Hnt'; cbn [emit_node ls_next_tmp] in Hnt'; lia | exact Hlo']).
    assert (Hcs_eq : Clight.seq_of_labeled_statement (Clight.select_switch n (to_clight_ls cs0)) = to_clight_stmt (seq_of_cases (select_switch_list n cs0)))
      by (rewrite to_clight_ls_select_switch, to_clight_stmt_seq_of_cases; reflexivity).
    destruct (IHHexec (seq_of_cases (select_switch_list n cs0)) le_cfg Hcs_eq Hmd Hce Hed Hmax_seq Hlo_seq (stmt_no_ptr_mem_store_switch_suffix mem_vars n cs0 Hnp_cs) Hrel Hle Hmem Hconc) as [Hds [Hcs' Hexs]].
    split3; [eapply esld_switch; [apply Hdf_a, Hnp_a | exact H | exact H0 | apply exec_stmt_loads_defined_seq_of_cases, Hds] | exact Hcs' | exact Hexs]. Qed.

Theorem lower_stmt_exec_sound : forall fe ge e f cfg mem_vars max_id ep np bp cp s st0 st1 le_cl le_cfg m_cl m_cfg tr le_cl' m_cl' out,
  cfg_func_pure f -> machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
  env_blocks_disjoint ge e -> lc_pure_externs cfg = nil -> lc_verified_callees cfg = nil ->
  max_id_stmt s <= max_id -> 2 * max_id + 2 <= ls_next_tmp st0 -> lower_env_rel ge e mem_vars max_id le_cl le_cfg m_cl ->
  mem_equiv_addr (is_scalar_local_block e mem_vars max_id) m_cl m_cfg ->
  no_scalar_ptr_env (is_scalar_local_block e mem_vars max_id) le_cfg -> no_scalar_ptr_mem (is_scalar_local_block e mem_vars max_id) m_cl ->
  mem_concrete_outside (is_scalar_local_block e mem_vars max_id) m_cl -> stmt_no_ptr_mem_store mem_vars s = true ->
  lower_stmt cfg mem_vars ep np bp cp s st0 = VOk st1 -> cfg_nodes_subset (ls_nodes st1) (cg_nodes f) ->
  ClightBigstep.exec_stmt fe ge e le_cl m_cl (to_clight_stmt s) tr le_cl' m_cl' out ->
  stmt_sim_post fe ge e f mem_vars max_id ep np bp cp le_cfg m_cfg le_cl' m_cl' out.
Proof. intros fe ge e f cfg mem_vars max_id ep np bp cp s st0 st1 le_cl le_cfg m_cl m_cfg tr le_cl' m_cl' out Hfp Hmd Hce Hed Hpe Hvc Hmax Hnt Hrel Heq Hle Hmem Hconc Hnp Hlo Hsub Hexec.
  destruct (exec_stmt_concrete_mem_defined fe ge e mem_vars cfg max_id le_cl m_cl (to_clight_stmt s) tr le_cl' m_cl' out Hexec s le_cfg eq_refl
              Hmd Hce Hed Hmax (or_introl (ex_intro _ ep (ex_intro _ np (ex_intro _ bp (ex_intro _ cp (ex_intro _ st0 (ex_intro _ st1 (conj Hnt Hlo)))))))) Hnp Hrel Hle Hmem Hconc) as [Hdef _].
  eapply lower_stmt_exec_sound_defined; eassumption. Qed.

(* ========================================================================= *)
(* 5. End-to-end compositional Clight safety handoff                         *)
(* ========================================================================= *)

Lemma max_id_func_body_le : forall gvars kf, max_id_stmt (kf_body kf) <= max_id_func gvars kf.
Proof. intros gvars kf; unfold max_id_func; lia. Qed.
Definition clight_safety_postcondition (fe : clight_fn_entry) (ge : Clight.genv) (e : Clight.env) (f : cfg_func) (mem_vars : list Z) (max_id : Z)
  (inv : rel_inv_map) (mb : Z -> block * Z) (bs : block -> Z) (le_cfg0 : Clight.temp_env) (m0 : mem) (le_cl' : Clight.temp_env) (m_cl' : mem) (out : ClightBigstep.outcome) : Prop :=
  let S := is_scalar_local_block e mem_vars max_id in
  (exists pc_end le_cfg' m_cfg' st_end,
     cfg_reachable fe ge e f (cg_entry f, le_cfg0, m0) (pc_end, le_cfg', m_cfg') /\ outcome_reaches f ge e 1 None None out pc_end le_cfg' m_cfg' /\
     lower_env_rel ge e mem_vars max_id le_cl' le_cfg' m_cl' /\ mem_equiv_addr S m_cl' m_cfg' /\
     rel_inv_lookup inv pc_end = Some st_end /\ gamma_rel_state mb bs m_cfg' le_cfg' st_end /\ mem_bounds_ok bs m_cfg') /\
  (forall pc le_cfg m_cfg, cfg_reachable fe ge e f (cg_entry f, le_cfg0, m0) (pc, le_cfg, m_cfg) ->
     (forall dst ptr elem_ty next vptr, In (mk_cfg_node pc (CILoad dst ptr elem_ty next)) (cg_nodes f) -> Clight.eval_expr ge e le_cfg m_cfg (to_clight_expr ptr) vptr ->
        exists b ofs v_loaded, vptr = Vptr b ofs /\ Mem.valid_access m_cfg (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Readable /\
          Mem.load (chunk_of_btype elem_ty) m_cfg b (Ptrofs.unsigned ofs) = Some v_loaded /\
          (forall m_cl, mem_equiv_addr S m_cl m_cfg -> ~ S b ->
             Mem.valid_access m_cl (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Readable /\ Mem.load (chunk_of_btype elem_ty) m_cl b (Ptrofs.unsigned ofs) = Some v_loaded)) /\
     (forall ptr rhs elem_ty next vptr v_wr, In (mk_cfg_node pc (CIStore ptr rhs elem_ty next)) (cg_nodes f) -> Clight.eval_expr ge e le_cfg m_cfg (to_clight_expr ptr) vptr ->
        exists b ofs m', vptr = Vptr b ofs /\ Mem.valid_access m_cfg (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Writable /\
          Mem.store (chunk_of_btype elem_ty) m_cfg b (Ptrofs.unsigned ofs) v_wr = Some m' /\ mem_bounds_ok bs m') /\
     (forall scrut cases default_pc vs, In (mk_cfg_node pc (CISwitch scrut cases default_pc)) (cg_nodes f) -> Clight.eval_expr ge e le_cfg m_cfg (to_clight_expr scrut) vs ->
        exists k, Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k)).

Theorem lower_and_check_clight_safety_defined :
  forall fe ge e cfg entry_env kf f init_st plans callees inv mb bs le_cl0 le_cfg0 m0 tr le_cl' m_cl' out,
    let mem_vars := collect_mem_vars (lc_global_vars cfg) kf in let max_id := max_id_func (lc_global_vars cfg) kf in let S := is_scalar_local_block e mem_vars max_id in
    lower_clight_function cfg entry_env kf = VOk f -> check_cfg_fixpoint_rel f init_st plans callees inv = VOk tt ->
    machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
    env_blocks_disjoint ge e -> lc_pure_externs cfg = nil -> lc_verified_callees cfg = nil ->
    mb_injective mb -> gamma_rel_state mb bs m0 le_cfg0 init_st -> mem_bounds_ok bs m0 ->
    lower_env_rel ge e mem_vars max_id le_cl0 le_cfg0 m0 -> no_scalar_ptr_env S le_cfg0 -> no_scalar_ptr_mem S m0 ->
    exec_stmt_loads_defined fe ge e mem_vars le_cl0 m0 (kf_body kf) tr le_cl' m_cl' out ->
    clight_safety_postcondition fe ge e f mem_vars max_id inv mb bs le_cfg0 m0 le_cl' m_cl' out.
Proof. intros fe ge e cfg entry_env kf f init_st plans callees inv mb bs le_cl0 le_cfg0 m0 tr le_cl' m_cl' out mem_vars max_id S Hlf Hchk Hmd Hce Hed Hpe Hvc Hinj Hg0 Hm0 Hrel0 Hle0 Hmem0 Hexec.
  pose proof (lower_clight_function_pure _ _ _ _ Hlf) as Hfp; unfold lower_clight_function in Hlf; fold mem_vars in Hlf.
  destruct (lower_stmt cfg mem_vars 0 1 None None (kf_body kf) (mk_lower_state 2 (fresh_tmp_base (lc_global_vars cfg) kf) [mk_cfg_node 1 CIReturnVoid])) as [st'|] eqn:Elo; [|discriminate]; cbn [vbind] in Hlf; injection Hlf as <-.
  assert (Hnt : 2 * max_id + 2 <= ls_next_tmp (mk_lower_state 2 (fresh_tmp_base (lc_global_vars cfg) kf) [mk_cfg_node 1 CIReturnVoid])) by (unfold fresh_tmp_base, max_id; simpl; lia).
  destruct (lower_stmt_exec_sound_defined fe ge e _ cfg mem_vars max_id 0 1 None None (kf_body kf) _ st' le_cl0 le_cfg0 m0 m0 tr le_cl' m_cl' out
              Hfp Hmd Hce Hed Hpe Hvc (max_id_func_body_le _ _) Hnt Hrel0 (mem_equiv_addr_refl S m0) Hle0 Hmem0 Elo (fun nd H => H) Hexec) as [pc_end [le_cfg' [m_cfg' [Hr [Ho [Hrel' [Heq' _]]]]]]].
  assert (Hna : cfg_has_no_alloc (mk_cfg_func 0 entry_env (ls_nodes st'))).
  { intros nd Hin; pose proof (proj1 (Forall_forall cfg_node_pure _) Hfp nd Hin) as Hp; unfold cfg_node_pure, cfg_instr_pure in Hp; destruct (cn_instr nd); exact Hp || exact I. }
  split.
  - destruct (proj1 (check_cfg_fixpoint_rel_no_alloc_sound fe ge e _ init_st plans callees inv mb bs le_cfg0 m0 pc_end le_cfg' m_cfg' Hinj Hna Hchk Hg0 Hm0 Hr)) as [st_end [Elu [Hg' Hmb']]].
    exists pc_end, le_cfg', m_cfg', st_end; split5; [exact Hr | exact Ho | exact Hrel' | exact Heq' | split3; [exact Elu | exact Hg' | exact Hmb']].
  - intros pc le_cfg m_cfg Hrc; destruct (check_cfg_fixpoint_rel_no_alloc_sound fe ge e _ init_st plans callees inv mb bs le_cfg0 m0 pc le_cfg m_cfg Hinj Hna Hchk Hg0 Hm0 Hrc) as [_ [Hld [Hst Hsw]]]; split3; [| exact Hst | exact Hsw].
    intros dst ptr elem_ty next vptr Hin Hev; destruct (Hld dst ptr elem_ty next vptr Hin Hev) as [b [ofs [vl [Hv [Hva Hml]]]]].
    exists b, ofs, vl; split4; [exact Hv | exact Hva | exact Hml | intros m_cl Heqm Hns; split; [exact (proj2 (mem_equiv_addr_valid_access S m_cl m_cfg _ b _ Readable Heqm Hns) Hva) | rewrite (mem_equiv_addr_load S m_cl m_cfg _ b _ Heqm Hns); exact Hml]].
Qed.

Theorem lower_and_check_clight_safety :
  forall fe ge e cfg entry_env kf f init_st plans callees inv mb bs le_cl0 le_cfg0 m0 tr le_cl' m_cl' out,
    let mem_vars := collect_mem_vars (lc_global_vars cfg) kf in let max_id := max_id_func (lc_global_vars cfg) kf in let S := is_scalar_local_block e mem_vars max_id in
    lower_clight_function cfg entry_env kf = VOk f -> check_cfg_fixpoint_rel f init_st plans callees inv = VOk tt ->
    machdep_ok_lp64 (lc_machdep cfg) -> check_composite_env (lc_composites cfg) (Clight.genv_cenv ge) = VOk tt ->
    env_blocks_disjoint ge e -> lc_pure_externs cfg = nil -> lc_verified_callees cfg = nil ->
    mb_injective mb -> gamma_rel_state mb bs m0 le_cfg0 init_st -> mem_bounds_ok bs m0 ->
    lower_env_rel ge e mem_vars max_id le_cl0 le_cfg0 m0 -> no_scalar_ptr_env S le_cfg0 -> no_scalar_ptr_mem S m0 ->
    mem_concrete_outside S m0 -> stmt_no_ptr_mem_store mem_vars (kf_body kf) = true ->
    ClightBigstep.exec_stmt fe ge e le_cl0 m0 (to_clight_stmt (kf_body kf)) tr le_cl' m_cl' out ->
    clight_safety_postcondition fe ge e f mem_vars max_id inv mb bs le_cfg0 m0 le_cl' m_cl' out.
Proof. intros fe ge e cfg entry_env kf f init_st plans callees inv mb bs le_cl0 le_cfg0 m0 tr le_cl' m_cl' out mem_vars max_id S Hlf Hchk Hmd Hce Hed Hpe Hvc Hinj Hg0 Hm0 Hrel0 Hle0 Hmem0 Hconc Hnp Hexec.
  pose proof Hlf as Hlf0; unfold lower_clight_function in Hlf0; fold mem_vars in Hlf0.
  destruct (lower_stmt cfg mem_vars 0 1 None None (kf_body kf) (mk_lower_state 2 (fresh_tmp_base (lc_global_vars cfg) kf) [mk_cfg_node 1 CIReturnVoid])) as [st'|] eqn:Elo; [|discriminate].
  assert (Hnt : 2 * max_id + 2 <= ls_next_tmp (mk_lower_state 2 (fresh_tmp_base (lc_global_vars cfg) kf) [mk_cfg_node 1 CIReturnVoid])) by (unfold fresh_tmp_base, max_id; simpl; lia).
  destruct (exec_stmt_concrete_mem_defined fe ge e mem_vars cfg max_id le_cl0 m0 (to_clight_stmt (kf_body kf)) tr le_cl' m_cl' out Hexec (kf_body kf) le_cfg0 eq_refl
              Hmd Hce Hed (max_id_func_body_le _ _) (or_introl (ex_intro _ 0 (ex_intro _ 1 (ex_intro _ None (ex_intro _ None (ex_intro _ _ (ex_intro _ st' (conj Hnt Elo)))))))) Hnp Hrel0 Hle0 Hmem0 Hconc) as [Hdef _].
  eapply lower_and_check_clight_safety_defined; eassumption. Qed.
