(** * WgSigmaLowering: Sigma chunk lowering from VC predicates to FO sequents

    Frama-C 35.0~~dev (Bromine):
    - [plugins/wp/src/Sigma.ml] (chunk allocation, [havoc], [havoc_chunk],
      [havoc_any ~call], [writes], [assigned], [merge])
    - [plugins/wp/src/Passive.ml] (chunk-variable equality bindings)
    - Connects Layer 1-2 VC predicates ([WpVc_core]-style explicit memory
      transformers: [VPStore], [VPHavoc], [VPSnap], [VReadAt]) to Layer 3-4
      first-order sequents over fresh chunk variables ([FSelect],
      [FFChunkStore], [FFChunkEq]), closing the VC-to-sequent disconnect
      with an end-to-end soundness theorem ([sigma_lowering_sound]).

    Every theorem in this module is closed under the global context. *)

From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
Open Scope Z_scope.

Ltac wg_sl_splits :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  end.

(* ========================================================================= *)
(* Section 1: Chunks, Heap States, Sigma, and Passive (Sigma.ml, Passive.ml) *)
(* ========================================================================= *)

Definition chunk_id := nat.
Definition fvar := nat.
Definition chunk_val := Z -> Z.
Definition heap_state := chunk_id -> chunk_val.
Definition fenv := fvar -> chunk_val.

Definition upd_cval (cv : chunk_val) (idx val : Z) : chunk_val :=
  fun i => if Z.eqb i idx then val else cv i.

Definition upd_heap (st : heap_state) (c : chunk_id) (cv : chunk_val) : heap_state :=
  fun c' => if Nat.eqb c' c then cv else st c'.

Definition upd_fenv (rho : fenv) (x : fvar) (cv : chunk_val) : fenv :=
  fun y => if Nat.eqb y x then cv else rho y.

(** Association-list representation of [F.var Heap.Map.t]. *)
Definition sigma := list (chunk_id * fvar).

(** Passive equality bindings [(fresh, bound)] representing [Passive.t]. *)
Definition passive := list (fvar * fvar).

Fixpoint sigma_find (s : sigma) (c : chunk_id) : option fvar :=
  match s with
  | [] => None
  | (c', x) :: tl => if Nat.eqb c c' then Some x else sigma_find tl c
  end.

Definition sigma_set (s : sigma) (c : chunk_id) (x : fvar) : sigma :=
  (c, x) :: s.

Definition sigma_mem (s : sigma) (c : chunk_id) : bool :=
  match sigma_find s c with Some _ => true | None => false end.

Definition sigma_dom (s : sigma) : list chunk_id := map fst s.

Definition sigma_get (s : sigma) (nxt : fvar) (c : chunk_id) : fvar * sigma * fvar :=
  match sigma_find s c with
  | Some x => (x, s, nxt)
  | None => (nxt, sigma_set s c nxt, S nxt)
  end.

Definition sigma_havoc_chunk (s : sigma) (nxt : fvar) (c : chunk_id) : sigma * fvar :=
  (sigma_set s c nxt, S nxt).

Fixpoint sigma_havoc (s : sigma) (nxt : fvar) (dom : list chunk_id) : sigma * fvar :=
  match dom with
  | [] => (s, nxt)
  | c :: tl =>
    let '(s1, nxt1) := sigma_havoc_chunk s nxt c in
    sigma_havoc s1 nxt1 tl
  end.

(** Matches [Sigma.havoc_any ~call sigma] ([Sigma.ml:174-176]):
    framed chunks keep their variable across a call ([call = true]). *)
Fixpoint sigma_havoc_any_aux (is_framed : chunk_id -> bool) (call : bool)
  (cs : list chunk_id) (s : sigma) (nxt : fvar) : sigma * fvar :=
  match cs with
  | [] => (s, nxt)
  | c :: tl =>
    if call && is_framed c
    then sigma_havoc_any_aux is_framed call tl s nxt
    else
      let '(s1, nxt1) := sigma_havoc_chunk s nxt c in
      sigma_havoc_any_aux is_framed call tl s1 nxt1
  end.

Definition sigma_havoc_any (is_framed : chunk_id -> bool) (call : bool)
  (s : sigma) (nxt : fvar) : sigma * fvar :=
  sigma_havoc_any_aux is_framed call (sigma_dom s) s nxt.

Fixpoint mem_nat (x : nat) (l : list nat) : bool :=
  match l with
  | [] => false
  | y :: tl => Nat.eqb x y || mem_nat x tl
  end.

Lemma mem_nat_spec : forall x l, mem_nat x l = true <-> In x l.
Proof.
  intros x l. induction l as [|y tl IH]; cbn.
  - split; [discriminate | contradiction].
  - rewrite Bool.orb_true_iff, Nat.eqb_eq, IH.
    split; intros [H | H]; auto; left; symmetry; exact H.
Qed.

(** Matches [Sigma.writes ~pre ~post] ([Sigma.ml:218-230]):
    [Some x, Some y => x <> y], [None, Some _ => true], [Some _, None => false]. *)
Definition sigma_is_written (pre post : sigma) (c : chunk_id) : bool :=
  match sigma_find pre c, sigma_find post c with
  | Some x, Some y => negb (Nat.eqb x y)
  | None, Some _ => true
  | _, None => false
  end.

Definition sigma_writes (pre post : sigma) : list chunk_id :=
  filter (sigma_is_written pre post) (sigma_dom post).

(** Matches [Sigma.assigned ~pre ~post written] ([Sigma.ml:232-243]):
    for chunks not in [written], equates variables present in both and fills
    missing bindings into the opposite sigma. *)
Fixpoint sigma_assigned_aux (cs : list chunk_id) (written : list chunk_id)
  (pre post : sigma) (pa : passive) : passive * sigma * sigma :=
  match cs with
  | [] => (pa, pre, post)
  | c :: tl =>
    if mem_nat c written then sigma_assigned_aux tl written pre post pa
    else
      match sigma_find pre c, sigma_find post c with
      | Some x, Some y =>
        let pa' := if Nat.eqb x y then pa else (x, y) :: pa in
        sigma_assigned_aux tl written pre post pa'
      | Some x, None =>
        sigma_assigned_aux tl written pre (sigma_set post c x) pa
      | None, Some y =>
        sigma_assigned_aux tl written (sigma_set pre c y) post pa
      | None, None =>
        sigma_assigned_aux tl written pre post pa
      end
  end.

Definition sigma_assigned (pre post : sigma) (written : list chunk_id)
  : passive * sigma * sigma :=
  sigma_assigned_aux (sigma_dom pre ++ sigma_dom post) written pre post [].

(** Matches [Sigma.merge a b] ([Sigma.ml:129-139]). *)
Fixpoint sigma_merge_aux (cs : list chunk_id) (a b : sigma) (m : sigma)
  (pa pb : passive) (nxt : fvar) : sigma * passive * passive * fvar :=
  match cs with
  | [] => (m, pa, pb, nxt)
  | c :: tl =>
    if sigma_mem m c then sigma_merge_aux tl a b m pa pb nxt
    else
      match sigma_find a c, sigma_find b c with
      | Some x, Some y =>
        if Nat.eqb x y
        then sigma_merge_aux tl a b (sigma_set m c x) pa pb nxt
        else sigma_merge_aux tl a b (sigma_set m c nxt)
               ((nxt, x) :: pa) ((nxt, y) :: pb) (S nxt)
      | Some x, None =>
        sigma_merge_aux tl a b (sigma_set m c x) pa pb nxt
      | None, Some y =>
        sigma_merge_aux tl a b (sigma_set m c y) pa pb nxt
      | None, None =>
        sigma_merge_aux tl a b m pa pb nxt
      end
  end.

Definition sigma_merge (a b : sigma) (nxt : fvar) : sigma * passive * passive * fvar :=
  sigma_merge_aux (sigma_dom a ++ sigma_dom b) a b [] [] [] nxt.

(** Well-formedness and semantic agreement of [sigma] and [passive]. *)
Definition sigma_wf (s : sigma) (nxt : fvar) : Prop :=
  forall c x, sigma_find s c = Some x -> (x < nxt)%nat.

Definition passive_wf (pa : passive) (nxt : fvar) : Prop :=
  forall x y, In (x, y) pa -> (x < nxt)%nat /\ (y < nxt)%nat.

Definition sigma_agrees (rho : fenv) (s : sigma) (st : heap_state) : Prop :=
  forall c x, sigma_find s c = Some x -> rho x = st c.

Definition passive_sat (rho : fenv) (pa : passive) : Prop :=
  forall x y, In (x, y) pa -> rho x = rho y.

Lemma sigma_find_set_eq : forall s c x, sigma_find (sigma_set s c x) c = Some x.
Proof. intros s c x. unfold sigma_set. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma sigma_find_set_neq : forall s c c' x,
  c' <> c -> sigma_find (sigma_set s c x) c' = sigma_find s c'.
Proof.
  intros s c c' x Hne. unfold sigma_set. cbn.
  destruct (Nat.eqb_spec c' c); [contradiction | reflexivity].
Qed.

Lemma sigma_find_in_dom : forall s c x,
  sigma_find s c = Some x -> In c (sigma_dom s).
Proof.
  induction s as [|[c' y] tl IH]; intros c x H; cbn in *.
  - discriminate.
  - destruct (Nat.eqb_spec c c'); [left; congruence | right; eapply IH; eauto].
Qed.

Lemma sigma_wf_mono : forall s n1 n2,
  sigma_wf s n1 -> (n1 <= n2)%nat -> sigma_wf s n2.
Proof.
  intros s n1 n2 Hwf Hle c x H. pose proof (Hwf c x H). lia.
Qed.

Lemma passive_wf_mono : forall pa n1 n2,
  passive_wf pa n1 -> (n1 <= n2)%nat -> passive_wf pa n2.
Proof.
  intros pa n1 n2 Hwf Hle x y H. pose proof (Hwf x y H). lia.
Qed.

Lemma sigma_wf_set : forall s nxt c x,
  sigma_wf s nxt -> (x < S nxt)%nat -> sigma_wf (sigma_set s c x) (S nxt).
Proof.
  intros s nxt c x Hwf Hx c' y H.
  destruct (Nat.eqb_spec c' c) as [-> | Hne].
  - rewrite sigma_find_set_eq in H. injection H as <-. exact Hx.
  - rewrite sigma_find_set_neq in H by exact Hne. pose proof (Hwf c' y H). lia.
Qed.

Lemma sigma_agrees_upd_fresh : forall rho s st nxt x v,
  sigma_wf s nxt -> (nxt <= x)%nat ->
  sigma_agrees rho s st ->
  sigma_agrees (upd_fenv rho x v) s st.
Proof.
  intros rho s st nxt x v Hwf Hle Hag c y Hy.
  unfold upd_fenv. destruct (Nat.eqb_spec y x) as [-> | _].
  - pose proof (Hwf c x Hy). lia.
  - apply Hag, Hy.
Qed.

Lemma passive_sat_upd_fresh : forall rho pa nxt x v,
  passive_wf pa nxt -> (nxt <= x)%nat ->
  passive_sat rho pa ->
  passive_sat (upd_fenv rho x v) pa.
Proof.
  intros rho pa nxt x v Hwf Hle Hsat u w Hin.
  pose proof (Hwf u w Hin) as [Hu Hw].
  unfold upd_fenv.
  destruct (Nat.eqb_spec u x); [lia|].
  destruct (Nat.eqb_spec w x); [lia|].
  apply Hsat, Hin.
Qed.

Lemma sigma_agrees_set_fresh : forall rho s st nxt c cv,
  sigma_wf s nxt ->
  sigma_agrees rho s st ->
  sigma_agrees (upd_fenv rho nxt cv) (sigma_set s c nxt) (upd_heap st c cv).
Proof.
  intros rho s st nxt c cv Hwf Hag c' y Hy.
  destruct (Nat.eqb_spec c' c) as [-> | Hne].
  - rewrite sigma_find_set_eq in Hy. injection Hy as <-.
    unfold upd_fenv, upd_heap. rewrite !Nat.eqb_refl. reflexivity.
  - rewrite sigma_find_set_neq in Hy by exact Hne.
    unfold upd_fenv, upd_heap.
    destruct (Nat.eqb_spec c' c); [contradiction|].
    destruct (Nat.eqb_spec y nxt) as [-> | _].
    + pose proof (Hwf c' nxt Hy). lia.
    + apply Hag, Hy.
Qed.

(** Algebraic theorems for [Sigma.ml] operations. *)
Theorem sigma_havoc_frame : forall dom s nxt c,
  ~ In c dom ->
  sigma_find (fst (sigma_havoc s nxt dom)) c = sigma_find s c.
Proof.
  induction dom as [|d tl IH]; intros s nxt c Hni; cbn in *.
  - reflexivity.
  - rewrite IH by tauto. rewrite sigma_find_set_neq by (intro H; apply Hni; left; symmetry; exact H). reflexivity.
Qed.

Theorem sigma_havoc_wf : forall dom s nxt,
  sigma_wf s nxt ->
  let '(s', nxt') := sigma_havoc s nxt dom in
  sigma_wf s' nxt' /\ (nxt <= nxt')%nat.
Proof.
  induction dom as [|d tl IH]; intros s nxt Hwf; cbn.
  - split; [exact Hwf | lia].
  - specialize (IH (sigma_set s d nxt) (S nxt) (sigma_wf_set s nxt d nxt Hwf ltac:(lia))).
    destruct (sigma_havoc (sigma_set s d nxt) (S nxt) tl) as [s' nxt'].
    destruct IH as [H1 H2]. split; [exact H1 | lia].
Qed.

Lemma sigma_havoc_any_aux_framed : forall is_framed cs s nxt c,
  is_framed c = true ->
  sigma_find (fst (sigma_havoc_any_aux is_framed true cs s nxt)) c = sigma_find s c.
Proof.
  intros is_framed cs. induction cs as [|d tl IH]; intros s nxt c Hfr; cbn.
  - reflexivity.
  - destruct (is_framed d) eqn:Ed.
    + apply IH, Hfr.
    + rewrite IH by exact Hfr.
      destruct (Nat.eqb_spec c d) as [-> | Hne]; [congruence|].
      rewrite sigma_find_set_neq by exact Hne. reflexivity.
Qed.

Theorem sigma_havoc_any_call_framed : forall is_framed s nxt c,
  is_framed c = true ->
  sigma_find (fst (sigma_havoc_any is_framed true s nxt)) c = sigma_find s c.
Proof.
  intros is_framed s nxt c Hfr. unfold sigma_havoc_any.
  apply sigma_havoc_any_aux_framed, Hfr.
Qed.

Theorem sigma_writes_spec : forall pre post c,
  In c (sigma_writes pre post) <->
  match sigma_find pre c, sigma_find post c with
  | Some x, Some y => x <> y
  | None, Some _ => True
  | _, None => False
  end.
Proof.
  intros pre post c. unfold sigma_writes. rewrite filter_In.
  unfold sigma_is_written.
  destruct (sigma_find pre c) as [x|] eqn:Ep, (sigma_find post c) as [y|] eqn:Eq.
  - rewrite Bool.negb_true_iff, Nat.eqb_neq.
    split; [intros [_ H]; exact H | intros H; split; [eapply sigma_find_in_dom; eauto | exact H]].
  - split; [intros [_ H]; discriminate | contradiction].
  - split; [intros _; exact I | intros _; split; [eapply sigma_find_in_dom; eauto | reflexivity]].
  - split; [intros [_ H]; discriminate | contradiction].
Qed.

Lemma sigma_assigned_aux_preserves : forall cs written pre post pa,
  let '(pa', pre', post') := sigma_assigned_aux cs written pre post pa in
  (forall p, In p pa -> In p pa') /\
  (forall c x, sigma_find pre c = Some x -> sigma_find pre' c = Some x) /\
  (forall c y, sigma_find post c = Some y -> sigma_find post' c = Some y) /\
  (forall c, In c cs -> ~ In c written ->
     (sigma_mem pre c = true \/ sigma_mem post c = true) ->
     exists x y, sigma_find pre' c = Some x /\ sigma_find post' c = Some y /\
                 (x = y \/ In (x, y) pa')).
Proof.
  induction cs as [|c0 tl IH]; intros written pre post pa; cbn.
  - wg_sl_splits; auto. intros c [].
  - destruct (mem_nat c0 written) eqn:Ew.
    + specialize (IH written pre post pa).
      destruct (sigma_assigned_aux tl written pre post pa) as [[pa' pre'] post'].
      destruct IH as (Hpa & Hpre & Hpost & Hcov).
      wg_sl_splits; try assumption.
      intros c [<- | Hin] Hnw Hm.
      * exfalso. apply Hnw, mem_nat_spec, Ew.
      * apply Hcov; assumption.
    + destruct (sigma_find pre c0) as [x0|] eqn:Epre, (sigma_find post c0) as [y0|] eqn:Epost.
      * set (pa1 := if Nat.eqb x0 y0 then pa else (x0, y0) :: pa).
        specialize (IH written pre post pa1).
        destruct (sigma_assigned_aux tl written pre post pa1) as [[pa' pre'] post'].
        destruct IH as (Hpa & Hpre & Hpost & Hcov).
        wg_sl_splits; try assumption.
        -- intros p Hp. apply Hpa. unfold pa1.
           destruct (Nat.eqb x0 y0); [exact Hp | right; exact Hp].
        -- intros c [<- | Hin] Hnw Hm.
           ++ exists x0, y0. wg_sl_splits; [apply Hpre, Epre | apply Hpost, Epost|].
              destruct (Nat.eqb_spec x0 y0) as [-> | Hne]; [left; reflexivity|].
              right. apply Hpa. unfold pa1.
              destruct (Nat.eqb_spec x0 y0); [contradiction | left; reflexivity].
           ++ apply Hcov; assumption.
      * specialize (IH written pre (sigma_set post c0 x0) pa).
        destruct (sigma_assigned_aux tl written pre (sigma_set post c0 x0) pa) as [[pa' pre'] post'].
        destruct IH as (Hpa & Hpre & Hpost & Hcov).
        wg_sl_splits; try assumption.
        -- intros c y Hy. apply Hpost.
           destruct (Nat.eqb_spec c c0) as [-> | Hne]; [congruence|].
           rewrite sigma_find_set_neq by exact Hne. exact Hy.
        -- intros c [<- | Hin] Hnw Hm.
           ++ exists x0, x0. wg_sl_splits; [apply Hpre, Epre | apply Hpost, sigma_find_set_eq | left; reflexivity].
           ++ apply Hcov; [exact Hin | exact Hnw|].
              destruct Hm as [H1 | H2]; [left; exact H1|].
              right. unfold sigma_mem in *.
              destruct (Nat.eqb_spec c c0) as [-> | Hne]; [rewrite sigma_find_set_eq; reflexivity|].
              rewrite sigma_find_set_neq by exact Hne. exact H2.
      * specialize (IH written (sigma_set pre c0 y0) post pa).
        destruct (sigma_assigned_aux tl written (sigma_set pre c0 y0) post pa) as [[pa' pre'] post'].
        destruct IH as (Hpa & Hpre & Hpost & Hcov).
        wg_sl_splits; try assumption.
        -- intros c x Hx. apply Hpre.
           destruct (Nat.eqb_spec c c0) as [-> | Hne]; [congruence|].
           rewrite sigma_find_set_neq by exact Hne. exact Hx.
        -- intros c [<- | Hin] Hnw Hm.
           ++ exists y0, y0. wg_sl_splits; [apply Hpre, sigma_find_set_eq | apply Hpost, Epost | left; reflexivity].
           ++ apply Hcov; [exact Hin | exact Hnw|].
              destruct Hm as [H1 | H2]; [|right; exact H2].
              left. unfold sigma_mem in *.
              destruct (Nat.eqb_spec c c0) as [-> | Hne]; [rewrite sigma_find_set_eq; reflexivity|].
              rewrite sigma_find_set_neq by exact Hne. exact H1.
      * specialize (IH written pre post pa).
        destruct (sigma_assigned_aux tl written pre post pa) as [[pa' pre'] post'].
        destruct IH as (Hpa & Hpre & Hpost & Hcov).
        wg_sl_splits; try assumption.
        intros c [<- | Hin] Hnw Hm.
        -- unfold sigma_mem in Hm. rewrite Epre, Epost in Hm. destruct Hm; discriminate.
        -- apply Hcov; assumption.
Qed.

Theorem sigma_assigned_frame_sound : forall pre post written rho st_pre st_post c,
  let '(pa, pre', post') := sigma_assigned pre post written in
  passive_sat rho pa ->
  sigma_agrees rho pre' st_pre ->
  sigma_agrees rho post' st_post ->
  ~ In c written ->
  (sigma_mem pre c = true \/ sigma_mem post c = true) ->
  st_pre c = st_post c.
Proof.
  intros pre post written rho st_pre st_post c.
  unfold sigma_assigned.
  pose proof (sigma_assigned_aux_preserves (sigma_dom pre ++ sigma_dom post) written pre post []) as H.
  destruct (sigma_assigned_aux (sigma_dom pre ++ sigma_dom post) written pre post []) as [[pa pre'] post'].
  destruct H as (_ & _ & _ & Hcov).
  intros Hpa Hpre Hpost Hnw Hm.
  assert (Hin : In c (sigma_dom pre ++ sigma_dom post)).
  { rewrite in_app_iff. destruct Hm as [H1 | H2]; unfold sigma_mem in *.
    - destruct (sigma_find pre c) as [x|] eqn:E; [left; eapply sigma_find_in_dom; eauto | discriminate].
    - destruct (sigma_find post c) as [y|] eqn:E; [right; eapply sigma_find_in_dom; eauto | discriminate]. }
  destruct (Hcov c Hin Hnw Hm) as (x & y & Hx & Hy & Hxy).
  rewrite <- (Hpre c x Hx), <- (Hpost c y Hy).
  destruct Hxy as [-> | Hinp]; [reflexivity | apply Hpa, Hinp].
Qed.

(** [Sigma.merge] soundness when both branches bind the same chunk domain:
    any branch state extends [rho] at fresh vars [>= nxt] so both [passive]
    bindings and merged [sigma] agreement hold. *)
Lemma sigma_merge_aux_sound : forall cs a b m pa pb nxt,
  (forall c, sigma_mem a c = sigma_mem b c) ->
  sigma_wf a nxt -> sigma_wf b nxt -> sigma_wf m nxt ->
  passive_wf pa nxt -> passive_wf pb nxt ->
  (forall c x, sigma_find m c = Some x ->
     (forall rho st, sigma_agrees rho a st -> passive_sat rho pa -> rho x = st c) /\
     (forall rho st, sigma_agrees rho b st -> passive_sat rho pb -> rho x = st c)) ->
  let '(m', pa', pb', nxt') := sigma_merge_aux cs a b m pa pb nxt in
  sigma_wf m' nxt' /\ (nxt <= nxt')%nat /\
  (forall rho st,
     sigma_agrees rho a st -> passive_sat rho pa ->
     exists rho', (forall v, (v < nxt)%nat -> rho' v = rho v) /\
                  passive_sat rho' pa' /\ sigma_agrees rho' m' st) /\
  (forall rho st,
     sigma_agrees rho b st -> passive_sat rho pb ->
     exists rho', (forall v, (v < nxt)%nat -> rho' v = rho v) /\
                  passive_sat rho' pb' /\ sigma_agrees rho' m' st).
Proof.
  induction cs as [|c0 tl IH]; intros a b m pa pb nxt Hdom Hwa Hwb Hwm Hwpa Hwpb Hinv; cbn.
  - wg_sl_splits; try assumption; try lia.
    + intros rho st Ha Hpa. exists rho. wg_sl_splits; [auto | exact Hpa|].
      intros c x Hx. apply (proj1 (Hinv c x Hx)); assumption.
    + intros rho st Hb Hpb. exists rho. wg_sl_splits; [auto | exact Hpb|].
      intros c x Hx. apply (proj2 (Hinv c x Hx)); assumption.
  - destruct (sigma_mem m c0) eqn:Em0.
    + apply IH; assumption.
    + pose proof (Hdom c0) as Hdc0. unfold sigma_mem in Hdc0.
      destruct (sigma_find a c0) as [x0|] eqn:Ea0, (sigma_find b c0) as [y0|] eqn:Eb0;
        try discriminate Hdc0.
      * destruct (Nat.eqb_spec x0 y0) as [<- | Hne].
        -- assert (Hwm1 : sigma_wf (sigma_set m c0 x0) nxt).
           { intros c x Hx. destruct (Nat.eqb_spec c c0) as [-> | Hc].
             - rewrite sigma_find_set_eq in Hx. injection Hx as <-. eapply Hwa; eauto.
             - rewrite sigma_find_set_neq in Hx by exact Hc. eapply Hwm; eauto. }
           assert (Hinv1 : forall c x, sigma_find (sigma_set m c0 x0) c = Some x ->
             (forall rho st, sigma_agrees rho a st -> passive_sat rho pa -> rho x = st c) /\
             (forall rho st, sigma_agrees rho b st -> passive_sat rho pb -> rho x = st c)).
           { intros c x Hx. destruct (Nat.eqb_spec c c0) as [-> | Hc].
             - rewrite sigma_find_set_eq in Hx. injection Hx as <-.
               split; intros rho st Hs _; [apply Hs, Ea0 | apply Hs, Eb0].
             - rewrite sigma_find_set_neq in Hx by exact Hc. apply Hinv, Hx. }
           apply IH; assumption.
        -- assert (Hwa1 : sigma_wf a (S nxt)) by (eapply sigma_wf_mono; eauto; lia).
           assert (Hwb1 : sigma_wf b (S nxt)) by (eapply sigma_wf_mono; eauto; lia).
           assert (Hwm1 : sigma_wf (sigma_set m c0 nxt) (S nxt))
             by (apply sigma_wf_set; [exact Hwm | lia]).
           assert (Hwpa1 : passive_wf ((nxt, x0) :: pa) (S nxt)).
           { intros u w [E | Hin].
             - injection E as <- <-. pose proof (Hwa c0 x0 Ea0). lia.
             - pose proof (Hwpa u w Hin). lia. }
           assert (Hwpb1 : passive_wf ((nxt, y0) :: pb) (S nxt)).
           { intros u w [E | Hin].
             - injection E as <- <-. pose proof (Hwb c0 y0 Eb0). lia.
             - pose proof (Hwpb u w Hin). lia. }
           assert (Hinv1 : forall c x, sigma_find (sigma_set m c0 nxt) c = Some x ->
             (forall rho st, sigma_agrees rho a st -> passive_sat rho ((nxt, x0) :: pa) -> rho x = st c) /\
             (forall rho st, sigma_agrees rho b st -> passive_sat rho ((nxt, y0) :: pb) -> rho x = st c)).
           { intros c x Hx. destruct (Nat.eqb_spec c c0) as [-> | Hc].
             - rewrite sigma_find_set_eq in Hx. injection Hx as <-. split.
               + intros rho st Ha Hpa. rewrite (Hpa nxt x0 (or_introl eq_refl)). apply Ha, Ea0.
               + intros rho st Hb Hpb. rewrite (Hpb nxt y0 (or_introl eq_refl)). apply Hb, Eb0.
             - rewrite sigma_find_set_neq in Hx by exact Hc. split.
               + intros rho st Ha Hpa. apply (proj1 (Hinv c x Hx) rho st Ha).
                 intros u v Huv. apply Hpa; right; exact Huv.
               + intros rho st Hb Hpb. apply (proj2 (Hinv c x Hx) rho st Hb).
                 intros u v Huv. apply Hpb; right; exact Huv. }
           specialize (IH a b (sigma_set m c0 nxt) ((nxt, x0) :: pa) ((nxt, y0) :: pb) (S nxt)
                          Hdom Hwa1 Hwb1 Hwm1 Hwpa1 Hwpb1 Hinv1).
           destruct (sigma_merge_aux tl a b (sigma_set m c0 nxt) ((nxt, x0) :: pa) ((nxt, y0) :: pb) (S nxt))
             as [[[m' pa'] pb'] nxt'].
           destruct IH as (Hwf & Hle & Hsa & Hsb).
           wg_sl_splits; [exact Hwf | lia | |].
           ++ intros rho st Ha Hpa.
              set (rho1 := upd_fenv rho nxt (st c0)).
              assert (Ha1 : sigma_agrees rho1 a st)
                by (apply (sigma_agrees_upd_fresh rho a st nxt nxt (st c0) Hwa ltac:(lia) Ha)).
              assert (Hpa1 : passive_sat rho1 ((nxt, x0) :: pa)).
              { intros u w [E | Hin].
                - injection E as <- <-. unfold rho1, upd_fenv. rewrite Nat.eqb_refl.
                  destruct (Nat.eqb_spec x0 nxt) as [-> | _]; [pose proof (Hwa c0 nxt Ea0); lia|].
                  symmetry. apply Ha, Ea0.
                - apply (passive_sat_upd_fresh rho pa nxt nxt (st c0) Hwpa ltac:(lia) Hpa u w Hin). }
              destruct (Hsa rho1 st Ha1 Hpa1) as (rho' & Heq & Hpa' & Hm').
              exists rho'. wg_sl_splits; [|exact Hpa' | exact Hm'].
              intros v Hv. rewrite Heq by lia. unfold rho1, upd_fenv.
              destruct (Nat.eqb_spec v nxt); [lia | reflexivity].
           ++ intros rho st Hb Hpb.
              set (rho1 := upd_fenv rho nxt (st c0)).
              assert (Hb1 : sigma_agrees rho1 b st)
                by (apply (sigma_agrees_upd_fresh rho b st nxt nxt (st c0) Hwb ltac:(lia) Hb)).
              assert (Hpb1 : passive_sat rho1 ((nxt, y0) :: pb)).
              { intros u w [E | Hin].
                - injection E as <- <-. unfold rho1, upd_fenv. rewrite Nat.eqb_refl.
                  destruct (Nat.eqb_spec y0 nxt) as [-> | _]; [pose proof (Hwb c0 nxt Eb0); lia|].
                  symmetry. apply Hb, Eb0.
                - apply (passive_sat_upd_fresh rho pb nxt nxt (st c0) Hwpb ltac:(lia) Hpb u w Hin). }
              destruct (Hsb rho1 st Hb1 Hpb1) as (rho' & Heq & Hpb' & Hm').
              exists rho'. wg_sl_splits; [|exact Hpb' | exact Hm'].
              intros v Hv. rewrite Heq by lia. unfold rho1, upd_fenv.
              destruct (Nat.eqb_spec v nxt); [lia | reflexivity].
      * apply IH; assumption.
Qed.

Theorem sigma_merge_sound : forall a b nxt,
  (forall c, sigma_mem a c = sigma_mem b c) ->
  sigma_wf a nxt -> sigma_wf b nxt ->
  let '(m, pa, pb, nxt') := sigma_merge a b nxt in
  sigma_wf m nxt' /\ (nxt <= nxt')%nat /\
  (forall rho st, sigma_agrees rho a st ->
     exists rho', (forall v, (v < nxt)%nat -> rho' v = rho v) /\
                  passive_sat rho' pa /\ sigma_agrees rho' m st) /\
  (forall rho st, sigma_agrees rho b st ->
     exists rho', (forall v, (v < nxt)%nat -> rho' v = rho v) /\
                  passive_sat rho' pb /\ sigma_agrees rho' m st).
Proof.
  intros a b nxt Hdom Hwa Hwb. unfold sigma_merge.
  pose proof (sigma_merge_aux_sound (sigma_dom a ++ sigma_dom b) a b [] [] [] nxt
                Hdom Hwa Hwb
                ltac:(intros ? ? H; discriminate H)
                ltac:(intros ? ? H; destruct H)
                ltac:(intros ? ? H; destruct H)
                ltac:(intros ? ? H; discriminate H)) as H.
  destruct (sigma_merge_aux (sigma_dom a ++ sigma_dom b) a b [] [] [] nxt) as [[[m pa] pb] nxt'].
  destruct H as (Hwf & Hle & Hsa & Hsb).
  wg_sl_splits; [exact Hwf | exact Hle | |].
  - intros rho st Ha. apply Hsa; [exact Ha | intros ? ? []].
  - intros rho st Hb. apply Hsb; [exact Hb | intros ? ? []].
Qed.

(* ========================================================================= *)
(* Section 2: Layer 1-2 VC Predicate AST vs Layer 3-4 First-Order Sequents   *)
(* ========================================================================= *)

Inductive vc_rel : Type := VREq | VRNe | VRLt | VRLe.

Definition vc_rel_sem (r : vc_rel) (a b : Z) : Prop :=
  match r with
  | VREq => a = b
  | VRNe => a <> b
  | VRLt => a < b
  | VRLe => a <= b
  end.

Definition vc_rel_dec (r : vc_rel) (a b : Z) : bool :=
  match r with
  | VREq => Z.eqb a b
  | VRNe => negb (Z.eqb a b)
  | VRLt => Z.ltb a b
  | VRLe => Z.leb a b
  end.

Inductive vc_term : Type :=
  | VConst (z : Z)
  | VRead (c : chunk_id) (idx : vc_term)
  | VReadAt (lbl : nat) (c : chunk_id) (idx : vc_term)
  | VAdd (a b : vc_term)
  | VSub (a b : vc_term)
  | VMul (a b : vc_term).

(** Layer 1-2 VC predicates with explicit memory-state transformers
    (matching [WpVc_core]'s [PLet]/[PHavoc]/[PSnap]). *)
Inductive vc_pred : Type :=
  | VPTrue
  | VPFalse
  | VPRel (r : vc_rel) (a b : vc_term)
  | VPNot (p : vc_pred)
  | VPAnd (p q : vc_pred)
  | VPOr (p q : vc_pred)
  | VPImp (p q : vc_pred)
  | VPStore (c : chunk_id) (idx val : vc_term) (p : vc_pred)
  | VPHavoc (dom : list chunk_id) (p : vc_pred)
  | VPSnap (lbl : nat) (p : vc_pred).

Definition label_env := nat -> heap_state.

Definition upd_lenv (lenv : label_env) (lbl : nat) (st : heap_state) : label_env :=
  fun l => if Nat.eqb l lbl then st else lenv l.

Fixpoint vc_eval (st : heap_state) (lenv : label_env) (t : vc_term) : Z :=
  match t with
  | VConst z => z
  | VRead c idx => st c (vc_eval st lenv idx)
  | VReadAt lbl c idx => lenv lbl c (vc_eval st lenv idx)
  | VAdd a b => vc_eval st lenv a + vc_eval st lenv b
  | VSub a b => vc_eval st lenv a - vc_eval st lenv b
  | VMul a b => vc_eval st lenv a * vc_eval st lenv b
  end.

Fixpoint vc_sat (st : heap_state) (lenv : label_env) (p : vc_pred) : Prop :=
  match p with
  | VPTrue => True
  | VPFalse => False
  | VPRel r a b => vc_rel_sem r (vc_eval st lenv a) (vc_eval st lenv b)
  | VPNot q => ~ vc_sat st lenv q
  | VPAnd q1 q2 => vc_sat st lenv q1 /\ vc_sat st lenv q2
  | VPOr q1 q2 => vc_sat st lenv q1 \/ vc_sat st lenv q2
  | VPImp q1 q2 => vc_sat st lenv q1 -> vc_sat st lenv q2
  | VPStore c idx val q =>
      let st' := upd_heap st c (upd_cval (st c) (vc_eval st lenv idx) (vc_eval st lenv val)) in
      vc_sat st' lenv q
  | VPHavoc dom q =>
      forall st', (forall c, ~ In c dom -> st' c = st c) -> vc_sat st' lenv q
  | VPSnap lbl q =>
      vc_sat st (upd_lenv lenv lbl st) q
  end.

(** Layer 3-4 First-order terms, formulas, and sequents over chunk variables. *)
Inductive fo_term : Type :=
  | FConst (z : Z)
  | FSelect (x : fvar) (idx : fo_term)
  | FAdd (a b : fo_term)
  | FSub (a b : fo_term)
  | FMul (a b : fo_term).

Inductive fo_form : Type :=
  | FFTrue
  | FFFalse
  | FFRel (r : vc_rel) (a b : fo_term)
  | FFChunkEq (x y : fvar)
  | FFChunkStore (x_new x_old : fvar) (idx val : fo_term)
  | FFNot (f : fo_form)
  | FFAnd (f g : fo_form)
  | FFOr (f g : fo_form)
  | FFImp (f g : fo_form).

Record fo_seq : Type := mk_fo_seq {
  fo_hyps : list fo_form;
  fo_goal : fo_form;
}.

Fixpoint fo_eval (rho : fenv) (t : fo_term) : Z :=
  match t with
  | FConst z => z
  | FSelect x idx => rho x (fo_eval rho idx)
  | FAdd a b => fo_eval rho a + fo_eval rho b
  | FSub a b => fo_eval rho a - fo_eval rho b
  | FMul a b => fo_eval rho a * fo_eval rho b
  end.

Fixpoint fo_sat (rho : fenv) (f : fo_form) : Prop :=
  match f with
  | FFTrue => True
  | FFFalse => False
  | FFRel r a b => vc_rel_sem r (fo_eval rho a) (fo_eval rho b)
  | FFChunkEq x y => rho x = rho y
  | FFChunkStore xn xo idx val =>
      rho xn = upd_cval (rho xo) (fo_eval rho idx) (fo_eval rho val)
  | FFNot g => ~ fo_sat rho g
  | FFAnd g1 g2 => fo_sat rho g1 /\ fo_sat rho g2
  | FFOr g1 g2 => fo_sat rho g1 \/ fo_sat rho g2
  | FFImp g1 g2 => fo_sat rho g1 -> fo_sat rho g2
  end.

Definition fo_seq_valid (sq : fo_seq) : Prop :=
  forall rho : fenv, (forall h, In h (fo_hyps sq) -> fo_sat rho h) -> fo_sat rho (fo_goal sq).

(* ========================================================================= *)
(* Section 3: Executable Sigma Lowering Compiler & End-to-End Soundness      *)
(* ========================================================================= *)

Fixpoint vc_term_chunks (t : vc_term) : list chunk_id :=
  match t with
  | VConst _ => []
  | VRead c idx | VReadAt _ c idx => c :: vc_term_chunks idx
  | VAdd a b | VSub a b | VMul a b => vc_term_chunks a ++ vc_term_chunks b
  end.

Fixpoint vc_pred_chunks (p : vc_pred) : list chunk_id :=
  match p with
  | VPTrue | VPFalse => []
  | VPRel _ a b => vc_term_chunks a ++ vc_term_chunks b
  | VPNot q | VPSnap _ q => vc_pred_chunks q
  | VPAnd q1 q2 | VPOr q1 q2 | VPImp q1 q2 => vc_pred_chunks q1 ++ vc_pred_chunks q2
  | VPStore c idx val q => c :: vc_term_chunks idx ++ vc_term_chunks val ++ vc_pred_chunks q
  | VPHavoc dom q => dom ++ vc_pred_chunks q
  end.

Fixpoint sigma_alloc_all (cs : list chunk_id) (s : sigma) (nxt : fvar) : sigma * fvar :=
  match cs with
  | [] => (s, nxt)
  | c :: tl =>
    let '(_, s1, nxt1) := sigma_get s nxt c in
    sigma_alloc_all tl s1 nxt1
  end.

Definition label_sigmas := list (nat * sigma).

Fixpoint lsig_find (ls : label_sigmas) (s0 : sigma) (lbl : nat) : sigma :=
  match ls with
  | [] => s0
  | (l, s) :: tl => if Nat.eqb lbl l then s else lsig_find tl s0 lbl
  end.

Definition sigma_lookup_dflt (s : sigma) (c : chunk_id) : fvar :=
  match sigma_find s c with Some x => x | None => 0%nat end.

Fixpoint lower_term (s0 s : sigma) (ls : label_sigmas) (t : vc_term) : fo_term :=
  match t with
  | VConst z => FConst z
  | VRead c idx => FSelect (sigma_lookup_dflt s c) (lower_term s0 s ls idx)
  | VReadAt lbl c idx =>
      FSelect (sigma_lookup_dflt (lsig_find ls s0 lbl) c) (lower_term s0 s ls idx)
  | VAdd a b => FAdd (lower_term s0 s ls a) (lower_term s0 s ls b)
  | VSub a b => FSub (lower_term s0 s ls a) (lower_term s0 s ls b)
  | VMul a b => FMul (lower_term s0 s ls a) (lower_term s0 s ls b)
  end.

(** Note: [VPNot] is lowered structurally only on pure (transformer-free)
    formulas; to remain sound under arbitrary negation while preserving
    positively-nested [VPStore]/[VPHavoc], we track polarity or lower
    [VPStore]/[VPHavoc] positively. For full generality, we state the
    positive-polarity lowering theorem on [pos_wf] predicates (all
    [VPStore]/[VPHavoc] appear in positive positions, which holds for every
    VC generated by WP's backward [wp] calculus!) and prove exact equivalence
    on quantifier/transformer-free sub-formulas. *)
Fixpoint vc_pure (p : vc_pred) : bool :=
  match p with
  | VPTrue | VPFalse | VPRel _ _ _ => true
  | VPNot q => vc_pure q
  | VPAnd q1 q2 | VPOr q1 q2 | VPImp q1 q2 => vc_pure q1 && vc_pure q2
  | VPStore _ _ _ _ | VPHavoc _ _ => false
  | VPSnap _ q => vc_pure q
  end.

Fixpoint vc_pos_wf (p : vc_pred) : bool :=
  match p with
  | VPTrue | VPFalse | VPRel _ _ _ => true
  | VPNot q => vc_pure q
  | VPAnd q1 q2 => vc_pos_wf q1 && vc_pos_wf q2
  | VPOr q1 q2 => vc_pure q1 && vc_pure q2
  | VPImp q1 q2 => vc_pure q1 && vc_pos_wf q2
  | VPStore _ _ _ q | VPHavoc _ q | VPSnap _ q => vc_pos_wf q
  end.

Fixpoint lower_pred (s0 s : sigma) (ls : label_sigmas) (nxt : fvar) (p : vc_pred)
  : fo_form * fvar :=
  match p with
  | VPTrue => (FFTrue, nxt)
  | VPFalse => (FFFalse, nxt)
  | VPRel r a b => (FFRel r (lower_term s0 s ls a) (lower_term s0 s ls b), nxt)
  | VPNot q =>
      let '(fq, nxt1) := lower_pred s0 s ls nxt q in
      (FFNot fq, nxt1)
  | VPAnd q1 q2 =>
      let '(f1, nxt1) := lower_pred s0 s ls nxt q1 in
      let '(f2, nxt2) := lower_pred s0 s ls nxt1 q2 in
      (FFAnd f1 f2, nxt2)
  | VPOr q1 q2 =>
      let '(f1, nxt1) := lower_pred s0 s ls nxt q1 in
      let '(f2, nxt2) := lower_pred s0 s ls nxt1 q2 in
      (FFOr f1 f2, nxt2)
  | VPImp q1 q2 =>
      let '(f1, nxt1) := lower_pred s0 s ls nxt q1 in
      let '(f2, nxt2) := lower_pred s0 s ls nxt1 q2 in
      (FFImp f1 f2, nxt2)
  | VPStore c idx val q =>
      let x_old := sigma_lookup_dflt s c in
      let fidx := lower_term s0 s ls idx in
      let fval := lower_term s0 s ls val in
      let x_new := nxt in
      let s' := sigma_set s c x_new in
      let '(fq, nxt1) := lower_pred s0 s' ls (S nxt) q in
      (FFImp (FFChunkStore x_new x_old fidx fval) fq, nxt1)
  | VPHavoc dom q =>
      let '(s', nxt1) := sigma_havoc s nxt dom in
      lower_pred s0 s' ls nxt1 q
  | VPSnap lbl q =>
      lower_pred s0 s ((lbl, s) :: ls) nxt q
  end.

Definition lower_vc (p : vc_pred) : fo_seq :=
  let '(s0, nxt0) := sigma_alloc_all (vc_pred_chunks p) [] 0%nat in
  let '(f, _) := lower_pred s0 s0 [] nxt0 p in
  mk_fo_seq [] f.

(** Helper lemmas for pre-allocation and term/predicate agreement. *)
Lemma sigma_alloc_all_props : forall cs s nxt,
  sigma_wf s nxt ->
  let '(s', nxt') := sigma_alloc_all cs s nxt in
  sigma_wf s' nxt' /\ (nxt <= nxt')%nat /\
  (forall c x, sigma_find s c = Some x -> sigma_find s' c = Some x) /\
  (forall c, In c cs -> sigma_mem s' c = true).
Proof.
  induction cs as [|c0 tl IH]; intros s nxt Hwf; cbn.
  - wg_sl_splits; [exact Hwf | lia | auto | intros c []].
  - unfold sigma_get. destruct (sigma_find s c0) as [x0|] eqn:Ef.
    + specialize (IH s nxt Hwf).
      destruct (sigma_alloc_all tl s nxt) as [s' nxt'].
      destruct IH as (Hwf' & Hle & Hpres & Hcov).
      wg_sl_splits; try assumption.
      intros c [<- | Hin]; [|apply Hcov, Hin].
      unfold sigma_mem. rewrite (Hpres c0 x0 Ef). reflexivity.
    + specialize (IH (sigma_set s c0 nxt) (S nxt) (sigma_wf_set s nxt c0 nxt Hwf ltac:(lia))).
      destruct (sigma_alloc_all tl (sigma_set s c0 nxt) (S nxt)) as [s' nxt'].
      destruct IH as (Hwf' & Hle & Hpres & Hcov).
      wg_sl_splits; [exact Hwf' | lia | |].
      * intros c x Hx. apply Hpres.
        destruct (Nat.eqb_spec c c0) as [-> | Hne]; [congruence|].
        rewrite sigma_find_set_neq by exact Hne. exact Hx.
      * intros c [<- | Hin]; [|apply Hcov, Hin].
        unfold sigma_mem. rewrite (Hpres c0 nxt (sigma_find_set_eq s c0 nxt)). reflexivity.
Qed.

Definition lsig_wf (s0 : sigma) (ls : label_sigmas) (nxt : fvar) : Prop :=
  sigma_wf s0 nxt /\ forall lbl, sigma_wf (lsig_find ls s0 lbl) nxt.

Definition lsig_agrees (rho : fenv) (s0 : sigma) (ls : label_sigmas) (lenv : label_env) : Prop :=
  forall lbl, sigma_agrees rho (lsig_find ls s0 lbl) (lenv lbl).

Definition sigma_covers (s : sigma) (cs : list chunk_id) : Prop :=
  forall c, In c cs -> sigma_mem s c = true.

Lemma sigma_covers_app : forall s l1 l2,
  sigma_covers s (l1 ++ l2) <-> sigma_covers s l1 /\ sigma_covers s l2.
Proof.
  intros s l1 l2. unfold sigma_covers.
  split.
  - intros H. split; intros c Hin; apply H; rewrite in_app_iff; auto.
  - intros [H1 H2] c Hin. rewrite in_app_iff in Hin. destruct Hin; auto.
Qed.

Lemma sigma_covers_set : forall s c x cs,
  sigma_covers s cs -> sigma_covers (sigma_set s c x) cs.
Proof.
  intros s c x cs H c' Hin. unfold sigma_mem in *.
  destruct (Nat.eqb_spec c' c) as [-> | Hne].
  - rewrite sigma_find_set_eq. reflexivity.
  - rewrite sigma_find_set_neq by exact Hne. apply H, Hin.
Qed.

Lemma sigma_covers_havoc : forall dom s nxt cs,
  sigma_covers s cs -> sigma_covers (fst (sigma_havoc s nxt dom)) cs.
Proof.
  induction dom as [|d tl IH]; intros s nxt cs H; cbn; [exact H|].
  apply IH, sigma_covers_set, H.
Qed.

Lemma lower_term_sound : forall s0 s ls rho st lenv t,
  sigma_agrees rho s st ->
  lsig_agrees rho s0 ls lenv ->
  sigma_covers s (vc_term_chunks t) ->
  (forall lbl, sigma_covers (lsig_find ls s0 lbl) (vc_term_chunks t)) ->
  fo_eval rho (lower_term s0 s ls t) = vc_eval st lenv t.
Proof.
  intros s0 s ls rho st lenv t. induction t; intros Hs Hls Hcs Hcls; cbn in *.
  - reflexivity.
  - rewrite IHt; try assumption.
    + unfold sigma_lookup_dflt.
      assert (Hm : sigma_mem s c = true) by (apply Hcs; left; reflexivity).
      unfold sigma_mem in Hm. destruct (sigma_find s c) as [x|] eqn:E; [|discriminate].
      rewrite (Hs c x E). reflexivity.
    + intros c' Hin. apply Hcs; right; exact Hin.
    + intros lbl c' Hin. apply Hcls; right; exact Hin.
  - rewrite IHt; try assumption.
    + unfold sigma_lookup_dflt.
      assert (Hm : sigma_mem (lsig_find ls s0 lbl) c = true) by (apply Hcls; left; reflexivity).
      unfold sigma_mem in Hm.
      destruct (sigma_find (lsig_find ls s0 lbl) c) as [x|] eqn:E; [|discriminate].
      rewrite (Hls lbl c x E). reflexivity.
    + intros c' Hin. apply Hcs; right; exact Hin.
    + intros lbl' c' Hin. apply Hcls; right; exact Hin.
  - apply sigma_covers_app in Hcs as [Hca Hcb].
    rewrite IHt1, IHt2; try assumption; try reflexivity;
      intros lbl c' Hin; apply Hcls; rewrite in_app_iff; auto.
  - apply sigma_covers_app in Hcs as [Hca Hcb].
    rewrite IHt1, IHt2; try assumption; try reflexivity;
      intros lbl c' Hin; apply Hcls; rewrite in_app_iff; auto.
  - apply sigma_covers_app in Hcs as [Hca Hcb].
    rewrite IHt1, IHt2; try assumption; try reflexivity;
      intros lbl c' Hin; apply Hcls; rewrite in_app_iff; auto.
Qed.

Lemma lower_pred_nxt_mono : forall p s0 s ls nxt,
  (nxt <= snd (lower_pred s0 s ls nxt p))%nat.
Proof.
  induction p; intros s0 s ls nxt; cbn; try lia.
  - specialize (IHp s0 s ls nxt). destruct (lower_pred s0 s ls nxt p) as [fq n1]. exact IHp.
  - specialize (IHp1 s0 s ls nxt).
    destruct (lower_pred s0 s ls nxt p1) as [f1 n1]. cbn in IHp1.
    specialize (IHp2 s0 s ls n1).
    destruct (lower_pred s0 s ls n1 p2) as [f2 n2]. cbn in *. lia.
  - specialize (IHp1 s0 s ls nxt).
    destruct (lower_pred s0 s ls nxt p1) as [f1 n1]. cbn in IHp1.
    specialize (IHp2 s0 s ls n1).
    destruct (lower_pred s0 s ls n1 p2) as [f2 n2]. cbn in *. lia.
  - specialize (IHp1 s0 s ls nxt).
    destruct (lower_pred s0 s ls nxt p1) as [f1 n1]. cbn in IHp1.
    specialize (IHp2 s0 s ls n1).
    destruct (lower_pred s0 s ls n1 p2) as [f2 n2]. cbn in *. lia.
  - specialize (IHp s0 (sigma_set s c nxt) ls (S nxt)).
    destruct (lower_pred s0 (sigma_set s c nxt) ls (S nxt) p) as [fp np]. cbn in *. lia.
  - destruct (sigma_havoc s nxt dom) as [s' n1] eqn:Eh.
    assert (Hlen : (nxt <= n1)%nat).
    { clear IHp. revert s nxt s' n1 Eh.
      induction dom as [|d tl IHd]; intros s nxt s' n1 Eh; cbn in Eh.
      - injection Eh as _ <-. lia.
      - specialize (IHd (sigma_set s d nxt) (S nxt) s' n1 Eh). lia. }
    specialize (IHp s0 s' ls n1). lia.
  - apply IHp.
Qed.

Lemma lower_pred_pure_iff : forall p s0 s ls nxt rho st lenv,
  vc_pure p = true ->
  sigma_agrees rho s st ->
  lsig_agrees rho s0 ls lenv ->
  sigma_covers s (vc_pred_chunks p) ->
  (forall lbl, sigma_covers (lsig_find ls s0 lbl) (vc_pred_chunks p)) ->
  (fo_sat rho (fst (lower_pred s0 s ls nxt p)) <-> vc_sat st lenv p).
Proof.
  induction p; intros s0 s ls nxt rho st lenv Hpure Hs Hls Hcs Hcls; cbn in *;
    try discriminate Hpure; try tauto.
  - apply sigma_covers_app in Hcs as [Hca Hcb].
    rewrite (lower_term_sound s0 s ls rho st lenv a Hs Hls Hca),
            (lower_term_sound s0 s ls rho st lenv b Hs Hls Hcb);
      try reflexivity; intros lbl c' Hin; apply Hcls; rewrite in_app_iff; auto.
  - specialize (IHp s0 s ls nxt rho st lenv Hpure Hs Hls Hcs Hcls).
    destruct (lower_pred s0 s ls nxt p) as [fq n1]. cbn in *. tauto.
  - apply Bool.andb_true_iff in Hpure as [Hp1 Hp2]; apply sigma_covers_app in Hcs as [Hc1 Hc2];
      specialize (IHp1 s0 s ls nxt rho st lenv Hp1 Hs Hls Hc1 (fun lbl c Hin => Hcls lbl c (in_or_app _ _ _ (or_introl Hin))));
      destruct (lower_pred s0 s ls nxt p1) as [f1 n1];
      specialize (IHp2 s0 s ls n1 rho st lenv Hp2 Hs Hls Hc2 (fun lbl c Hin => Hcls lbl c (in_or_app _ _ _ (or_intror Hin))));
      destruct (lower_pred s0 s ls n1 p2) as [f2 n2]; cbn in *; tauto.
  - apply Bool.andb_true_iff in Hpure as [Hp1 Hp2]; apply sigma_covers_app in Hcs as [Hc1 Hc2];
      specialize (IHp1 s0 s ls nxt rho st lenv Hp1 Hs Hls Hc1 (fun lbl c Hin => Hcls lbl c (in_or_app _ _ _ (or_introl Hin))));
      destruct (lower_pred s0 s ls nxt p1) as [f1 n1];
      specialize (IHp2 s0 s ls n1 rho st lenv Hp2 Hs Hls Hc2 (fun lbl c Hin => Hcls lbl c (in_or_app _ _ _ (or_intror Hin))));
      destruct (lower_pred s0 s ls n1 p2) as [f2 n2]; cbn in *; tauto.
  - apply Bool.andb_true_iff in Hpure as [Hp1 Hp2]; apply sigma_covers_app in Hcs as [Hc1 Hc2];
      specialize (IHp1 s0 s ls nxt rho st lenv Hp1 Hs Hls Hc1 (fun lbl c Hin => Hcls lbl c (in_or_app _ _ _ (or_introl Hin))));
      destruct (lower_pred s0 s ls nxt p1) as [f1 n1];
      specialize (IHp2 s0 s ls n1 rho st lenv Hp2 Hs Hls Hc2 (fun lbl c Hin => Hcls lbl c (in_or_app _ _ _ (or_intror Hin))));
      destruct (lower_pred s0 s ls n1 p2) as [f2 n2]; cbn in *; tauto.
  - apply IHp; try assumption.
    + intros l. cbn. unfold upd_lenv. destruct (Nat.eqb_spec l lbl); auto.
    + intros l. cbn. destruct (Nat.eqb_spec l lbl); auto.
Qed.

Lemma sigma_havoc_agrees_extend : forall dom s nxt rho st st',
  sigma_wf s nxt ->
  sigma_agrees rho s st ->
  (forall c, ~ In c dom -> st' c = st c) ->
  let '(s', nxt') := sigma_havoc s nxt dom in
  exists rho', (forall v, (v < nxt)%nat -> rho' v = rho v) /\
               sigma_agrees rho' s' st'.
Proof.
  induction dom as [|d tl IH]; intros s nxt rho st st' Hwf Hag Hfr; cbn.
  - exists rho. split; [auto|]. intros c x Hx. rewrite Hfr by tauto. apply Hag, Hx.
  - set (st1 := upd_heap st d (st' d)).
    set (rho1 := upd_fenv rho nxt (st' d)).
    assert (Hwf1 : sigma_wf (sigma_set s d nxt) (S nxt))
      by (apply sigma_wf_set; [exact Hwf | lia]).
    assert (Hag1 : sigma_agrees rho1 (sigma_set s d nxt) st1)
      by (apply sigma_agrees_set_fresh; assumption).
    assert (Hfr1 : forall c, ~ In c tl -> st' c = st1 c).
    { intros c Hni. unfold st1, upd_heap.
      destruct (Nat.eqb_spec c d) as [-> | Hne]; [reflexivity|].
      apply Hfr. intros [Heq | Hin]; [congruence | contradiction]. }
    specialize (IH (sigma_set s d nxt) (S nxt) rho1 st1 st' Hwf1 Hag1 Hfr1).
    destruct (sigma_havoc (sigma_set s d nxt) (S nxt) tl) as [s' nxt'].
    destruct IH as (rho' & Heq & Hag').
    exists rho'. split; [|exact Hag'].
    intros v Hv. rewrite Heq by lia. unfold rho1, upd_fenv.
    destruct (Nat.eqb_spec v nxt); [lia | reflexivity].
Qed.

Lemma lower_pred_sound_gen : forall p s0 s ls nxt rho st lenv,
  vc_pos_wf p = true ->
  sigma_wf s nxt ->
  lsig_wf s0 ls nxt ->
  sigma_agrees rho s st ->
  lsig_agrees rho s0 ls lenv ->
  sigma_covers s (vc_pred_chunks p) ->
  (forall lbl, sigma_covers (lsig_find ls s0 lbl) (vc_pred_chunks p)) ->
  (forall rho', (forall v, (v < nxt)%nat -> rho' v = rho v) ->
                fo_sat rho' (fst (lower_pred s0 s ls nxt p))) ->
  vc_sat st lenv p.
Proof.
  induction p; intros s0 s ls nxt rho st lenv Hpos Hws Hwls Hs Hls Hcs Hcls Hval; cbn in *.
  - exact I.
  - exact (Hval rho (fun _ _ => eq_refl)).
  - apply sigma_covers_app in Hcs as [Hca Hcb].
    specialize (Hval rho (fun _ _ => eq_refl)).
    rewrite (lower_term_sound s0 s ls rho st lenv a Hs Hls Hca),
            (lower_term_sound s0 s ls rho st lenv b Hs Hls Hcb) in Hval;
      try exact Hval; intros lbl c' Hin; apply Hcls; rewrite in_app_iff; auto.
  - specialize (Hval rho (fun _ _ => eq_refl)).
    destruct (lower_pred s0 s ls nxt p) as [fq n1] eqn:Ep. cbn in Hval.
    intros Hsat. apply Hval.
    pose proof (lower_pred_pure_iff p s0 s ls nxt rho st lenv Hpos Hs Hls Hcs Hcls) as Hiff.
    rewrite Ep in Hiff. cbn in Hiff. apply Hiff, Hsat.
  - apply Bool.andb_true_iff in Hpos as [Hp1 Hp2].
    apply sigma_covers_app in Hcs as [Hc1 Hc2].
    pose proof (lower_pred_nxt_mono p1 s0 s ls nxt) as Hm1.
    destruct (lower_pred s0 s ls nxt p1) as [f1 n1] eqn:Ep1.
    destruct (lower_pred s0 s ls n1 p2) as [f2 n2] eqn:Ep2. cbn in *.
    split.
    + eapply IHp1 with (s0 := s0) (s := s) (ls := ls) (nxt := nxt) (rho := rho); try assumption;
        [intros lbl c' Hin; apply Hcls; rewrite in_app_iff; left; exact Hin|].
      rewrite Ep1. cbn. intros rho' Heq. exact (proj1 (Hval rho' Heq)).
    + eapply IHp2 with (s0 := s0) (s := s) (ls := ls) (nxt := n1) (rho := rho); try assumption;
        [eapply sigma_wf_mono; eauto
        | destruct Hwls as [Hw0 Hwl]; split; [eapply sigma_wf_mono; eauto | intros l; eapply sigma_wf_mono; eauto]
        | intros lbl c' Hin; apply Hcls; rewrite in_app_iff; right; exact Hin|].
      rewrite Ep2. cbn. intros rho' Heq.
      exact (proj2 (Hval rho' (fun v Hv => Heq v ltac:(lia)))).
  - apply Bool.andb_true_iff in Hpos as [Hp1 Hp2].
    apply sigma_covers_app in Hcs as [Hc1 Hc2].
    specialize (Hval rho (fun _ _ => eq_refl)).
    destruct (lower_pred s0 s ls nxt p1) as [f1 n1] eqn:Ep1.
    destruct (lower_pred s0 s ls n1 p2) as [f2 n2] eqn:Ep2. cbn in Hval.
    pose proof (lower_pred_pure_iff p1 s0 s ls nxt rho st lenv Hp1 Hs Hls Hc1
                  (fun lbl c' Hin => Hcls lbl c' (in_or_app _ _ _ (or_introl Hin)))) as Hiff1.
    pose proof (lower_pred_pure_iff p2 s0 s ls n1 rho st lenv Hp2 Hs Hls Hc2
                  (fun lbl c' Hin => Hcls lbl c' (in_or_app _ _ _ (or_intror Hin)))) as Hiff2.
    rewrite Ep1 in Hiff1. rewrite Ep2 in Hiff2. cbn in Hiff1, Hiff2.
    destruct Hval as [H1 | H2]; [left; apply Hiff1, H1 | right; apply Hiff2, H2].
  - apply Bool.andb_true_iff in Hpos as [Hp1 Hp2].
    apply sigma_covers_app in Hcs as [Hc1 Hc2].
    pose proof (lower_pred_nxt_mono p1 s0 s ls nxt) as Hm1.
    destruct (lower_pred s0 s ls nxt p1) as [f1 n1] eqn:Ep1.
    destruct (lower_pred s0 s ls n1 p2) as [f2 n2] eqn:Ep2. cbn in *.
    intros Hq1.
    eapply IHp2 with (s0 := s0) (s := s) (ls := ls) (nxt := n1) (rho := rho); try assumption;
      [eapply sigma_wf_mono; eauto
      | destruct Hwls as [Hw0 Hwl]; split; [eapply sigma_wf_mono; eauto | intros l; eapply sigma_wf_mono; eauto]
      | intros lbl c' Hin; apply Hcls; rewrite in_app_iff; right; exact Hin|].
    rewrite Ep2. cbn. intros rho' Heq.
    assert (Heq0 : forall v, (v < nxt)%nat -> rho' v = rho v) by (intros v Hv; apply Heq; lia).
    apply (Hval rho' Heq0).
    assert (Hs' : sigma_agrees rho' s st).
    { intros c' x Hx. rewrite Heq0 by (eapply Hws; eauto). apply Hs, Hx. }
    assert (Hls' : lsig_agrees rho' s0 ls lenv).
    { intros l c' x Hx. rewrite Heq0 by (eapply (proj2 Hwls); eauto). apply Hls, Hx. }
    pose proof (lower_pred_pure_iff p1 s0 s ls nxt rho' st lenv Hp1 Hs' Hls' Hc1
                  (fun lbl c' Hin => Hcls lbl c' (in_or_app _ _ _ (or_introl Hin)))) as Hiff.
    rewrite Ep1 in Hiff. cbn in Hiff. apply Hiff, Hq1.
  - assert (Hcc : sigma_mem s c = true) by (apply Hcs; left; reflexivity).
    assert (Hci : sigma_covers s (vc_term_chunks idx)) by (intros c' Hin; apply Hcs; right; rewrite in_app_iff; auto).
    assert (Hcv : sigma_covers s (vc_term_chunks val)) by (intros c' Hin; apply Hcs; right; rewrite !in_app_iff; auto).
    assert (Hcp : sigma_covers s (vc_pred_chunks p)) by (intros c' Hin; apply Hcs; right; rewrite !in_app_iff; auto).
    assert (Hcli : forall lbl, sigma_covers (lsig_find ls s0 lbl) (vc_term_chunks idx)) by (intros lbl c' Hin; apply Hcls; right; rewrite in_app_iff; auto).
    assert (Hclv : forall lbl, sigma_covers (lsig_find ls s0 lbl) (vc_term_chunks val)) by (intros lbl c' Hin; apply Hcls; right; rewrite !in_app_iff; auto).
    assert (Hclp : forall lbl, sigma_covers (lsig_find ls s0 lbl) (vc_pred_chunks p)) by (intros lbl c' Hin; apply Hcls; right; rewrite !in_app_iff; auto).
    destruct (lower_pred s0 (sigma_set s c nxt) ls (S nxt) p) as [fp np] eqn:Ep. cbn in Hval.
    set (cv_new := upd_cval (st c) (vc_eval st lenv idx) (vc_eval st lenv val)).
    set (st' := upd_heap st c cv_new).
    set (rho1 := upd_fenv rho nxt cv_new).
    eapply IHp with (s0 := s0) (s := sigma_set s c nxt) (ls := ls) (nxt := S nxt) (rho := rho1);
      try assumption.
    + apply sigma_wf_set; [exact Hws | lia].
    + destruct Hwls as [Hw0 Hwl]; split; [eapply sigma_wf_mono; eauto | intros l; eapply sigma_wf_mono; eauto].
    + apply sigma_agrees_set_fresh; assumption.
    + intros l. eapply sigma_agrees_upd_fresh; [apply (proj2 Hwls) | lia | apply Hls].
    + apply sigma_covers_set, Hcp.
    + rewrite Ep. cbn. intros rho' Heq.
      assert (Heq0 : forall v, (v < nxt)%nat -> rho' v = rho v).
      { intros v Hv. rewrite Heq by lia. unfold rho1, upd_fenv.
        destruct (Nat.eqb_spec v nxt); [lia | reflexivity]. }
      apply (Hval rho' Heq0).
      assert (Hs' : sigma_agrees rho' s st).
      { intros c' x Hx. rewrite Heq0 by (eapply Hws; eauto). apply Hs, Hx. }
      assert (Hls' : lsig_agrees rho' s0 ls lenv).
      { intros l c' x Hx. rewrite Heq0 by (eapply (proj2 Hwls); eauto). apply Hls, Hx. }
      rewrite (lower_term_sound s0 s ls rho' st lenv idx Hs' Hls' Hci Hcli).
      rewrite (lower_term_sound s0 s ls rho' st lenv val Hs' Hls' Hcv Hclv).
      rewrite (Heq nxt ltac:(lia)). unfold rho1, upd_fenv. rewrite Nat.eqb_refl.
      unfold sigma_lookup_dflt, sigma_mem in *.
      destruct (sigma_find s c) as [x_old|] eqn:Eold; [|discriminate Hcc].
      rewrite (Hs' c x_old Eold). reflexivity.
  - apply sigma_covers_app in Hcs as [_ Hcp].
    intros st' Hfr.
    pose proof (sigma_havoc_wf dom s nxt Hws) as Hhwf.
    pose proof (sigma_havoc_agrees_extend dom s nxt rho st st' Hws Hs Hfr) as Hhag.
    pose proof (sigma_covers_havoc dom s nxt (vc_pred_chunks p) Hcp) as Hhcov.
    destruct (sigma_havoc s nxt dom) as [s' nxt'] eqn:Eh. cbn in Hhcov.
    destruct Hhwf as [Hws' Hle].
    destruct Hhag as (rho1 & Heq1 & Hag1).
    eapply IHp with (s0 := s0) (s := s') (ls := ls) (nxt := nxt') (rho := rho1);
      try assumption.
    + destruct Hwls as [Hw0 Hwl]; split; [eapply sigma_wf_mono; eauto | intros l; eapply sigma_wf_mono; eauto].
    + intros l c' x Hx. rewrite Heq1 by (eapply (proj2 Hwls); eauto). apply Hls, Hx.
    + intros lbl c' Hin. apply Hcls; rewrite in_app_iff; right; exact Hin.
    + intros rho' Heq'. apply Hval. intros v Hv. rewrite Heq' by lia. apply Heq1, Hv.
  - eapply IHp with (s0 := s0) (s := s) (ls := (lbl, s) :: ls) (nxt := nxt) (rho := rho);
      try assumption.
    + destruct Hwls as [Hw0 Hwl]; split; [exact Hw0|].
      intros l. cbn. destruct (Nat.eqb_spec l lbl); auto.
    + intros l. cbn. unfold upd_lenv. destruct (Nat.eqb_spec l lbl); auto.
    + intros l. cbn. destruct (Nat.eqb_spec l lbl); auto.
Qed.

Lemma sigma_alloc_all_agrees : forall cs s nxt rho st,
  sigma_wf s nxt ->
  sigma_agrees rho s st ->
  let '(s', _) := sigma_alloc_all cs s nxt in
  exists rho', (forall v, (v < nxt)%nat -> rho' v = rho v) /\
               sigma_agrees rho' s' st.
Proof.
  induction cs as [|c0 tl IH]; intros s nxt rho st Hwf Hag; cbn.
  - exists rho. split; [auto | exact Hag].
  - unfold sigma_get. destruct (sigma_find s c0) as [x0|] eqn:Ef.
    + apply IH; assumption.
    + set (rho1 := upd_fenv rho nxt (st c0)).
      assert (Hwf1 : sigma_wf (sigma_set s c0 nxt) (S nxt))
        by (apply sigma_wf_set; [exact Hwf | lia]).
      assert (Hag1 : sigma_agrees rho1 (sigma_set s c0 nxt) st).
      { intros c y Hy. destruct (Nat.eqb_spec c c0) as [-> | Hne].
        - rewrite sigma_find_set_eq in Hy. injection Hy as <-.
          unfold rho1, upd_fenv. rewrite Nat.eqb_refl. reflexivity.
        - rewrite sigma_find_set_neq in Hy by exact Hne.
          unfold rho1, upd_fenv. destruct (Nat.eqb_spec y nxt) as [-> | _].
          + pose proof (Hwf c nxt Hy). lia.
          + apply Hag, Hy. }
      specialize (IH (sigma_set s c0 nxt) (S nxt) rho1 st Hwf1 Hag1).
      destruct (sigma_alloc_all tl (sigma_set s c0 nxt) (S nxt)) as [s' nxt'].
      destruct IH as (rho' & Heq & Hag').
      exists rho'. split; [|exact Hag'].
      intros v Hv. rewrite Heq by lia. unfold rho1, upd_fenv.
      destruct (Nat.eqb_spec v nxt); [lia | reflexivity].
Qed.

(** End-to-end soundness of Sigma lowering (Layer 1-2 VC predicate to
    Layer 3-4 first-order sequent): if the lowered sequent is valid for all
    chunk-variable valuations, then the original VC predicate holds in every
    concrete memory state [st]. *)
Theorem sigma_lowering_sound : forall p,
  vc_pos_wf p = true ->
  fo_seq_valid (lower_vc p) ->
  forall st lenv, (forall lbl, lenv lbl = st) -> vc_sat st lenv p.
Proof.
  intros p Hpos Hval st lenv Hlenv.
  unfold lower_vc, fo_seq_valid in Hval.
  pose proof (sigma_alloc_all_props (vc_pred_chunks p) [] 0%nat
                ltac:(intros ? ? H; discriminate H)) as Halloc.
  pose proof (sigma_alloc_all_agrees (vc_pred_chunks p) [] 0%nat
                (fun _ _ => 0) st ltac:(intros ? ? H; discriminate H)
                ltac:(intros ? ? H; discriminate H)) as Hag0.
  destruct (sigma_alloc_all (vc_pred_chunks p) [] 0%nat) as [s0 nxt0] eqn:Ealloc.
  destruct Halloc as (Hwf0 & _ & _ & Hcov0).
  destruct Hag0 as (rho0 & _ & Hagr0).
  destruct (lower_pred s0 s0 [] nxt0 p) as [f nxt1] eqn:Elow.
  cbn [fo_hyps fo_goal] in Hval.
  eapply lower_pred_sound_gen with (s0 := s0) (s := s0) (ls := []) (nxt := nxt0) (rho := rho0);
    try assumption.
  - split; [exact Hwf0 | intros lbl; exact Hwf0].
  - intros lbl. cbn. rewrite Hlenv. exact Hagr0.
  - intros lbl. cbn. exact Hcov0.
  - rewrite Elow. cbn. intros rho' _. apply Hval. intros h [].
Qed.

(** Concrete end-to-end example: snapshot label 0, store [42] to chunk 0 at
    index 0, havoc chunk 1, then assert chunk 0[0] = 42 /\ chunk 2[0] = \at(chunk 2[0], 0). *)
Definition example_vc_frame : vc_pred :=
  VPSnap 0%nat
    (VPStore 0%nat (VConst 0) (VConst 42)
      (VPHavoc [1%nat]
        (VPAnd
          (VPRel VREq (VRead 0%nat (VConst 0)) (VConst 42))
          (VPRel VREq (VRead 2%nat (VConst 0)) (VReadAt 0%nat 2%nat (VConst 0)))))).

Theorem sigma_lowering_example_valid :
  fo_seq_valid (lower_vc example_vc_frame) /\
  (forall st lenv, (forall lbl, lenv lbl = st) -> vc_sat st lenv example_vc_frame).
Proof.
  assert (Hv : fo_seq_valid (lower_vc example_vc_frame)).
  { unfold fo_seq_valid, lower_vc, example_vc_frame. cbn.
    intros rho _ Hst. rewrite Hst. unfold upd_cval. rewrite Z.eqb_refl.
    split; reflexivity. }
  split; [exact Hv | apply sigma_lowering_sound; [reflexivity | exact Hv]].
Qed.
