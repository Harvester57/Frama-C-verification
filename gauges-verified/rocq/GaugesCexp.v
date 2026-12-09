(** * GaugesCexp: Formally verified loop-stack guards, absorbing-top lattice,
    canonicalization, weak-base rejection, and C-expression lowering for
    [Gauges_core].

    Moves all non-trivial adapter logic out of [verified_gauges.ml] into Rocq:
    - [gstate_ext] ([GSTop | GSVal]): verified absorbing top wrapper replacing
      the unverified OCaml [GTop | GS] wrapper.
    - [canon_amap] / [canon_gstate]: first-binding-wins deduplication +
      sorted keys preserving [am_find] and explicit [gb_zero] bindings.
    - [gauges_enter_loop_checked] / [gauges_leave_loop_checked] /
      [gauges_inc_checked]: non-natural loop re-entry [GSTop] fallback
      preserving [NoDup (map fst (gs_loops s))] and concretization soundness.
    - [gauges_gv_make_checked]: weak ([Base.Variable]) base rejection.
    - [gauge_cexp] -> [gexp] lowering ([lower_gauge_cexp]) enforcing [gexp_wf]
      by construction and routing to CompCert-proved [g_fits_in_type] (#18, #19).

    Every theorem in this module is strictly axiom-free
    ([Closed under the global context]). *)

From Stdlib Require Import ZArith Bool List Lia.
From IvalVerified Require IvalSpec.
From GaugesVerified Require Import
  GaugesTypes GaugesBounds GaugesLattice GaugesTransfer.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Verified first-binding-wins canonicalization                   *)
(** ========================================================================= *)

Fixpoint canon_amap_insert {A : Type} (k : base_id) (v : A)
  (l : list (base_id * A)) : list (base_id * A) :=
  match l with
  | [] => [(k, v)]
  | (k', v') :: tl =>
      if Z.ltb k k' then (k, v) :: (k', v') :: tl
      else if Z.eqb k k' then (k, v) :: tl
      else (k', v') :: canon_amap_insert k v tl
  end.

(** Fold right so earlier bindings in [l] overwrite later duplicates,
    preserving [am_find] first-binding-wins semantics while sorting keys in
    strictly increasing order and retaining explicit [gb_zero] entries. *)
Fixpoint canon_amap {A : Type} (l : list (base_id * A)) : list (base_id * A) :=
  match l with
  | [] => []
  | (k, v) :: tl => canon_amap_insert k v (canon_amap tl)
  end.

Definition canon_iter_info (ii : iter_info) : iter_info :=
  match ii with
  | PreciseIteration n => PreciseIteration n
  | MultipleIterations nb cs => MultipleIterations nb (canon_amap cs)
  end.

Definition canon_gstate (s : gstate) : gstate :=
  mk_gs (canon_amap (gs_mv s))
        (map (fun p => (fst p, canon_iter_info (snd p))) (gs_loops s)).

Lemma canon_amap_insert_find : forall A k v l q,
  am_find q (canon_amap_insert (A := A) k v l) =
  if Z.eqb k q then Some v else am_find q l.
Proof.
  intros A k v l. induction l as [| [k' v'] tl IH]; intros q; simpl.
  - destruct (Z.eqb k q); reflexivity.
  - destruct (Z.ltb_spec k k') as [Hlt | Hge].
    + simpl. destruct (Z.eqb k q); reflexivity.
    + destruct (Z.eqb_spec k k') as [Heq | Hne].
      * subst k'. simpl. destruct (Z.eqb k q); reflexivity.
      * simpl. destruct (Z.eqb_spec k' q) as [Heq' | Hne'].
        -- subst q. destruct (Z.eqb_spec k k'); [lia | reflexivity].
        -- apply IH.
Qed.

Theorem canon_amap_find : forall A (l : list (base_id * A)) q,
  am_find q (canon_amap l) = am_find q l.
Proof.
  intros A l. induction l as [| [k v] tl IH]; intros q; simpl; [reflexivity |].
  rewrite canon_amap_insert_find.
  destruct (Z.eqb k q); [reflexivity | apply IH].
Qed.

Lemma canon_amap_insert_in : forall A k v l x,
  In x (canon_amap_insert (A := A) k v l) -> x = (k, v) \/ In x l.
Proof.
  intros A k v l. induction l as [| [k' v'] tl IH]; intros x Hin; simpl in Hin.
  - destruct Hin as [<- | []]; left; reflexivity.
  - destruct (Z.ltb k k').
    + destruct Hin as [<- | Hin]; [left; reflexivity | right; exact Hin].
    + destruct (Z.eqb k k').
      * destruct Hin as [<- | Hin]; [left; reflexivity | right; right; exact Hin].
      * destruct Hin as [<- | Hin]; [right; left; reflexivity |].
        destruct (IH x Hin) as [-> | Hin']; [left; reflexivity | right; right; exact Hin'].
Qed.

Lemma canon_amap_in : forall A (l : list (base_id * A)) x,
  In x (canon_amap l) -> In x l.
Proof.
  intros A l. induction l as [| [k v] tl IH]; intros x Hin; simpl in Hin; [contradiction |].
  destruct (canon_amap_insert_in A k v (canon_amap tl) x Hin) as [-> | Hin'].
  - left; reflexivity.
  - right; apply IH; exact Hin'.
Qed.

Lemma canon_gstate_loops_ids : forall s,
  map fst (gs_loops (canon_gstate s)) = map fst (gs_loops s).
Proof.
  intro s. unfold canon_gstate; simpl.
  rewrite map_map. apply map_ext. intros [k ii]; reflexivity.
Qed.

Lemma canon_amap_wf : forall A (P : A -> Prop) (l : list (base_id * A)),
  am_wf P l -> am_wf P (canon_amap l).
Proof.
  intros A P l Hwf k v Hf. rewrite canon_amap_find in Hf. exact (Hwf k v Hf).
Qed.

Theorem canon_gstate_wf : forall s,
  wf_gstate s -> wf_gstate (canon_gstate s).
Proof.
  intros s [Hmv Hloops].
  unfold wf_gstate, canon_gstate; simpl. split.
  - apply canon_amap_wf; exact Hmv.
  - rewrite Forall_forall in *. intros [lid ii] Hin.
    apply in_map_iff in Hin. destruct Hin as [[lid0 ii0] [Heq Hin0]].
    inversion Heq; subst lid ii.
    specialize (Hloops (lid0, ii0) Hin0). simpl in *.
    destruct ii0 as [n | nb cs]; [exact Hloops |].
    destruct Hloops as [Hnb Hcs]. split; [exact Hnb | apply canon_amap_wf; exact Hcs].
Qed.

Lemma canon_iter_info_coeffs_of : forall loops b,
  coeffs_of b (map (fun p => (fst p, canon_iter_info (snd p))) loops) =
  coeffs_of b loops.
Proof.
  induction loops as [| [lid [n | nb cs]] tl IH]; intro b; simpl.
  - reflexivity.
  - rewrite IH; reflexivity.
  - rewrite canon_amap_find, IH; reflexivity.
Qed.

Lemma canon_loops_gamma : forall loops lams,
  gamma_loops (map (fun p => (fst p, canon_iter_info (snd p))) loops) lams <->
  gamma_loops loops lams.
Proof.
  induction loops as [| [lid [n | nb cs]] tl IH]; intros lams;
    destruct lams as [| lam lams']; simpl; unfold gamma_loops in *;
    split; intro H; inversion H; subst;
    try constructor; try assumption;
    try (apply IH; assumption).
Qed.

Theorem canon_gstate_sound : forall s cs,
  gamma_gstate (canon_gstate s) cs <-> gamma_gstate s cs.
Proof.
  intros s cs. unfold gamma_gstate, canon_gstate; simpl.
  rewrite canon_loops_gamma.
  split; intros [Hloops Hgauges]; split; try exact Hloops; intros b v Hf.
  - rewrite <- canon_iter_info_coeffs_of.
    apply Hgauges. rewrite canon_amap_find; exact Hf.
  - rewrite canon_iter_info_coeffs_of.
    apply Hgauges. rewrite canon_amap_find in Hf; exact Hf.
Qed.

(** ========================================================================= *)
(** Section 2: Absorbing-top extended state ([gstate_ext]) & loop guards      *)
(** ========================================================================= *)

Inductive gstate_ext : Type :=
| GSTop : gstate_ext
| GSVal : gstate -> gstate_ext.

Definition wf_gstate_ext (s : gstate_ext) : Prop :=
  match s with
  | GSTop => True
  | GSVal gs => wf_gstate gs /\ NoDup (map fst (gs_loops gs))
  end.

Definition gamma_gstate_ext (s : gstate_ext) (cs : gcstate) : Prop :=
  match s with
  | GSTop => True
  | GSVal gs => gamma_gstate gs cs
  end.

Definition gauges_ext_top : gstate_ext := GSTop.
Definition gauges_ext_empty : gstate_ext := GSVal g_empty.

Definition gauges_wrap (gs : gstate) : gstate_ext := GSVal (canon_gstate gs).

Definition gauges_wrap_opt (ogs : option gstate) : gstate_ext :=
  match ogs with
  | Some gs => GSVal (canon_gstate gs)
  | None => GSTop
  end.

Definition gauges_is_included_checked (s1 s2 : gstate_ext) : bool :=
  match s1, s2 with
  | _, GSTop => true
  | GSTop, GSVal _ => false
  | GSVal g1, GSVal g2 => g_is_included g1 g2
  end.

Definition gauges_join_checked (s1 s2 : gstate_ext) : gstate_ext :=
  match s1, s2 with
  | GSTop, _ | _, GSTop => GSTop
  | GSVal g1, GSVal g2 => gauges_wrap_opt (g_join g1 g2)
  end.

Definition gauges_widen_checked (stmt : loop_id) (s1 s2 : gstate_ext) : gstate_ext :=
  match s1, s2 with
  | GSTop, _ | _, GSTop => GSTop
  | GSVal g1, GSVal g2 => gauges_wrap_opt (g_widen stmt g1 g2)
  end.

Definition gauges_narrow_checked (s1 s2 : gstate_ext) : gstate_ext :=
  match s1, s2 with
  | GSTop, s2' => s2'
  | s1', GSTop => s1'
  | GSVal g1, GSVal g2 => gauges_wrap (g_narrow g1 g2)
  end.

(** Checked loop entry: checks for duplicate [lid] in [gs_loops] (non-natural
    loop re-entry). Returns [(GSTop, true)] on re-entry to uphold
    [NoDup (map fst (gs_loops _))], or [(GSVal (canon (g_enter_loop lid gs)), false)]. *)
Definition gauges_enter_loop_checked (lid : loop_id) (s : gstate_ext)
  : gstate_ext * bool :=
  match s with
  | GSTop => (GSTop, false)
  | GSVal gs =>
      if existsb (fun p => Z.eqb (fst p) lid) (gs_loops gs) then
        (GSTop, true)
      else
        (gauges_wrap (g_enter_loop lid gs), false)
  end.

Definition gauges_inc_checked (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs => gauges_wrap_opt (g_inc gs)
  end.

Definition gauges_leave_loop_checked (lid : loop_id) (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs => gauges_wrap_opt (g_leave_loop lid gs)
  end.

Definition gauges_kill_bases_checked (bs : list base_id) (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs =>
      let non_null := filter (fun b => negb (Z.eqb b base_null)) bs in
      match non_null with
      | [] => GSVal gs
      | _ :: _ => gauges_wrap (g_kill_list non_null gs)
      end
  end.

Definition gauges_top_preserve_loops (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs => gauges_wrap (g_top gs)
  end.

Definition gauges_eval_var_checked (s : gstate_ext) (b : base_id) : option gval :=
  match s with
  | GSTop => None
  | GSVal gs => g_eval_var gs b
  end.

Definition gauges_assume_checked (s : gstate_ext) (b : base_id) (v : gval)
  : option gstate_ext :=
  match s with
  | GSTop => Some GSTop
  | GSVal gs =>
      match g_assume gs b v with
      | None => None
      | Some gs' => Some (gauges_wrap gs')
      end
  end.

Definition gauges_start_call_checked (args : list (base_id * option gval)) : gstate_ext :=
  gauges_wrap (g_start_call args).

(** Reject weak ([Base.Variable _]) bases inside Rocq. *)
Definition gauges_gv_make_checked (is_weak : bool) (b : base_id) (i : IvalSpec.itv)
  : option gval :=
  if is_weak then None else Some (mk_gv b i).

(** ========================================================================= *)
(** Section 3: Typed [gauge_cexp] AST & verified lowering (#18, #19)          *)
(** ========================================================================= *)

Inductive gauge_cbinop : Type :=
| GCPlusA : gauge_cbinop
| GCMinusA : gauge_cbinop
| GCMult : gauge_cbinop
| GCPlusPI : option Z -> gauge_cbinop
| GCMinusPI : option Z -> gauge_cbinop.

Inductive gauge_cexp : Type :=
| GCLeaf : gtyp -> option gval -> gauge_cexp
| GCVar : gtyp -> option gval -> base_id -> gauge_cexp
| GCCast : gtyp -> option gval -> gauge_cexp -> gauge_cexp
| GCNeg : option gval -> gauge_cexp -> gauge_cexp
| GCBin : gtyp -> option gval -> gauge_cbinop -> gauge_cexp -> gauge_cexp -> gauge_cexp.

(** Lower [gauge_cexp] to [gexp], enforcing [gexp_wf] by construction:
    - [GCNeg] automatically tags [GENeg] with the operand's type;
    - [GCPlusPI None] / [GCMinusPI None] (missing [sizeof]) falls back to [GELeaf]. *)
Fixpoint lower_gauge_cexp (ce : gauge_cexp) : gexp :=
  match ce with
  | GCLeaf ty o => GELeaf ty o
  | GCVar ty o b => GEVar ty o b
  | GCCast ty o e1 => GECast ty o (lower_gauge_cexp e1)
  | GCNeg o e1 =>
      let e1' := lower_gauge_cexp e1 in
      GENeg (gexp_typ e1') o e1'
  | GCBin ty o op e1 e2 =>
      match op with
      | GCPlusA => GEBin ty o GPlusA (lower_gauge_cexp e1) (lower_gauge_cexp e2)
      | GCMinusA => GEBin ty o GMinusA (lower_gauge_cexp e1) (lower_gauge_cexp e2)
      | GCMult => GEBin ty o GMult (lower_gauge_cexp e1) (lower_gauge_cexp e2)
      | GCPlusPI (Some sz) =>
          GEBin ty o (GPlusPI sz) (lower_gauge_cexp e1) (lower_gauge_cexp e2)
      | GCMinusPI (Some sz) =>
          GEBin ty o (GMinusPI sz) (lower_gauge_cexp e1) (lower_gauge_cexp e2)
      | GCPlusPI None | GCMinusPI None => GELeaf ty o
      end
  end.

Definition gauges_translate_cexp (cfg : gconfig) (s : gstate) (ce : gauge_cexp)
  : option gauge :=
  g_translate_exp cfg s (lower_gauge_cexp ce).

Definition gauges_assign_cexp (cfg : gconfig) (s : gstate_ext) (d : gdest)
  (ce : gauge_cexp) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs => gauges_wrap (g_assign cfg gs d (lower_gauge_cexp ce))
  end.

Fixpoint gauge_cexp_wf (ce : gauge_cexp) : Prop :=
  match ce with
  | GCLeaf ty o => gt_oracle_wf o /\ gtyp_wf ty
  | GCVar ty o _ => gt_oracle_wf o /\ gtyp_wf ty
  | GCCast ty o e1 => gt_oracle_wf o /\ gtyp_wf ty /\ gauge_cexp_wf e1
  | GCNeg o e1 => gt_oracle_wf o /\ gauge_cexp_wf e1
  | GCBin ty o _ e1 e2 => gt_oracle_wf o /\ gtyp_wf ty /\ gauge_cexp_wf e1 /\ gauge_cexp_wf e2
  end.

Theorem lower_gauge_cexp_wf : forall ce,
  gauge_cexp_wf ce -> gexp_wf (lower_gauge_cexp ce).
Proof.
  induction ce as [ty o | ty o b | ty o e1 IH | o e1 IH | ty o op e1 IH1 e2 IH2];
    intros Hwf; simpl in *.
  - destruct Hwf as [Ho Ht]. repeat split; assumption.
  - destruct Hwf as [Ho Ht]. repeat split; assumption.
  - destruct Hwf as [Ho [Ht H1]]. repeat split; [exact Ho | exact Ht | apply IH; exact H1].
  - destruct Hwf as [Ho H1]. specialize (IH H1).
    assert (Ht1 : gtyp_wf (gexp_typ (lower_gauge_cexp e1))).
    { destruct (lower_gauge_cexp e1); exact (proj1 (proj2 IH)). }
    split; [exact Ho | split; [exact Ht1 | split; [reflexivity | exact IH]]].
  - destruct Hwf as [Ho [Ht [H1 H2]]].
    destruct op as [| | | [sz |] | [sz |]]; simpl;
      repeat split; try assumption; try (apply IH1; exact H1); try (apply IH2; exact H2).
Qed.

(** ========================================================================= *)
(** Section 4: Loop-stack, lattice, and transfer soundness proofs (0 axioms)  *)
(** ========================================================================= *)

Lemma g_kill_base_loops_ids : forall b s,
  map fst (gs_loops (g_kill_base b s)) = map fst (gs_loops s).
Proof.
  intros b s. unfold g_kill_base; simpl.
  induction (gs_loops s) as [| [lid [n | nb cs]] tl IH]; simpl; try reflexivity;
    rewrite IH; reflexivity.
Qed.

Lemma g_kill_list_loops_ids : forall bs s,
  map fst (gs_loops (g_kill_list bs s)) = map fst (gs_loops s).
Proof.
  induction bs as [| b tl IH]; intros s; simpl; [reflexivity |].
  rewrite IH, g_kill_base_loops_ids. reflexivity.
Qed.

Lemma g_store_coeffs_loops_ids : forall b loops cs loops',
  g_store_coeffs b loops cs = Some loops' ->
  map fst loops' = map fst loops.
Proof.
  intros b loops. induction loops as [| [lid ii] q IH]; intros cs loops' Esc; simpl in Esc.
  - inversion Esc; reflexivity.
  - destruct (g_store_coeffs b q (tl cs)) as [q' |] eqn:Eq; [| discriminate].
    destruct ii as [n | nb m].
    + destruct (gb_equal (hd gb_zero cs) gb_zero); [| discriminate].
      inversion Esc; subst; simpl; f_equal; exact (IH (tl cs) q' Eq).
    + inversion Esc; subst; simpl; f_equal; exact (IH (tl cs) q' Eq).
Qed.

Lemma g_store_gauge_loops_ids : forall b g s s',
  g_store_gauge b g s = Some s' ->
  map fst (gs_loops s') = map fst (gs_loops s).
Proof.
  intros b g s s' Hst. unfold g_store_gauge in Hst.
  destruct (g_store_coeffs b (gs_loops s) (g_coeffs g)) as [loops' |] eqn:Esc; [| discriminate].
  inversion Hst; subst; simpl.
  eapply g_store_coeffs_loops_ids; exact Esc.
Qed.

Lemma g_assign_loops_ids : forall cfg s d e,
  map fst (gs_loops (g_assign cfg s d e)) = map fst (gs_loops s).
Proof.
  intros cfg s d e. unfold g_assign, g_assign_gen.
  destruct d as [b | bs |]; simpl.
  - destruct (g_translate_gen true cfg s e) as [g |].
    + destruct (g_store_gauge b g s) as [s' |] eqn:Est.
      * eapply g_store_gauge_loops_ids; exact Est.
      * apply g_kill_base_loops_ids.
    + apply g_kill_base_loops_ids.
  - apply g_kill_list_loops_ids.
  - unfold g_top; simpl.
    induction (gs_loops s) as [| [lid [n | nb cs]] tl IH]; simpl; try reflexivity;
      rewrite IH; reflexivity.
Qed.

Lemma g_replace_nb_loops_ids : forall sid n loops,
  map fst (g_replace_nb sid n loops) = map fst loops.
Proof.
  intros sid n. induction loops as [| [k ii] tl IH]; simpl; [reflexivity |].
  destruct ii; simpl; [f_equal; exact IH |].
  destruct (Z.eqb_spec sid k) as [-> | _]; simpl; f_equal; exact IH.
Qed.

Lemma g_backward_loop_loops_ids : forall s b v s',
  g_backward_loop s b v = GBReduced s' ->
  map fst (gs_loops s') = map fst (gs_loops s).
Proof.
  intros s b v s' Hbw. unfold g_backward_loop in Hbw.
  destruct (am_find b (gs_mv s)) as [ctb |]; [| discriminate].
  destruct (Z.eqb (gv_base v) (gv_base ctb)); [| discriminate].
  destruct (gt_single (g_gather b (gs_loops s))) as [[[sid c] nb] |]; [| discriminate].
  destruct (gb_narrow _ nb) as [n |]; [| discriminate].
  destruct (gb_equal nb n); [discriminate |].
  inversion Hbw; subst; simpl.
  apply g_replace_nb_loops_ids.
Qed.

Lemma gauges_wrap_wf : forall gs,
  wf_gstate gs -> NoDup (map fst (gs_loops gs)) -> wf_gstate_ext (gauges_wrap gs).
Proof.
  intros gs Hwf Hnd. unfold gauges_wrap, wf_gstate_ext. split.
  - apply canon_gstate_wf; exact Hwf.
  - rewrite canon_gstate_loops_ids; exact Hnd.
Qed.

Lemma gauges_wrap_sound : forall gs cs,
  gamma_gstate gs cs -> gamma_gstate_ext (gauges_wrap gs) cs.
Proof.
  intros gs cs Hg. unfold gauges_wrap, gamma_gstate_ext.
  apply canon_gstate_sound; exact Hg.
Qed.

Theorem gauges_enter_loop_checked_wf : forall lid s,
  wf_gstate_ext s ->
  wf_gstate_ext (fst (gauges_enter_loop_checked lid s)).
Proof.
  intros lid [| gs] Hwf; [exact I |].
  destruct Hwf as [Hwfg Hnd].
  unfold gauges_enter_loop_checked.
  destruct (existsb (fun p => Z.eqb (fst p) lid) (gs_loops gs)) eqn:Eex; [exact I |].
  apply gauges_wrap_wf.
  - apply g_enter_loop_wf; exact Hwfg.
  - apply g_enter_loop_nodup; [| exact Hnd].
    intro Hin. apply in_map_iff in Hin. destruct Hin as [[k ii] [Heq Hink]].
    simpl in Heq; subst k.
    assert (Hex : existsb (fun p => Z.eqb (fst p) lid) (gs_loops gs) = true).
    { apply existsb_exists. exists (lid, ii); split; [exact Hink | apply Z.eqb_refl]. }
    congruence.
Qed.

Theorem gauges_enter_loop_checked_sound : forall lid s env lams,
  gamma_gstate_ext s (mk_gcs env lams) ->
  gamma_gstate_ext (fst (gauges_enter_loop_checked lid s)) (mk_gcs env (0 :: lams)).
Proof.
  intros lid [| gs] env lams Hg; [exact I |].
  unfold gauges_enter_loop_checked.
  destruct (existsb (fun p => Z.eqb (fst p) lid) (gs_loops gs)); [exact I |].
  apply gauges_wrap_sound. apply g_enter_loop_sound; exact Hg.
Qed.

Theorem gauges_leave_loop_checked_wf : forall lid s,
  wf_gstate_ext s ->
  wf_gstate_ext (gauges_leave_loop_checked lid s).
Proof.
  intros lid [| gs] Hwf; [exact I |].
  destruct Hwf as [Hwfg Hnd].
  unfold gauges_leave_loop_checked, gauges_wrap_opt.
  destruct (g_leave_loop lid gs) as [gs' |] eqn:Elv; [| exact I].
  apply gauges_wrap_wf.
  - eapply g_leave_loop_wf; eassumption.
  - eapply g_leave_loop_nodup; eassumption.
Qed.

Theorem gauges_leave_loop_checked_sound : forall lid s env lam lams,
  wf_gstate_ext s ->
  gamma_gstate_ext s (mk_gcs env (lam :: lams)) ->
  gamma_gstate_ext (gauges_leave_loop_checked lid s) (mk_gcs env lams).
Proof.
  intros lid [| gs] env lam lams Hwf Hg; [exact I |].
  destruct Hwf as [Hwfg _].
  unfold gauges_leave_loop_checked, gauges_wrap_opt.
  destruct (g_leave_loop lid gs) as [gs' |] eqn:Elv; [| exact I].
  apply gauges_wrap_sound. eapply g_leave_loop_sound; eassumption.
Qed.

Theorem gauges_inc_checked_wf : forall s,
  wf_gstate_ext s ->
  wf_gstate_ext (gauges_inc_checked s).
Proof.
  intros [| gs] Hwf; [exact I |].
  destruct Hwf as [Hwfg Hnd].
  unfold gauges_inc_checked, gauges_wrap_opt.
  destruct (g_inc gs) as [gs' |] eqn:Einc; [| exact I].
  apply gauges_wrap_wf.
  - eapply g_inc_wf; eassumption.
  - eapply g_inc_nodup; eassumption.
Qed.

Theorem gauges_inc_checked_sound : forall s env lam lams,
  wf_gstate_ext s ->
  gamma_gstate_ext s (mk_gcs env (lam :: lams)) ->
  gamma_gstate_ext (gauges_inc_checked s) (mk_gcs env ((lam + 1) :: lams)).
Proof.
  intros [| gs] env lam lams Hwf Hg; [exact I |].
  destruct Hwf as [Hwfg _].
  unfold gauges_inc_checked, gauges_wrap_opt.
  destruct (g_inc gs) as [gs' |] eqn:Einc; [| exact I].
  apply gauges_wrap_sound. eapply g_inc_sound; eassumption.
Qed.

Theorem gauges_join_checked_sound : forall s1 s2 cs,
  wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  (gamma_gstate_ext s1 cs \/ gamma_gstate_ext s2 cs) ->
  gamma_gstate_ext (gauges_join_checked s1 s2) cs.
Proof.
  intros [| g1] [| g2] cs H1 H2 Hg; try exact I.
  destruct H1 as [Hw1 _]; destruct H2 as [Hw2 _].
  unfold gauges_join_checked, gauges_wrap_opt.
  destruct (g_join g1 g2) as [gj |] eqn:Ej; [| exact I].
  apply gauges_wrap_sound.
  destruct Hg as [Hg1 | Hg2].
  - exact (g_join_sound_l g1 g2 gj cs Hw1 Hw2 Ej Hg1).
  - exact (g_join_sound_r g1 g2 gj cs Hw1 Hw2 Ej Hg2).
Qed.

Theorem gauges_widen_checked_sound : forall stmt s1 s2 cs,
  wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  (gamma_gstate_ext s1 cs \/ gamma_gstate_ext s2 cs) ->
  gamma_gstate_ext (gauges_widen_checked stmt s1 s2) cs.
Proof.
  intros stmt [| g1] [| g2] cs H1 H2 Hg; try exact I.
  destruct H1 as [Hw1 _]; destruct H2 as [Hw2 _].
  unfold gauges_widen_checked, gauges_wrap_opt.
  destruct (g_widen stmt g1 g2) as [gw |] eqn:Ew; [| exact I].
  apply gauges_wrap_sound.
  destruct Hg as [Hg1 | Hg2].
  - exact (g_widen_sound_l stmt g1 g2 gw cs Hw1 Hw2 Ew Hg1).
  - exact (g_widen_sound_r stmt g1 g2 gw cs Hw1 Hw2 Ew Hg2).
Qed.

Theorem gauges_is_included_checked_sound : forall s1 s2 cs,
  wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  gauges_is_included_checked s1 s2 = true ->
  gamma_gstate_ext s1 cs ->
  gamma_gstate_ext s2 cs.
Proof.
  intros [| g1] [| g2] cs H1 H2 Hinc Hg; simpl in *; try exact I; try discriminate.
  destruct H1 as [Hw1 _]; destruct H2 as [Hw2 _].
  exact (g_is_included_sound g1 g2 cs Hw1 Hw2 Hinc Hg).
Qed.

Theorem gauges_translate_cexp_sound : forall cfg s cs ce g c,
  cfg_wf cfg -> wf_gstate s -> gauge_cexp_wf ce ->
  gamma_gstate s cs ->
  gexp_sem cfg (gc_env cs) (lower_gauge_cexp ce) c ->
  gauges_translate_cexp cfg s ce = Some g ->
  wf_gauge g /\ gamma_gauge (gc_lams cs) g c.
Proof.
  intros cfg s cs ce g c Hcfg Hwfs Hwfe Hg Hsem Ht.
  pose proof (lower_gauge_cexp_wf ce Hwfe) as Hwfl.
  split.
  - exact (g_translate_exp_wf cfg s _ g Hwfs Hwfl Ht).
  - exact (g_translate_exp_sound cfg s cs _ g c Hcfg Hwfs Hwfl Hg Hsem Ht).
Qed.

Theorem gauges_assign_cexp_sound : forall cfg s cs d ce env',
  cfg_wf cfg -> wf_gstate_ext s -> gauge_cexp_wf ce ->
  gamma_gstate_ext s cs ->
  gdest_post cfg d (lower_gauge_cexp ce) (gc_env cs) env' ->
  wf_gstate_ext (gauges_assign_cexp cfg s d ce) /\
  gamma_gstate_ext (gauges_assign_cexp cfg s d ce) (mk_gcs env' (gc_lams cs)).
Proof.
  intros cfg [| gs] cs d ce env' Hcfg Hwfs Hwfe Hg Hpost; [split; exact I |].
  destruct Hwfs as [Hwfg Hnd].
  pose proof (lower_gauge_cexp_wf ce Hwfe) as Hwfl.
  unfold gauges_assign_cexp.
  split.
  - apply gauges_wrap_wf.
    + exact (g_assign_wf cfg gs d _ Hwfg Hwfl).
    + rewrite g_assign_loops_ids; exact Hnd.
  - apply gauges_wrap_sound. exact (g_assign_sound cfg gs cs d _ env' Hcfg Hwfg Hwfl Hg Hpost).
Qed.

Theorem gauges_assume_checked_sound : forall s cs b v,
  wf_gstate_ext s -> wf_gv v ->
  gamma_gstate_ext s cs ->
  gamma_gv v (gc_env cs b) ->
  exists s',
    gauges_assume_checked s b v = Some s' /\
    wf_gstate_ext s' /\
    gamma_gstate_ext s' cs.
Proof.
  intros [| gs] cs b v Hwfs Hwfv Hg Hgv.
  - exists GSTop; repeat split; exact I.
  - destruct Hwfs as [Hwfg Hnd].
    destruct (g_assume_sound gs cs b v Hwfg Hwfv Hnd Hg Hgv) as [gs' [Has [Hwf' Hg']]].
    unfold gauges_assume_checked. rewrite Has.
    exists (gauges_wrap gs'). split; [reflexivity | split].
    + apply gauges_wrap_wf; [exact Hwf' |].
      unfold g_assume in Has.
      destruct (g_backward_loop gs b v) as [| | gs1] eqn:Ebw; try discriminate.
      * inversion Has; subst; exact Hnd.
      * inversion Has; subst. rewrite (g_backward_loop_loops_ids _ _ _ _ Ebw). exact Hnd.
    + apply gauges_wrap_sound; exact Hg'.
Qed.
