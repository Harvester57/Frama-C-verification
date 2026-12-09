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
(** Section 1: Canonical Patricia representation (identity on [wf_ptree])     *)
(** ========================================================================= *)

(** Under [HptmapVerified], every well-formed Patricia map ([wf_ptree]) is
    already structurally canonical ([HptTree.wf_ptree_canonical]), so
    canonicalization is the O(1) identity. *)
Definition canon_amap {A : Type} (m : amap A) : amap A := m.

Definition canon_iter_info (ii : iter_info) : iter_info := ii.

Definition canon_gstate (s : gstate) : gstate := s.

Theorem canon_amap_find : forall A (m : amap A) q,
  am_find q (canon_amap m) = am_find q m.
Proof.
  intros A m q. reflexivity.
Qed.

Lemma canon_gstate_loops_ids : forall s,
  map fst (gs_loops (canon_gstate s)) = map fst (gs_loops s).
Proof.
  intro s. reflexivity.
Qed.

Theorem canon_gstate_wf : forall s,
  wf_gstate s -> wf_gstate (canon_gstate s).
Proof.
  intros s Hwf. exact Hwf.
Qed.

Theorem canon_gstate_sound : forall s cs,
  gamma_gstate (canon_gstate s) cs <-> gamma_gstate s cs.
Proof.
  intros s cs. reflexivity.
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

Definition gauges_is_included_checked_hc (h : gauges_hc_hooks) (s1 s2 : gstate_ext) : bool :=
  match s1, s2 with
  | _, GSTop => true
  | GSTop, GSVal _ => false
  | GSVal g1, GSVal g2 => g_is_included_hc h g1 g2
  end.

Definition gauges_is_included_checked (s1 s2 : gstate_ext) : bool :=
  gauges_is_included_checked_hc gauges_hc_hooks_default s1 s2.

Definition gauges_join_checked_hc (h : gauges_hc_hooks) (s1 s2 : gstate_ext) : gstate_ext :=
  match s1, s2 with
  | GSTop, _ | _, GSTop => GSTop
  | GSVal g1, GSVal g2 => gauges_wrap_opt (g_join_hc h g1 g2)
  end.

Definition gauges_join_checked (s1 s2 : gstate_ext) : gstate_ext :=
  gauges_join_checked_hc gauges_hc_hooks_default s1 s2.

Definition gauges_widen_checked_hc (h : gauges_hc_hooks) (stmt : loop_id)
    (s1 s2 : gstate_ext) : gstate_ext :=
  match s1, s2 with
  | GSTop, _ | _, GSTop => GSTop
  | GSVal g1, GSVal g2 => gauges_wrap_opt (g_widen_hc h stmt g1 g2)
  end.

Definition gauges_widen_checked (stmt : loop_id) (s1 s2 : gstate_ext) : gstate_ext :=
  gauges_widen_checked_hc gauges_hc_hooks_default stmt s1 s2.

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

Definition gauges_inc_checked_hc (h : gauges_hc_hooks) (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs => gauges_wrap_opt (g_inc_hc h gs)
  end.

Definition gauges_inc_checked (s : gstate_ext) : gstate_ext :=
  gauges_inc_checked_hc gauges_hc_hooks_default s.

Definition gauges_leave_loop_checked_hc (h : gauges_hc_hooks) (lid : loop_id)
    (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs => gauges_wrap_opt (g_leave_loop_hc h lid gs)
  end.

Definition gauges_leave_loop_checked (lid : loop_id) (s : gstate_ext) : gstate_ext :=
  gauges_leave_loop_checked_hc gauges_hc_hooks_default lid s.

Definition gauges_kill_bases_checked_hc (h : gauges_hc_hooks) (bs : list base_id)
    (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs =>
      let non_null := filter (fun b => negb (Z.eqb b base_null)) bs in
      match non_null with
      | [] => GSVal gs
      | _ :: _ => gauges_wrap (g_kill_list_hc h non_null gs)
      end
  end.

Definition gauges_kill_bases_checked (bs : list base_id) (s : gstate_ext) : gstate_ext :=
  gauges_kill_bases_checked_hc gauges_hc_hooks_default bs s.

Definition gauges_kill_pset_checked_hc (h : gauges_hc_hooks) (ks : pset)
    (s : gstate_ext) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs =>
      if ps_is_empty ks then GSVal gs
      else gauges_wrap (g_kill_pset_hc h ks gs)
  end.

Definition gauges_kill_pset_checked (ks : pset) (s : gstate_ext) : gstate_ext :=
  gauges_kill_pset_checked_hc gauges_hc_hooks_default ks s.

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

Definition gauges_start_call_checked_hc (h : gauges_hc_hooks)
    (args : list (base_id * option gval)) : gstate_ext :=
  gauges_wrap (g_start_call_hc h args).

Definition gauges_start_call_checked (args : list (base_id * option gval)) : gstate_ext :=
  gauges_start_call_checked_hc gauges_hc_hooks_default args.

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

Definition gauges_assign_cexp_hc (h : gauges_hc_hooks) (cfg : gconfig) (s : gstate_ext)
    (d : gdest) (ce : gauge_cexp) : gstate_ext :=
  match s with
  | GSTop => GSTop
  | GSVal gs => gauges_wrap (g_assign_hc h cfg gs d (lower_gauge_cexp ce))
  end.

Definition gauges_assign_cexp (cfg : gconfig) (s : gstate_ext) (d : gdest)
  (ce : gauge_cexp) : gstate_ext :=
  gauges_assign_cexp_hc gauges_hc_hooks_default cfg s d ce.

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
  intros b s. unfold g_kill_base, g_kill_base_hc; simpl.
  induction (gs_loops s) as [| [lid [n | nb cs]] tl IH]; simpl; try reflexivity;
    rewrite IH; reflexivity.
Qed.

Lemma g_kill_list_loops_ids : forall bs s,
  map fst (gs_loops (g_kill_list bs s)) = map fst (gs_loops s).
Proof.
  induction bs as [| b tl IH]; intros s;
    unfold g_kill_list in *; cbn [g_kill_list_hc fold_left]; [reflexivity |].
  change (fold_left (fun acc b0 => g_kill_base_hc gauges_hc_hooks_default b0 acc) tl
            (g_kill_base_hc gauges_hc_hooks_default b s))
    with (g_kill_list_hc gauges_hc_hooks_default tl (g_kill_base b s)).
  rewrite IH, g_kill_base_loops_ids. reflexivity.
Qed.

Lemma g_store_coeffs_loops_ids : forall b loops cs loops',
  g_store_coeffs b loops cs = Some loops' ->
  map fst loops' = map fst loops.
Proof.
  intros b loops. induction loops as [| [lid ii] q IH]; intros cs loops' Esc;
    unfold g_store_coeffs in Esc; cbn [g_store_coeffs_hc] in Esc.
  - inversion Esc; reflexivity.
  - destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q' |] eqn:Eq; [| discriminate].
    destruct ii as [n | nb m].
    + destruct (gb_equal (hd gb_zero cs) gb_zero); [| discriminate].
      inversion Esc; subst; simpl; f_equal; exact (IH (tl cs) q' Eq).
    + inversion Esc; subst; simpl; f_equal; exact (IH (tl cs) q' Eq).
Qed.

Lemma g_store_gauge_loops_ids : forall b g s s',
  g_store_gauge b g s = Some s' ->
  map fst (gs_loops s') = map fst (gs_loops s).
Proof.
  intros b g s s' Hst. unfold g_store_gauge, g_store_gauge_hc in Hst.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) (g_coeffs g))
    as [loops' |] eqn:Esc; [| discriminate].
  inversion Hst; subst; simpl.
  eapply g_store_coeffs_loops_ids; exact Esc.
Qed.

Lemma g_assign_loops_ids : forall cfg s d e,
  map fst (gs_loops (g_assign cfg s d e)) = map fst (gs_loops s).
Proof.
  intros cfg s d e. unfold g_assign, g_assign_gen, g_assign_gen_hc.
  destruct d as [b | bs |]; simpl.
  - destruct (g_translate_gen true cfg s e) as [g |].
    + destruct (g_store_gauge_hc gauges_hc_hooks_default b g s) as [s' |] eqn:Est.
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
  unfold gauges_leave_loop_checked, gauges_leave_loop_checked_hc, gauges_wrap_opt.
  destruct (g_leave_loop_hc gauges_hc_hooks_default lid gs) as [gs' |] eqn:Elv; [| exact I].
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
  unfold gauges_leave_loop_checked, gauges_leave_loop_checked_hc, gauges_wrap_opt.
  destruct (g_leave_loop_hc gauges_hc_hooks_default lid gs) as [gs' |] eqn:Elv; [| exact I].
  apply gauges_wrap_sound. eapply g_leave_loop_sound; eassumption.
Qed.

Theorem gauges_inc_checked_wf : forall s,
  wf_gstate_ext s ->
  wf_gstate_ext (gauges_inc_checked s).
Proof.
  intros [| gs] Hwf; [exact I |].
  destruct Hwf as [Hwfg Hnd].
  unfold gauges_inc_checked, gauges_inc_checked_hc, gauges_wrap_opt.
  destruct (g_inc_hc gauges_hc_hooks_default gs) as [gs' |] eqn:Einc; [| exact I].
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
  unfold gauges_inc_checked, gauges_inc_checked_hc, gauges_wrap_opt.
  destruct (g_inc_hc gauges_hc_hooks_default gs) as [gs' |] eqn:Einc; [| exact I].
  apply gauges_wrap_sound. eapply g_inc_sound; eassumption.
Qed.

Theorem gauges_join_checked_sound : forall s1 s2 cs,
  wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  (gamma_gstate_ext s1 cs \/ gamma_gstate_ext s2 cs) ->
  gamma_gstate_ext (gauges_join_checked s1 s2) cs.
Proof.
  intros [| g1] [| g2] cs H1 H2 Hg; try exact I.
  destruct H1 as [Hw1 _]; destruct H2 as [Hw2 _].
  unfold gauges_join_checked, gauges_join_checked_hc, gauges_wrap_opt.
  destruct (g_join_hc gauges_hc_hooks_default g1 g2) as [gj |] eqn:Ej; [| exact I].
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
  unfold gauges_widen_checked, gauges_widen_checked_hc, gauges_wrap_opt.
  destruct (g_widen_hc gauges_hc_hooks_default stmt g1 g2) as [gw |] eqn:Ew; [| exact I].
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
  unfold gauges_assign_cexp, gauges_assign_cexp_hc.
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

(** ========================================================================= *)
(** Section 5: Parametric hash-consing soundness for checked operations       *)
(** ========================================================================= *)

Lemma g_kill_pset_loops_ids : forall ks s,
  map fst (gs_loops (g_kill_pset ks s)) = map fst (gs_loops s).
Proof.
  intros ks s. unfold g_kill_pset, g_kill_pset_hc; simpl.
  induction (gs_loops s) as [| [lid [n | nb cs]] tl IH]; simpl; try reflexivity;
    rewrite IH; reflexivity.
Qed.

Theorem gauges_is_included_checked_hc_eq : forall h s1 s2,
  wf_gauges_hc_hooks h -> wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  gauges_is_included_checked_hc h s1 s2 = gauges_is_included_checked s1 s2.
Proof.
  intros h [| g1] [| g2] Hh H1 H2; unfold gauges_is_included_checked, gauges_is_included_checked_hc;
    try reflexivity.
  destruct H1 as [Hw1 _]; destruct H2 as [Hw2 _].
  apply g_is_included_hc_eq; assumption.
Qed.

Theorem gauges_join_checked_hc_eq : forall h s1 s2,
  wf_gauges_hc_hooks h -> wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  gauges_join_checked_hc h s1 s2 = gauges_join_checked s1 s2.
Proof.
  intros h [| g1] [| g2] Hh H1 H2; unfold gauges_join_checked, gauges_join_checked_hc;
    try reflexivity.
  destruct H1 as [Hw1 _]; destruct H2 as [Hw2 _].
  rewrite (g_join_hc_eq h g1 g2 Hh Hw1 Hw2). reflexivity.
Qed.

Theorem gauges_widen_checked_hc_eq : forall h stmt s1 s2,
  wf_gauges_hc_hooks h -> wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  gauges_widen_checked_hc h stmt s1 s2 = gauges_widen_checked stmt s1 s2.
Proof.
  intros h stmt [| g1] [| g2] Hh H1 H2; unfold gauges_widen_checked, gauges_widen_checked_hc;
    try reflexivity.
  destruct H1 as [Hw1 _]; destruct H2 as [Hw2 _].
  rewrite (g_widen_hc_eq h stmt g1 g2 Hh Hw1 Hw2). reflexivity.
Qed.

Theorem gauges_inc_checked_hc_eq : forall h s,
  wf_gauges_hc_hooks h -> wf_gstate_ext s ->
  gauges_inc_checked_hc h s = gauges_inc_checked s.
Proof.
  intros h [| gs] Hh Hwf; unfold gauges_inc_checked, gauges_inc_checked_hc; [reflexivity |].
  destruct Hwf as [Hwfg _]. rewrite (g_inc_hc_eq h gs Hh Hwfg). reflexivity.
Qed.

Theorem gauges_leave_loop_checked_hc_eq : forall h lid s,
  wf_gauges_hc_hooks h -> wf_gstate_ext s ->
  gauges_leave_loop_checked_hc h lid s = gauges_leave_loop_checked lid s.
Proof.
  intros h lid [| gs] Hh Hwf;
    unfold gauges_leave_loop_checked, gauges_leave_loop_checked_hc; [reflexivity |].
  destruct Hwf as [Hwfg _]. rewrite (g_leave_loop_hc_eq h lid gs Hh Hwfg). reflexivity.
Qed.

Theorem gauges_kill_bases_checked_hc_eq : forall h bs s,
  wf_gauges_hc_hooks h -> wf_gstate_ext s ->
  gauges_kill_bases_checked_hc h bs s = gauges_kill_bases_checked bs s.
Proof.
  intros h bs [| gs] Hh Hwf;
    unfold gauges_kill_bases_checked, gauges_kill_bases_checked_hc; [reflexivity |].
  destruct Hwf as [Hwfg _].
  destruct (filter (fun b => negb (b =? base_null)) bs) as [| b tl]; [reflexivity |].
  rewrite (g_kill_list_hc_eq h (b :: tl) gs Hh Hwfg). reflexivity.
Qed.

Theorem gauges_kill_pset_checked_hc_sound : forall h ks s cs env',
  wf_gauges_hc_hooks h -> wf_pset ks -> wf_gstate_ext s ->
  gamma_gstate_ext s cs ->
  (forall b', ps_mem b' ks = false -> env' b' = gc_env cs b') ->
  wf_gstate_ext (gauges_kill_pset_checked_hc h ks s) /\
  gamma_gstate_ext (gauges_kill_pset_checked_hc h ks s) (mk_gcs env' (gc_lams cs)).
Proof.
  intros h ks [| gs] cs env' Hh Hks Hwf Hg Henv; [split; exact I |].
  destruct Hwf as [Hwfg Hnd].
  unfold gauges_kill_pset_checked_hc.
  destruct (ps_is_empty ks) eqn:Eemp.
  - split; [split; assumption |].
    destruct Hg as [HL Hs]. split; [exact HL |].
    intros b v Hf. cbn [gc_env gc_lams].
    assert (Hmem : ps_mem b ks = false).
    { destruct ks; [reflexivity | discriminate Eemp | discriminate Eemp]. }
    rewrite (Henv b Hmem). apply Hs. exact Hf.
  - rewrite (g_kill_pset_hc_eq h ks gs Hh Hks Hwfg).
    split.
    + apply gauges_wrap_wf.
      * apply g_kill_pset_wf; assumption.
      * rewrite g_kill_pset_loops_ids; exact Hnd.
    + apply gauges_wrap_sound. apply g_kill_pset_sound; assumption.
Qed.

Theorem gauges_start_call_checked_hc_eq : forall h args,
  wf_gauges_hc_hooks h ->
  (forall b v, In (b, Some v) args -> wf_gv v) ->
  gauges_start_call_checked_hc h args = gauges_start_call_checked args.
Proof.
  intros h args Hh Hargs.
  unfold gauges_start_call_checked, gauges_start_call_checked_hc.
  rewrite (g_start_call_hc_eq h args Hh Hargs). reflexivity.
Qed.

Theorem gauges_assign_cexp_hc_eq : forall h cfg s d ce,
  wf_gauges_hc_hooks h -> wf_gstate_ext s ->
  gauges_assign_cexp_hc h cfg s d ce = gauges_assign_cexp cfg s d ce.
Proof.
  intros h cfg [| gs] d ce Hh Hwf;
    unfold gauges_assign_cexp, gauges_assign_cexp_hc; [reflexivity |].
  destruct Hwf as [Hwfg _].
  rewrite (g_assign_hc_eq h cfg gs d (lower_gauge_cexp ce) Hh Hwfg). reflexivity.
Qed.
