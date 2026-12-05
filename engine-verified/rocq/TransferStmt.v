(** * TransferStmt: statement transfer functions and fixpoint engine.

    Statement semantics of the Eva interpreter core ([Cvalue_transfer] and
    the widening / narrowing loop iteration), over upstream CompCert 3.18
    [Clight.statement], generic over the evaluator record
    [EngineTypes.eval_ops].

    Contents:
    - Section 1: local alarm-set helpers ([ts_as_join], ...);
    - Section 2: the lattice of temporaries;
    - Section 3: the state lattice ([st_join], [st_widen], [st_narrow],
      [st_is_included]) and the outcome lattice ([out_join], ...);
    - Section 4: the post-fixpoint solver [fixpoint_loop];
    - Section 5: the per-statement transfer functions;
    - Section 6: the generic statement transfer [transfer_stmt_g], proved
      against [ClightBigstep.exec_stmt] for every evaluator that is sound
      ([eval_ops_sound]) and total on well-formedness ([eval_ops_wf]);
    - Section 7: boolean well-formedness checkers and the guarded
      evaluator [ts_guard_ops], which turns any sound evaluator into one
      that also satisfies [eval_ops_wf];
    - Section 8: [transfer_stmt] / [analyze_stmt] and the headline theorems,
      which only assume [eval_ops_sound ops].

    Alarm sites: a statement analyzed at site [n] evaluates its own
    expressions at site [n]; its first sub-statement is analyzed at site
    [2 * n] and its second one at site [2 * n + 1] ([analyze_stmt] starts at
    site [1], so sites are the positions of a binary tree).  No soundness
    result depends on this numbering. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Globalenvs Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import BitVal TrOffset VOrUninit OffsetmapSpec.
From OffsetmapVerified Require Import OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes CvalApi CvalSpec CvalLattice.
From CvalueVerified Require CvalForwardBackward CvalCompCertBridge CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes LmapModel ModelCompCertBridge.
From ModelVerified Require LocationsSpec.
From EngineVerified Require Import EngineTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Local alarm-set helpers                                        *)
(** ========================================================================= *)

Lemma am_Forall_find : forall A (P : Z * A -> Prop) (m : list (Z * A)),
  sorted_keys m ->
  (Forall P m <-> forall k v, am_find k m = Some v -> P (k, v)).
Proof.
  intros A P m Hs. rewrite Forall_forall. split.
  - intros H k v Hf. apply H. apply am_find_In; assumption.
  - intros H [k v] Hin. apply H. apply am_find_In; assumption.
Qed.

Definition ts_status_eqb (a b : alarm_status) : bool :=
  match a, b with
  | STTrue, STTrue => true
  | STFalse, STFalse => true
  | STUnknown, STUnknown => true
  | _, _ => false
  end.

Lemma ts_status_eqb_spec : forall a b, ts_status_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; congruence. Qed.

Lemma ts_status_eqb_refl : forall a, ts_status_eqb a a = true.
Proof. intros []; reflexivity. Qed.

(** Pointwise join of statuses ([Alarmset.Status.join]). *)
Definition ts_status_join (a b : alarm_status) : alarm_status :=
  if ts_status_eqb a b then a else STUnknown.

(** Pointwise inclusion of statuses. *)
Definition ts_status_incl (a b : alarm_status) : bool :=
  match b with
  | STUnknown => true
  | _ => ts_status_eqb a b
  end.

Definition ts_as_mk (d : alarm_status) (m : list (Z * alarm_status)) : alarmset :=
  match d with
  | STTrue => ASJust m
  | _ => ASAllBut m
  end.

Definition ts_norm (d s : alarm_status) : option alarm_status :=
  if ts_status_eqb s d then None else Some s.

(** Pointwise join of two alarm sets (the union of the alarms of two
    program paths, or of two parts of a statement). *)
Definition ts_as_join (a1 a2 : alarmset) : alarmset :=
  let d1 := as_default a1 in
  let d2 := as_default a2 in
  let d := ts_status_join d1 d2 in
  ts_as_mk d
    (am_merge (fun _ s1 s2 => ts_norm d (ts_status_join s1 s2))
       (fun _ s1 => ts_norm d (ts_status_join s1 d2))
       (fun _ s2 => ts_norm d (ts_status_join d1 s2))
       (as_get a1) (as_get a2)).

Lemma ts_join_default_cases : forall a1 a2,
  ts_status_join (as_default a1) (as_default a2) = STTrue \/
  ts_status_join (as_default a1) (as_default a2) = STUnknown.
Proof. intros [m1 | m1] [m2 | m2]; simpl; auto. Qed.

Lemma ts_as_mk_get : forall d m, as_get (ts_as_mk d m) = m.
Proof. intros [] m; reflexivity. Qed.

Lemma ts_as_mk_default : forall d m, d <> STFalse -> as_default (ts_as_mk d m) = d.
Proof. intros [] m H; try reflexivity. congruence. Qed.

Lemma ts_as_join_wf : forall a1 a2,
  wf_alarmset a1 -> wf_alarmset a2 -> wf_alarmset (ts_as_join a1 a2).
Proof.
  intros a1 a2 [Hs1 _] [Hs2 _]. unfold ts_as_join.
  set (d := ts_status_join (as_default a1) (as_default a2)).
  assert (Hd : d <> STFalse).
  { destruct (ts_join_default_cases a1 a2) as [E | E]; fold d in E; congruence. }
  unfold wf_alarmset. rewrite ts_as_mk_get, (ts_as_mk_default _ _ Hd).
  assert (Hsm : sorted_keys
    (am_merge (fun _ s1 s2 => ts_norm d (ts_status_join s1 s2))
       (fun _ s1 => ts_norm d (ts_status_join s1 (as_default a2)))
       (fun _ s2 => ts_norm d (ts_status_join (as_default a1) s2))
       (as_get a1) (as_get a2))) by (apply am_merge_sorted; assumption).
  split; [exact Hsm |].
  apply am_Forall_find; [exact Hsm |].
  intros k v H. rewrite am_find_merge in H by assumption. simpl.
  destruct (am_find k (as_get a1)) as [s1 |], (am_find k (as_get a2)) as [s2 |];
    simpl in H; try discriminate; unfold ts_norm in H;
    match type of H with
    | (if ts_status_eqb ?x ?y then _ else _) = _ =>
        destruct (ts_status_eqb x y) eqn:E; [discriminate |];
        inversion H; subst; intro Hc; rewrite Hc, ts_status_eqb_refl in E; discriminate
    end.
Qed.

Lemma ts_as_join_find : forall a1 a2 k,
  wf_alarmset a1 -> wf_alarmset a2 ->
  as_find k (ts_as_join a1 a2) = ts_status_join (as_find k a1) (as_find k a2).
Proof.
  intros a1 a2 k [Hs1 _] [Hs2 _]. unfold ts_as_join, as_find.
  set (d := ts_status_join (as_default a1) (as_default a2)).
  assert (Hd : d <> STFalse).
  { destruct (ts_join_default_cases a1 a2) as [E | E]; fold d in E; congruence. }
  rewrite ts_as_mk_get, (ts_as_mk_default _ _ Hd).
  rewrite am_find_merge by assumption.
  destruct (am_find k (as_get a1)) as [s1 |], (am_find k (as_get a2)) as [s2 |];
    simpl; try reflexivity; unfold ts_norm;
    match goal with
    | |- match (if ts_status_eqb ?x ?y then _ else _) with _ => _ end = _ =>
        destruct (ts_status_eqb x y) eqn:E; [| reflexivity];
        apply ts_status_eqb_spec in E; symmetry; exact E
    end.
Qed.

(** If one of the two alarm sets holds for an interpretation, their join
    holds for it. *)
Lemma ts_as_join_holds : forall I a1 a2,
  wf_alarmset a1 -> wf_alarmset a2 ->
  as_holds I a1 \/ as_holds I a2 -> as_holds I (ts_as_join a1 a2).
Proof.
  intros I a1 a2 W1 W2 H key. rewrite ts_as_join_find by assumption.
  unfold ts_status_join.
  destruct (ts_status_eqb (as_find key a1) (as_find key a2)) eqn:E; [| exact Logic.I].
  apply ts_status_eqb_spec in E. destruct H as [H | H].
  - apply H.
  - rewrite E. apply H.
Qed.

Definition ts_as_is_included (a1 a2 : alarmset) : bool :=
  ts_status_incl (as_default a1) (as_default a2) &&
  am_forall2 (fun _ s1 s2 => ts_status_incl s1 s2)
    (fun _ s1 => ts_status_incl s1 (as_default a2))
    (fun _ s2 => ts_status_incl (as_default a1) s2)
    (as_get a1) (as_get a2).

Lemma ts_as_is_included_find : forall a1 a2 k,
  wf_alarmset a1 -> wf_alarmset a2 ->
  ts_as_is_included a1 a2 = true ->
  ts_status_incl (as_find k a1) (as_find k a2) = true.
Proof.
  intros a1 a2 k [Hs1 _] [Hs2 _] H. unfold ts_as_is_included in H.
  apply andb_true_iff in H. destruct H as [Hd H].
  rewrite am_forall2_spec in H by assumption. specialize (H k).
  unfold as_find, forall2_prop in *.
  destruct (am_find k (as_get a1)) as [s1 |], (am_find k (as_get a2)) as [s2 |];
    assumption.
Qed.

(** Boolean checker for [wf_alarmset]. *)
Fixpoint ts_sorted_b (l : list Z) : bool :=
  match l with
  | [] => true
  | x :: r =>
      match r with
      | [] => true
      | y :: _ => Z.ltb x y && ts_sorted_b r
      end
  end.

Lemma ts_sorted_b_sound : forall l, ts_sorted_b l = true -> CvalTypes.sorted_strict l.
Proof.
  induction l as [| x r IH]; intros H; [exact I |].
  destruct r as [| y r']; [exact I |].
  cbn [ts_sorted_b] in H. apply andb_true_iff in H. destruct H as [H1 H2].
  split; [apply Z.ltb_lt; exact H1 | apply IH; exact H2].
Qed.

Definition ts_wf_alarmset_b (a : alarmset) : bool :=
  ts_sorted_b (map fst (as_get a)) &&
  forallb (fun kv => negb (ts_status_eqb (snd kv) (as_default a))) (as_get a).

Lemma ts_wf_alarmset_b_sound : forall a, ts_wf_alarmset_b a = true -> wf_alarmset a.
Proof.
  intros a H. unfold ts_wf_alarmset_b in H. apply andb_true_iff in H.
  destruct H as [H1 H2]. split.
  - apply ts_sorted_b_sound. exact H1.
  - apply Forall_forall. intros kv Hin. rewrite forallb_forall in H2.
    specialize (H2 kv Hin). apply negb_true_iff in H2. intro Hc.
    rewrite Hc, ts_status_eqb_refl in H2. discriminate.
Qed.

(** ========================================================================= *)
(** Section 2: The lattice of temporaries                                     *)
(** ========================================================================= *)

Lemma engine_sc_pos : 1 <= engine_sc.
Proof. cbv. discriminate. Qed.

Lemma engine_sc_nonneg : 0 <= engine_sc.
Proof. cbv. discriminate. Qed.

Lemma gamma_cc_val_mono : forall sg v1 v2 v,
  (forall c, CvalTypes.gamma_cval v1 c -> CvalTypes.gamma_cval v2 c) ->
  CvalCompCertBridge.gamma_cc_val engine_bm sg v1 v ->
  CvalCompCertBridge.gamma_cc_val engine_bm sg v2 v.
Proof.
  intros sg v1 v2 v H. unfold CvalCompCertBridge.gamma_cc_val.
  destruct v; auto.
Qed.

Lemma gamma_cc_val_meet : forall sg v1 v2 v3 v,
  (forall c, CvalTypes.gamma_cval v1 c -> CvalTypes.gamma_cval v2 c ->
             CvalTypes.gamma_cval v3 c) ->
  CvalCompCertBridge.gamma_cc_val engine_bm sg v1 v ->
  CvalCompCertBridge.gamma_cc_val engine_bm sg v2 v ->
  CvalCompCertBridge.gamma_cc_val engine_bm sg v3 v.
Proof.
  intros sg v1 v2 v3 v H. unfold CvalCompCertBridge.gamma_cc_val.
  destruct v; auto.
Qed.

Lemma wf_temps_find : forall tm k tv,
  wf_temps tm -> am_find k tm = Some tv -> 0 < k /\ wf_tval tv.
Proof.
  intros tm k tv [Hs Hf] H. apply am_find_In in H; [| exact Hs].
  rewrite Forall_forall in Hf. exact (Hf _ H).
Qed.

Lemma wf_temps_intro : forall tm,
  sorted_keys tm ->
  (forall k tv, am_find k tm = Some tv -> 0 < k /\ wf_tval tv) ->
  wf_temps tm.
Proof.
  intros tm Hs H. split; [exact Hs |].
  apply Forall_forall. intros [k tv] Hin. apply (H k tv).
  apply am_find_In; assumption.
Qed.

Lemma wf_temps_nil : wf_temps [].
Proof. split; [exact I | constructor]. Qed.

(** Pointwise combination: a temporary bound on one side only, or with
    different signedness, becomes unbound (unconstrained). *)
Definition tv_combine (f : CvalTypes.cval -> CvalTypes.cval -> CvalTypes.cval)
  (_ : Z) (t1 t2 : tval) : option tval :=
  if Bool.eqb (tv_signed t1) (tv_signed t2)
  then Some (mk_tval (tv_signed t1) (f (tv_val t1) (tv_val t2)))
  else None.

Definition tm_combine (f : CvalTypes.cval -> CvalTypes.cval -> CvalTypes.cval)
  (tm1 tm2 : temp_map) : temp_map :=
  am_merge (tv_combine f) (fun _ _ => None) (fun _ _ => None) tm1 tm2.

Lemma tm_combine_wf : forall f tm1 tm2,
  (forall v1 v2, CvalTypes.wf_cval engine_sc v1 -> CvalTypes.wf_cval engine_sc v2 ->
                 CvalTypes.wf_cval engine_sc (f v1 v2)) ->
  wf_temps tm1 -> wf_temps tm2 -> wf_temps (tm_combine f tm1 tm2).
Proof.
  intros f tm1 tm2 Hf W1 W2. apply wf_temps_intro.
  - apply am_merge_sorted; [exact (proj1 W1) | exact (proj1 W2)].
  - intros k tv H. unfold tm_combine in H.
    rewrite am_find_merge in H; [| exact (proj1 W1) | exact (proj1 W2)].
    destruct (am_find k tm1) as [t1 |] eqn:E1, (am_find k tm2) as [t2 |] eqn:E2;
      simpl in H; try discriminate.
    unfold tv_combine in H.
    destruct (Bool.eqb (tv_signed t1) (tv_signed t2)); [| discriminate].
    inversion H; subst tv.
    destruct (wf_temps_find _ _ _ W1 E1) as [Hk Hw1].
    destruct (wf_temps_find _ _ _ W2 E2) as [_ Hw2].
    split; [exact Hk |]. unfold wf_tval. simpl. apply Hf; assumption.
Qed.

Lemma tm_combine_sound_l : forall f tm1 tm2 le,
  (forall v1 v2 c, CvalTypes.wf_cval engine_sc v1 -> CvalTypes.wf_cval engine_sc v2 ->
                   CvalTypes.gamma_cval v1 c -> CvalTypes.gamma_cval (f v1 v2) c) ->
  wf_temps tm1 -> wf_temps tm2 ->
  gamma_temps tm1 le -> gamma_temps (tm_combine f tm1 tm2) le.
Proof.
  intros f tm1 tm2 le Hf W1 W2 G id tv v H Hle. unfold tm_combine in H.
  rewrite am_find_merge in H; [| exact (proj1 W1) | exact (proj1 W2)].
  destruct (am_find (Z.pos id) tm1) as [t1 |] eqn:E1,
           (am_find (Z.pos id) tm2) as [t2 |] eqn:E2;
    simpl in H; try discriminate.
  unfold tv_combine in H.
  destruct (Bool.eqb (tv_signed t1) (tv_signed t2)); [| discriminate].
  inversion H; subst tv. specialize (G id t1 v E1 Hle).
  unfold gamma_tval in *. simpl.
  eapply gamma_cc_val_mono; [| exact G]. intros c.
  apply Hf; [exact (proj2 (wf_temps_find _ _ _ W1 E1))
            | exact (proj2 (wf_temps_find _ _ _ W2 E2))].
Qed.

Lemma tm_combine_sound_r : forall f tm1 tm2 le,
  (forall v1 v2 c, CvalTypes.wf_cval engine_sc v1 -> CvalTypes.wf_cval engine_sc v2 ->
                   CvalTypes.gamma_cval v2 c -> CvalTypes.gamma_cval (f v1 v2) c) ->
  wf_temps tm1 -> wf_temps tm2 ->
  gamma_temps tm2 le -> gamma_temps (tm_combine f tm1 tm2) le.
Proof.
  intros f tm1 tm2 le Hf W1 W2 G id tv v H Hle. unfold tm_combine in H.
  rewrite am_find_merge in H; [| exact (proj1 W1) | exact (proj1 W2)].
  destruct (am_find (Z.pos id) tm1) as [t1 |] eqn:E1,
           (am_find (Z.pos id) tm2) as [t2 |] eqn:E2;
    simpl in H; try discriminate.
  unfold tv_combine in H.
  destruct (Bool.eqb (tv_signed t1) (tv_signed t2)) eqn:Eb; [| discriminate].
  apply Bool.eqb_prop in Eb.
  inversion H; subst tv. specialize (G id t2 v E2 Hle).
  unfold gamma_tval in *. simpl. rewrite Eb.
  eapply gamma_cc_val_mono; [| exact G]. intros c.
  apply Hf; [exact (proj2 (wf_temps_find _ _ _ W1 E1))
            | exact (proj2 (wf_temps_find _ _ _ W2 E2))].
Qed.

(** Narrowing keeps every binding of both sides. *)
Definition tv_narrow (_ : Z) (t1 t2 : tval) : option tval :=
  if Bool.eqb (tv_signed t1) (tv_signed t2)
  then Some (mk_tval (tv_signed t1) (CvalLattice.cv_narrow (tv_val t1) (tv_val t2)))
  else Some t1.

Definition tm_narrow (tm1 tm2 : temp_map) : temp_map :=
  am_merge tv_narrow (fun _ t => Some t) (fun _ t => Some t) tm1 tm2.

Lemma tm_narrow_wf : forall tm1 tm2,
  wf_temps tm1 -> wf_temps tm2 -> wf_temps (tm_narrow tm1 tm2).
Proof.
  intros tm1 tm2 W1 W2. apply wf_temps_intro.
  - apply am_merge_sorted; [exact (proj1 W1) | exact (proj1 W2)].
  - intros k tv H. unfold tm_narrow in H.
    rewrite am_find_merge in H; [| exact (proj1 W1) | exact (proj1 W2)].
    destruct (am_find k tm1) as [t1 |] eqn:E1, (am_find k tm2) as [t2 |] eqn:E2;
      simpl in H; try discriminate.
    + unfold tv_narrow in H.
      destruct (wf_temps_find _ _ _ W1 E1) as [Hk Hw1].
      destruct (wf_temps_find _ _ _ W2 E2) as [_ Hw2].
      destruct (Bool.eqb (tv_signed t1) (tv_signed t2)); inversion H; subst tv.
      * split; [exact Hk |]. unfold wf_tval. simpl.
        exact (CvalLattice.cv_narrow_wf engine_sc _ _ engine_sc_nonneg Hw1 Hw2).
      * split; assumption.
    + inversion H; subst tv. exact (wf_temps_find _ _ _ W1 E1).
    + inversion H; subst tv. exact (wf_temps_find _ _ _ W2 E2).
Qed.

Lemma tm_narrow_sound : forall tm1 tm2 le,
  wf_temps tm1 -> wf_temps tm2 ->
  gamma_temps tm1 le -> gamma_temps tm2 le -> gamma_temps (tm_narrow tm1 tm2) le.
Proof.
  intros tm1 tm2 le W1 W2 G1 G2 id tv v H Hle. unfold tm_narrow in H.
  rewrite am_find_merge in H; [| exact (proj1 W1) | exact (proj1 W2)].
  destruct (am_find (Z.pos id) tm1) as [t1 |] eqn:E1,
           (am_find (Z.pos id) tm2) as [t2 |] eqn:E2;
    simpl in H; try discriminate.
  - unfold tv_narrow in H.
    specialize (G1 id t1 v E1 Hle). specialize (G2 id t2 v E2 Hle).
    destruct (Bool.eqb (tv_signed t1) (tv_signed t2)) eqn:Eb; inversion H; subst tv.
    + apply Bool.eqb_prop in Eb. unfold gamma_tval in *. simpl. rewrite <- Eb in G2.
      eapply gamma_cc_val_meet; [| exact G1 | exact G2]. intros c.
      apply (CvalLattice.cv_narrow_sound engine_sc);
        [exact (proj2 (wf_temps_find _ _ _ W1 E1))
        | exact (proj2 (wf_temps_find _ _ _ W2 E2))].
    + exact G1.
  - inversion H; subst tv. exact (G1 id t1 v E1 Hle).
  - inversion H; subst tv. exact (G2 id t2 v E2 Hle).
Qed.

(** Inclusion: every temporary bound on the right must be bound on the left
    with the same signedness and an included value. *)
Definition tm_is_included (tm1 tm2 : temp_map) : bool :=
  am_forall2
    (fun _ t1 t2 => Bool.eqb (tv_signed t1) (tv_signed t2) &&
                    CvalLattice.cv_is_included (tv_val t1) (tv_val t2))
    (fun _ _ => true) (fun _ _ => false) tm1 tm2.

Lemma tm_is_included_sound : forall tm1 tm2 le,
  wf_temps tm1 -> wf_temps tm2 -> tm_is_included tm1 tm2 = true ->
  gamma_temps tm1 le -> gamma_temps tm2 le.
Proof.
  intros tm1 tm2 le W1 W2 Hi G id t2 v E2 Hle. unfold tm_is_included in Hi.
  rewrite am_forall2_spec in Hi; [| exact (proj1 W1) | exact (proj1 W2)].
  specialize (Hi (Z.pos id)). unfold forall2_prop in Hi. rewrite E2 in Hi.
  destruct (am_find (Z.pos id) tm1) as [t1 |] eqn:E1; [| discriminate].
  apply andb_true_iff in Hi. destruct Hi as [Eb Hi]. apply Bool.eqb_prop in Eb.
  specialize (G id t1 v E1 Hle). unfold gamma_tval in *. rewrite <- Eb.
  eapply gamma_cc_val_mono; [| exact G].
  apply (CvalLattice.cv_is_included_sound engine_sc);
    [exact (proj2 (wf_temps_find _ _ _ W1 E1))
    | exact (proj2 (wf_temps_find _ _ _ W2 E2)) | exact Hi].
Qed.

(** ========================================================================= *)
(** Section 3: The state lattice                                              *)
(** ========================================================================= *)

Lemma gamma_mem_inv : forall env st M,
  gamma_mem env st M ->
  st = MTop \/
  exists cs, match_cstate M cs /\ match_env env M cs /\ live_all M cs /\
             gamma_model env cc_le st cs.
Proof. intros env [| | m] M H; [right; exact H | left; reflexivity | right; exact H]. Qed.

Lemma gamma_mem_intro : forall env st M,
  (exists cs, match_cstate M cs /\ match_env env M cs /\ live_all M cs /\
              gamma_model env cc_le st cs) ->
  gamma_mem env st M.
Proof. intros env [| | m] M H; [exact H | exact I | exact H]. Qed.

Lemma gamma_mem_lift : forall env m m' M,
  (m = MTop -> m' = MTop) ->
  (forall cs, gamma_model env cc_le m cs -> gamma_model env cc_le m' cs) ->
  gamma_mem env m M -> gamma_mem env m' M.
Proof.
  intros env m m' M Ht Hc H.
  destruct (gamma_mem_inv _ _ _ H) as [E | (cs & A & B & C & D)].
  - rewrite (Ht E). exact I.
  - apply gamma_mem_intro. exists cs. auto.
Qed.

(** Two concrete witnesses of the same CompCert memory agree on every
    positive base; when the [NULL] base is invalid they describe the same
    abstract memories. *)
Lemma gamma_model_switch : forall env st M cs1 cs2,
  bi_validity (env 0) = VInvalid ->
  match_cstate M cs1 -> live_all M cs1 ->
  match_cstate M cs2 -> live_all M cs2 ->
  gamma_model env cc_le st cs2 -> gamma_model env cc_le st cs1.
Proof.
  intros env [| | m] M cs1 cs2 H0 [Hv1 Hm1] Hl1 [Hv2 Hm2] Hl2 Hg; simpl in *;
    try exact Hg.
  intros b Hb. destruct (Z.eq_dec b 0) as [E | E].
  - subst b. unfold gamma_base. rewrite H0. exact I.
  - assert (Hpos : 0 < b) by lia. specialize (Hg b Hb).
    assert (Hlive : cs_live cs1 b = cs_live cs2 b).
    { destruct (cs_live cs1 b) eqn:E1, (cs_live cs2 b) eqn:E2; try reflexivity.
      - rewrite (Hl2 b Hpos (Hv1 b Hpos E1)) in E2. discriminate.
      - rewrite (Hl1 b Hpos (Hv2 b Hpos E2)) in E1. discriminate. }
    rewrite Hlive. eapply gamma_base_ext; [| exact Hg].
    intros p. rewrite (Hm1 b Hpos p), (Hm2 b Hpos p). reflexivity.
Qed.

(** Narrowing of memories: [m_narrow] when the [NULL] base is invalid (the
    concrete witnesses of the two sides can then be identified), the first
    memory otherwise. *)
Definition ts_m_narrow (env : model_env) (m1 m2 : model) : model :=
  match bi_validity (env 0) with
  | VInvalid => m_narrow env cc_le m1 m2
  | _ => m1
  end.

Lemma ts_m_narrow_wf : forall env m1 m2,
  wf_model env m1 -> wf_model env m2 -> wf_model env (ts_m_narrow env m1 m2).
Proof.
  intros env m1 m2 W1 W2. unfold ts_m_narrow.
  destruct (bi_validity (env 0)); try exact W1.
  apply m_narrow_wf; assumption.
Qed.

Lemma ts_m_narrow_sound : forall env m1 m2 M,
  wf_model env m1 -> wf_model env m2 ->
  gamma_mem env m1 M -> gamma_mem env m2 M -> gamma_mem env (ts_m_narrow env m1 m2) M.
Proof.
  intros env m1 m2 M W1 W2 G1 G2. unfold ts_m_narrow.
  destruct (bi_validity (env 0)) eqn:E0; try exact G1.
  destruct (gamma_mem_inv _ _ _ G1) as [E1 | (cs1 & A1 & B1 & C1 & D1)].
  - subst m1. destruct m2; exact G2.
  - destruct (gamma_mem_inv _ _ _ G2) as [E2 | (cs2 & A2 & B2 & C2 & D2)].
    + subst m2. destruct m1; exact G1.
    + apply gamma_mem_intro. exists cs1.
      split; [exact A1 |]. split; [exact B1 |]. split; [exact C1 |].
      apply m_narrow_sound; try assumption.
      eapply gamma_model_switch; eassumption.
Qed.

Definition st_set_alarms (al : alarmset) (st : abs_state) : abs_state :=
  match st with
  | ASBottom => ASBottom
  | ASState tm mem _ => ASState tm mem al
  end.

Definition st_add_alarms (al : alarmset) (st : abs_state) : abs_state :=
  match st with
  | ASBottom => ASBottom
  | ASState tm mem a => ASState tm mem (ts_as_join a al)
  end.

Lemma gamma_state_set_alarms : forall ax al st c,
  gamma_state ax (st_set_alarms al st) c <-> gamma_state ax st c.
Proof. intros ax al [| tm mem a] c; simpl; tauto. Qed.

Lemma gamma_state_add_alarms : forall ax al st c,
  gamma_state ax (st_add_alarms al st) c <-> gamma_state ax st c.
Proof. intros ax al [| tm mem a] c; simpl; tauto. Qed.

Lemma st_set_alarms_wf : forall ax al st,
  wf_alarmset al -> wf_state ax st -> wf_state ax (st_set_alarms al st).
Proof. intros ax al [| tm mem a] Ha W; simpl in *; [exact I | tauto]. Qed.

Lemma st_add_alarms_wf : forall ax al st,
  wf_alarmset al -> wf_state ax st -> wf_state ax (st_add_alarms al st).
Proof.
  intros ax al [| tm mem a] Ha W; simpl in *; [exact I |].
  destruct W as (W1 & W2 & W3).
  split; [exact W1 |]. split; [exact W2 |]. apply ts_as_join_wf; assumption.
Qed.

Definition st_join (ax : actx) (a b : abs_state) : abs_state :=
  match a, b with
  | ASBottom, _ => b
  | _, ASBottom => a
  | ASState t1 m1 a1, ASState t2 m2 a2 =>
      ASState (tm_combine (CvalLattice.cv_join engine_sc) t1 t2)
        (m_join (ax_menv ax) m1 m2) (ts_as_join a1 a2)
  end.

Definition st_widen (ax : actx) (hints : list Z) (a b : abs_state) : abs_state :=
  match a, b with
  | ASBottom, _ => b
  | _, ASBottom => a
  | ASState t1 m1 a1, ASState t2 m2 a2 =>
      ASState (tm_combine (CvalLattice.cv_widen engine_sc hints) t1 t2)
        (m_widen (ax_menv ax) m1 m2) (ts_as_join a1 a2)
  end.

Definition st_narrow (ax : actx) (a b : abs_state) : abs_state :=
  match a, b with
  | ASBottom, _ => ASBottom
  | _, ASBottom => ASBottom
  | ASState t1 m1 a1, ASState t2 m2 a2 =>
      ASState (tm_narrow t1 t2) (ts_m_narrow (ax_menv ax) m1 m2) a1
  end.

Definition st_is_included (ax : actx) (a b : abs_state) : bool :=
  match a, b with
  | ASBottom, _ => true
  | _, ASBottom => false
  | ASState t1 m1 a1, ASState t2 m2 a2 =>
      tm_is_included t1 t2 && m_is_included (ax_menv ax) m1 m2 &&
      ts_as_is_included a1 a2
  end.

Lemma wf_state_as : forall ax tm mem al,
  wf_temps tm -> wf_model (ax_menv ax) mem -> wf_alarmset al ->
  wf_state ax (ASState tm mem al).
Proof. intros. simpl. auto. Qed.

Lemma st_join_wf : forall ax a b,
  wf_state ax a -> wf_state ax b -> wf_state ax (st_join ax a b).
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] Wa Wb; simpl st_join; try assumption.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  apply wf_state_as.
  - apply tm_combine_wf; try assumption. apply CvalLattice.cv_join_wf.
  - apply m_join_wf; assumption.
  - apply ts_as_join_wf; assumption.
Qed.

Lemma st_widen_wf : forall ax hints a b,
  wf_state ax a -> wf_state ax b -> wf_state ax (st_widen ax hints a b).
Proof.
  intros ax hints [| t1 m1 a1] [| t2 m2 a2] Wa Wb; simpl st_widen; try assumption.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  apply wf_state_as.
  - apply tm_combine_wf; try assumption. apply CvalLattice.cv_widen_wf.
  - apply m_widen_wf; assumption.
  - apply ts_as_join_wf; assumption.
Qed.

Lemma st_narrow_wf : forall ax a b,
  wf_state ax a -> wf_state ax b -> wf_state ax (st_narrow ax a b).
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] Wa Wb; simpl st_narrow; try exact I.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  apply wf_state_as.
  - apply tm_narrow_wf; assumption.
  - apply ts_m_narrow_wf; assumption.
  - exact A3.
Qed.

Lemma st_join_sound_l : forall ax a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax a c -> gamma_state ax (st_join ax a b) c.
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] c Wa Wb G; simpl st_join; try assumption;
    try contradiction.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  destruct G as [G1 G2]. split.
  - apply tm_combine_sound_l; try assumption.
    intros v1 v2 cc W1 W2 Hc. apply CvalLattice.cv_join_sound; auto.
  - eapply gamma_mem_lift; [| | exact G2].
    + intros E. subst m1. destruct m2; reflexivity.
    + intros cs. apply m_join_sound_l; assumption.
Qed.

Lemma st_join_sound_r : forall ax a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax b c -> gamma_state ax (st_join ax a b) c.
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] c Wa Wb G; simpl st_join; try assumption;
    try contradiction.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  destruct G as [G1 G2]. split.
  - apply tm_combine_sound_r; try assumption.
    intros v1 v2 cc W1 W2 Hc. apply CvalLattice.cv_join_sound; auto.
  - eapply gamma_mem_lift; [| | exact G2].
    + intros E. subst m2. destruct m1; reflexivity.
    + intros cs. apply m_join_sound_r; assumption.
Qed.

Lemma st_widen_sound_l : forall ax hints a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax a c -> gamma_state ax (st_widen ax hints a b) c.
Proof.
  intros ax hints [| t1 m1 a1] [| t2 m2 a2] c Wa Wb G; simpl st_widen;
    try assumption; try contradiction.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  destruct G as [G1 G2]. split.
  - apply tm_combine_sound_l; try assumption.
    intros v1 v2 cc W1 W2 Hc. apply CvalLattice.cv_widen_sound; auto.
  - eapply gamma_mem_lift; [| | exact G2].
    + intros E. subst m1. destruct m2; reflexivity.
    + intros cs. apply m_widen_sound_l; assumption.
Qed.

Lemma st_widen_sound_r : forall ax hints a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax b c -> gamma_state ax (st_widen ax hints a b) c.
Proof.
  intros ax hints [| t1 m1 a1] [| t2 m2 a2] c Wa Wb G; simpl st_widen;
    try assumption; try contradiction.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  destruct G as [G1 G2]. split.
  - apply tm_combine_sound_r; try assumption.
    intros v1 v2 cc W1 W2 Hc. apply CvalLattice.cv_widen_sound; auto.
  - eapply gamma_mem_lift; [| | exact G2].
    + intros E. subst m2. destruct m1; reflexivity.
    + intros cs. apply m_widen_sound_r; assumption.
Qed.

Lemma st_narrow_sound : forall ax a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax a c -> gamma_state ax b c -> gamma_state ax (st_narrow ax a b) c.
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] c Wa Wb Ga Gb; simpl st_narrow;
    try contradiction.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  destruct Ga as [G1 G2]. destruct Gb as [G3 G4]. split.
  - apply tm_narrow_sound; assumption.
  - apply ts_m_narrow_sound; assumption.
Qed.

Lemma st_is_included_sound : forall ax a b c,
  wf_state ax a -> wf_state ax b -> st_is_included ax a b = true ->
  gamma_state ax a c -> gamma_state ax b c.
Proof.
  intros ax [| t1 m1 a1] [| t2 m2 a2] c Wa Wb Hi G; simpl in Hi;
    try contradiction; try discriminate.
  destruct Wa as (A1 & A2 & A3). destruct Wb as (B1 & B2 & B3).
  apply andb_true_iff in Hi. destruct Hi as [Hi H3].
  apply andb_true_iff in Hi. destruct Hi as [H1 H2].
  destruct G as [G1 G2]. split.
  - exact (tm_is_included_sound _ _ _ A1 B1 H1 G1).
  - eapply gamma_mem_lift; [| | exact G2].
    + intros E. subst m1. destruct m2; simpl in H2; try discriminate. reflexivity.
    + intros cs. apply m_is_included_sound; assumption.
Qed.

(** Outcomes. *)

Definition out_bottom : abs_out :=
  mk_abs_out ASBottom ASBottom ASBottom ASBottom (ASJust []).

Definition out_top : abs_out :=
  mk_abs_out abs_top abs_top abs_top abs_top (ASAllBut []).

Definition out_join (ax : actx) (o1 o2 : abs_out) : abs_out :=
  mk_abs_out (st_join ax (ao_normal o1) (ao_normal o2))
    (st_join ax (ao_break o1) (ao_break o2))
    (st_join ax (ao_continue o1) (ao_continue o2))
    (st_join ax (ao_return o1) (ao_return o2))
    (ts_as_join (ao_alarms o1) (ao_alarms o2)).

Lemma out_bottom_wf : forall ax, wf_out ax out_bottom.
Proof.
  intros ax. split; [exact I |]. split; [exact I |]. split; [exact I |].
  split; [exact I |]. exact wf_alarmset_none.
Qed.

Lemma out_top_wf : forall ax, wf_out ax out_top.
Proof.
  intros ax. split; [apply wf_state_top |]. split; [apply wf_state_top |].
  split; [apply wf_state_top |]. split; [apply wf_state_top |].
  exact wf_alarmset_all.
Qed.

Lemma out_top_sound : forall ax out c, gamma_out ax out_top out c.
Proof. intros ax out c. destruct out; apply gamma_state_top. Qed.

Lemma out_join_wf : forall ax o1 o2,
  wf_out ax o1 -> wf_out ax o2 -> wf_out ax (out_join ax o1 o2).
Proof.
  intros ax o1 o2 (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5).
  split; [apply st_join_wf; assumption |].
  split; [apply st_join_wf; assumption |].
  split; [apply st_join_wf; assumption |].
  split; [apply st_join_wf; assumption |].
  apply ts_as_join_wf; assumption.
Qed.

Lemma out_join_sound_l : forall ax o1 o2 out c,
  wf_out ax o1 -> wf_out ax o2 ->
  gamma_out ax o1 out c -> gamma_out ax (out_join ax o1 o2) out c.
Proof.
  intros ax o1 o2 out c (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5) G.
  unfold gamma_out in *. destruct out; simpl in *; apply st_join_sound_l; assumption.
Qed.

Lemma out_join_sound_r : forall ax o1 o2 out c,
  wf_out ax o1 -> wf_out ax o2 ->
  gamma_out ax o2 out c -> gamma_out ax (out_join ax o1 o2) out c.
Proof.
  intros ax o1 o2 out c (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5) G.
  unfold gamma_out in *. destruct out; simpl in *; apply st_join_sound_r; assumption.
Qed.

(** ========================================================================= *)
(** Section 4: The post-fixpoint solver                                       *)
(** ========================================================================= *)

(** Number of ascending iterations done with a plain join before widening. *)
Definition fp_delay : nat := 2%nat.

(** Ascending phase.  [F inv] is the abstract effect of one loop iteration
    from loop head to loop head.  The iteration stops as soon as the CHECK
    [st_is_included (st_join st (F inv)) inv] succeeds. *)
Fixpoint fp_ascend (ax : actx) (hints : list Z) (F : abs_state -> abs_state)
  (st : abs_state) (delay fuel : nat) (inv : abs_state) {struct fuel}
  : option abs_state :=
  if st_is_included ax (st_join ax st (F inv)) inv then Some inv
  else
    match fuel with
    | O => None
    | S k =>
        let next := st_join ax inv (F inv) in
        match delay with
        | O => fp_ascend ax hints F st O k (st_widen ax hints inv next)
        | S d => fp_ascend ax hints F st d k next
        end
    end.

(** Descending phase: a narrowed candidate is accepted only if the same
    CHECK succeeds for it, so no monotonicity assumption is needed. *)
Fixpoint fp_descend (ax : actx) (F : abs_state -> abs_state) (st : abs_state)
  (fuel : nat) (inv : abs_state) {struct fuel} : abs_state :=
  match fuel with
  | O => inv
  | S k =>
      let cand := st_narrow ax inv (st_join ax st (F inv)) in
      if st_is_included ax (st_join ax st (F cand)) cand
      then if st_is_included ax inv cand then inv else fp_descend ax F st k cand
      else inv
  end.

Definition fixpoint_loop (ax : actx) (hints : list Z) (wfuel nfuel : nat)
  (F : abs_state -> abs_state) (st : abs_state) : abs_state :=
  match fp_ascend ax hints F st fp_delay wfuel st with
  | None => abs_top
  | Some inv => fp_descend ax F st nfuel inv
  end.

(** A good invariant: well-formed, and the CHECK succeeds. *)
Definition fp_good (ax : actx) (F : abs_state -> abs_state) (st inv : abs_state) : Prop :=
  wf_state ax inv /\ st_is_included ax (st_join ax st (F inv)) inv = true.

Lemma fp_ascend_good : forall ax hints F st,
  (forall a, wf_state ax a -> wf_state ax (F a)) ->
  forall fuel delay inv r,
    wf_state ax inv ->
    fp_ascend ax hints F st delay fuel inv = Some r -> fp_good ax F st r.
Proof.
  intros ax hints F st HF. induction fuel as [| k IH]; intros delay inv r W H;
    cbn [fp_ascend] in H;
    destruct (st_is_included ax (st_join ax st (F inv)) inv) eqn:E.
  - inversion H; subst. split; assumption.
  - discriminate.
  - inversion H; subst. split; assumption.
  - destruct delay as [| d]; apply IH in H; try exact H.
    + apply st_widen_wf; [exact W |]. apply st_join_wf; [exact W | apply HF; exact W].
    + apply st_join_wf; [exact W | apply HF; exact W].
Qed.

Lemma fp_descend_good : forall ax F st,
  wf_state ax st ->
  (forall a, wf_state ax a -> wf_state ax (F a)) ->
  forall fuel inv, fp_good ax F st inv -> fp_good ax F st (fp_descend ax F st fuel inv).
Proof.
  intros ax F st Wst HF. induction fuel as [| k IH]; intros inv G; cbn [fp_descend];
    [exact G |].
  destruct (st_is_included ax
              (st_join ax st (F (st_narrow ax inv (st_join ax st (F inv)))))
              (st_narrow ax inv (st_join ax st (F inv)))) eqn:E; [| exact G].
  destruct (st_is_included ax inv (st_narrow ax inv (st_join ax st (F inv))));
    [exact G |].
  apply IH. split; [| exact E].
  apply st_narrow_wf; [exact (proj1 G) |].
  apply st_join_wf; [exact Wst | apply HF; exact (proj1 G)].
Qed.

Theorem fixpoint_loop_post : forall ax hints wfuel nfuel F st,
  wf_state ax st ->
  (forall a, wf_state ax a -> wf_state ax (F a)) ->
  fixpoint_loop ax hints wfuel nfuel F st = abs_top \/
  (wf_state ax (fixpoint_loop ax hints wfuel nfuel F st) /\
   st_is_included ax
     (st_join ax st (F (fixpoint_loop ax hints wfuel nfuel F st)))
     (fixpoint_loop ax hints wfuel nfuel F st) = true).
Proof.
  intros ax hints wfuel nfuel F st Wst HF. unfold fixpoint_loop.
  destruct (fp_ascend ax hints F st fp_delay wfuel st) as [inv |] eqn:E.
  - right. apply (fp_descend_good ax F st Wst HF).
    eapply fp_ascend_good; eassumption.
  - left. reflexivity.
Qed.

Theorem fixpoint_loop_wf : forall ax hints wfuel nfuel F st,
  wf_state ax st ->
  (forall a, wf_state ax a -> wf_state ax (F a)) ->
  wf_state ax (fixpoint_loop ax hints wfuel nfuel F st).
Proof.
  intros ax hints wfuel nfuel F st Wst HF.
  destruct (fixpoint_loop_post ax hints wfuel nfuel F st Wst HF) as [E | [W _]].
  - rewrite E. apply wf_state_top.
  - exact W.
Qed.

(** The result contains the entry states. *)
Theorem fixpoint_loop_init : forall ax hints wfuel nfuel F st c,
  wf_state ax st ->
  (forall a, wf_state ax a -> wf_state ax (F a)) ->
  gamma_state ax st c ->
  gamma_state ax (fixpoint_loop ax hints wfuel nfuel F st) c.
Proof.
  intros ax hints wfuel nfuel F st c Wst HF G.
  destruct (fixpoint_loop_post ax hints wfuel nfuel F st Wst HF) as [E | [W Hc]].
  - rewrite E. apply gamma_state_top.
  - eapply st_is_included_sound; [| exact W | exact Hc |].
    + apply st_join_wf; [exact Wst | apply HF; exact W].
    + apply st_join_sound_l; [exact Wst | apply HF; exact W | exact G].
Qed.

(** The result is closed under one abstract iteration. *)
Theorem fixpoint_loop_step : forall ax hints wfuel nfuel F st c,
  wf_state ax st ->
  (forall a, wf_state ax a -> wf_state ax (F a)) ->
  gamma_state ax (F (fixpoint_loop ax hints wfuel nfuel F st)) c ->
  gamma_state ax (fixpoint_loop ax hints wfuel nfuel F st) c.
Proof.
  intros ax hints wfuel nfuel F st c Wst HF G.
  destruct (fixpoint_loop_post ax hints wfuel nfuel F st Wst HF) as [E | [W Hc]].
  - rewrite E. apply gamma_state_top.
  - eapply st_is_included_sound; [| exact W | exact Hc |].
    + apply st_join_wf; [exact Wst | apply HF; exact W].
    + apply st_join_sound_r; [exact Wst | apply HF; exact W | exact G].
Qed.

(** [ts_iter R n c c']: [c'] is reached from [c] by [n] steps of [R]. *)
Inductive ts_iter (R : conc_state -> conc_state -> Prop)
  : nat -> conc_state -> conc_state -> Prop :=
| ts_iter_O : forall c, ts_iter R O c c
| ts_iter_S : forall n c c' c'',
    ts_iter R n c c' -> R c' c'' -> ts_iter R (S n) c c''.

(** Inductive prefixpoint soundness: for any concrete one-iteration relation
    [R] over-approximated by [F], every state reachable from an entry state
    by any number of iterations belongs to the computed invariant. *)
Theorem fixpoint_loop_iter_sound :
  forall ax hints wfuel nfuel (F : abs_state -> abs_state) st
         (R : conc_state -> conc_state -> Prop),
    wf_state ax st ->
    (forall a, wf_state ax a -> wf_state ax (F a)) ->
    (forall a c c', wf_state ax a -> gamma_state ax a c -> R c c' ->
                    gamma_state ax (F a) c') ->
    forall n c c',
      gamma_state ax st c -> ts_iter R n c c' ->
      gamma_state ax (fixpoint_loop ax hints wfuel nfuel F st) c'.
Proof.
  intros ax hints wfuel nfuel F st R Wst HF HR n c c' G Hit.
  induction Hit as [c | n c c' c'' Hit IH Hstep].
  - apply fixpoint_loop_init; assumption.
  - apply fixpoint_loop_step; try assumption.
    eapply HR; [| apply IH; exact G | exact Hstep].
    apply fixpoint_loop_wf; assumption.
Qed.

(** ========================================================================= *)
(** Section 5: Per-statement transfer functions                               *)
(** ========================================================================= *)

(** Well-formedness of the evaluator outputs, without any concrete witness
    (the conjuncts of [eval_ops_sound] give it only for inputs that
    describe an actual execution).  [ts_guard_ops] (Section 7) establishes
    it for every evaluator. *)
Definition eval_ops_wf (ops : eval_ops) : Prop :=
  (forall ax site a st,
     wf_actx ax -> wf_state ax st ->
     CvalTypes.wf_cval engine_sc (fst (ev_expr ops ax site a st)) /\
     wf_alarmset (snd (ev_expr ops ax site a st))) /\
  (forall ax site a st,
     wf_actx ax -> wf_state ax st ->
     wf_loc (fst (ev_lvalue ops ax site a st)) /\
     wf_alarmset (snd (ev_lvalue ops ax site a st))) /\
  (forall ax site t1 t2 cv,
     wf_actx ax -> CvalTypes.wf_cval engine_sc cv ->
     CvalTypes.wf_cval engine_sc (fst (ev_cast ops ax site t1 t2 cv)) /\
     wf_alarmset (snd (ev_cast ops ax site t1 t2 cv))) /\
  (forall ax b a st,
     wf_actx ax -> wf_state ax st -> wf_state ax (ev_reduce ops ax b a st)).

Definition out_normal (st : abs_state) (al : alarmset) : abs_out :=
  mk_abs_out st ASBottom ASBottom ASBottom al.

Lemma out_normal_wf : forall ax st al,
  wf_state ax st -> wf_alarmset al -> wf_out ax (out_normal st al).
Proof.
  intros ax st al W Wa. split; [exact W |]. split; [exact I |].
  split; [exact I |]. split; [exact I | exact Wa].
Qed.

Lemma wf_alarms_of_state : forall ax st, wf_state ax st -> wf_alarmset (as_alarms st).
Proof.
  intros ax [| tm mem al] W; simpl; [exact wf_alarmset_none | exact (proj2 (proj2 W))].
Qed.

(** Fallback for unsupported statements. *)
Definition ts_top (st : abs_state) : abs_out :=
  match st with
  | ASBottom => out_bottom
  | ASState _ _ _ => out_top
  end.

Lemma ts_top_wf : forall ax st, wf_out ax (ts_top st).
Proof. intros ax [| tm mem al]; [apply out_bottom_wf | apply out_top_wf]. Qed.

Lemma ts_top_sound : forall ax st out c c',
  gamma_state ax st c -> gamma_out ax (ts_top st) out c'.
Proof. intros ax [| tm mem al] out c c' G; [contradiction | apply out_top_sound]. Qed.

(** *** [Sset] *)

Definition ts_surely_init (site : Z) (al : alarmset) : bool :=
  ts_status_eqb (as_find (alarm_key AKInitialization site) al) STTrue.

Definition ts_bind_temp (defined : bool) (id : ident) (tv : tval) (tm : temp_map)
  : temp_map :=
  if defined then am_add (Z.pos id) tv tm else am_remove (Z.pos id) tm.

Lemma ts_bind_temp_wf : forall defined id tv tm,
  wf_temps tm -> wf_tval tv -> wf_temps (ts_bind_temp defined id tv tm).
Proof.
  intros defined id tv tm W Wtv. unfold ts_bind_temp. destruct defined.
  - apply wf_temps_intro; [apply am_add_sorted; exact (proj1 W) |].
    intros k tv' H. rewrite am_find_add in H by exact (proj1 W).
    destruct (Z.eqb_spec (Z.pos id) k) as [E | E].
    + inversion H; subst. split; [lia | exact Wtv].
    + exact (wf_temps_find _ _ _ W H).
  - apply wf_temps_intro; [apply am_remove_sorted; exact (proj1 W) |].
    intros k tv' H. rewrite am_find_remove in H by exact (proj1 W).
    destruct (Z.eqb (Z.pos id) k); [discriminate |].
    exact (wf_temps_find _ _ _ W H).
Qed.

Lemma ts_bind_temp_sound : forall defined id tv tm le v,
  wf_temps tm -> gamma_temps tm le ->
  (defined = true -> gamma_tval tv v) ->
  gamma_temps (ts_bind_temp defined id tv tm) (PTree.set id v le).
Proof.
  intros defined id tv tm le v W G Hd id' tv' v' Hf Hle. unfold ts_bind_temp in Hf.
  destruct (peq id' id) as [E | E].
  - subst id'. rewrite PTree.gss in Hle. inversion Hle; subst v'.
    destruct defined.
    + rewrite am_find_add in Hf by exact (proj1 W). rewrite Z.eqb_refl in Hf.
      inversion Hf; subst tv'. apply Hd. reflexivity.
    + rewrite am_find_remove in Hf by exact (proj1 W). rewrite Z.eqb_refl in Hf.
      discriminate.
  - rewrite PTree.gso in Hle by exact E.
    assert (Hne : Z.eqb (Z.pos id) (Z.pos id') = false).
    { apply Z.eqb_neq. intro Hc. apply E. inversion Hc. reflexivity. }
    destruct defined.
    + rewrite am_find_add in Hf by exact (proj1 W). rewrite Hne in Hf.
      exact (G id' tv' v' Hf Hle).
    + rewrite am_find_remove in Hf by exact (proj1 W). rewrite Hne in Hf.
      exact (G id' tv' v' Hf Hle).
Qed.

Definition ts_set (ops : eval_ops) (ax : actx) (site : Z) (id : ident) (a : expr)
  (st : abs_state) : abs_out :=
  match st with
  | ASBottom => out_bottom
  | ASState tm mem al =>
      let r := ev_expr ops ax site a st in
      out_normal
        (ASState
           (ts_bind_temp (ts_surely_init site (snd r)) id
              (mk_tval (sg_of_type (typeof a)) (fst r)) tm)
           mem (ts_as_join al (snd r)))
        (snd r)
  end.

Lemma ts_set_wf : forall ops ax site id a st,
  eval_ops_wf ops -> wf_actx ax -> wf_state ax st ->
  wf_out ax (ts_set ops ax site id a st).
Proof.
  intros ops ax site id a st (He & _) Wax Wst.
  destruct st as [| tm mem al]; [apply out_bottom_wf |].
  destruct (He ax site a _ Wax Wst) as [W1 W2].
  destruct Wst as (T1 & T2 & T3). unfold ts_set.
  apply out_normal_wf; [| exact W2].
  apply wf_state_as; [| exact T2 | apply ts_as_join_wf; assumption].
  apply ts_bind_temp_wf; [exact T1 | exact W1].
Qed.

Lemma ts_set_sound : forall ops ge ax site id a st e le m v,
  eval_ops_sound ops -> wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  gamma_state ax (ao_normal (ts_set ops ax site id a st))
    (mk_conc e (PTree.set id v le) m).
Proof.
  intros ops ge ax site id a st e le m v (He & _ & _ & _ & Hd) Wax Wst Hctx G Hev.
  destruct (He ge ax site st e le m a v Wax Wst Hctx G Hev) as (W1 & W2 & Gv).
  pose proof (Hd ge ax site st e le m a v Wax Wst Hctx G Hev) as Hdef.
  destruct st as [| tm mem al]; [contradiction |].
  destruct G as [Gt Gm]. unfold ts_set, out_normal. cbn [ao_normal gamma_state].
  split; [| exact Gm]. cbn [cc_temps].
  apply ts_bind_temp_sound; [exact (proj1 Wst) | exact Gt |].
  intros Hs. unfold ts_surely_init in Hs. apply ts_status_eqb_spec in Hs.
  unfold gamma_tval. cbn [tv_signed tv_val].
  destruct Gv as [Gu | Gv]; [| exact Gv].
  exfalso. exact (Hdef Hs Gu).
Qed.

(** *** [Sassign] *)

(** An lvalue whose evaluation always yields the [Full] bitfield
    designation (plain variables, dereferences, and fields that are not
    bitfields). *)
Definition ts_field_full (ce : composite_env) (a : expr) (f : ident) : bool :=
  match typeof a with
  | Tstruct id _ =>
      match ce ! id with
      | Some co =>
          match field_offset ce f (co_members co) with
          | Errors.OK (_, Full) => true
          | _ => false
          end
      | None => false
      end
  | Tunion id _ =>
      match ce ! id with
      | Some co =>
          match union_field_offset ce f (co_members co) with
          | Errors.OK (_, Full) => true
          | _ => false
          end
      | None => false
      end
  | _ => false
  end.

Definition ts_lvalue_full (ce : composite_env) (a : expr) : bool :=
  match a with
  | Evar _ _ => true
  | Ederef _ _ => true
  | Efield a' f _ => ts_field_full ce a' f
  | _ => false
  end.

Lemma ts_lvalue_full_sound : forall ge e le m a blk ofs bf,
  Clight.eval_lvalue ge e le m a blk ofs bf ->
  ts_lvalue_full (genv_cenv ge) a = true -> bf = Full.
Proof.
  intros ge e le m a blk ofs bf H Hf.
  destruct H; cbn [ts_lvalue_full] in Hf; try reflexivity;
    unfold ts_field_full in Hf;
    match goal with
    | Ht : typeof _ = _, Hco : _ ! _ = Some _, Hfo : _ = Errors.OK _ |- _ =>
        rewrite Ht, Hco, Hfo in Hf
    end;
    destruct bf; [reflexivity | discriminate | reflexivity | discriminate].
Qed.

(** The abstract value read as an unsigned integer of [bits] bits. *)
Definition ts_unsigned_view (bits : Z) (sg : bool) (cv : CvalTypes.cval) : CvalTypes.cval :=
  if sg
  then CvalForwardBackward.forward_cast engine_sc
         (CvalTypes.CTInt (CvalTypes.mk_ikind bits true))
         (CvalTypes.CTInt (CvalTypes.mk_ikind bits false)) cv
  else cv.

Lemma ts_unsigned_view_wf : forall bits sg cv,
  CvalTypes.wf_cval engine_sc cv -> CvalTypes.wf_cval engine_sc (ts_unsigned_view bits sg cv).
Proof.
  intros bits sg cv W. unfold ts_unsigned_view. destruct sg; [| exact W].
  apply CvalForwardBackward.forward_cast_wf; [exact engine_sc_nonneg | exact W].
Qed.

Lemma ts_unsigned_view_sound32 : forall sg cv i,
  CvalTypes.wf_cval engine_sc cv ->
  CvalCompCertBridge.gamma_cc_val engine_bm sg cv (Vint i) ->
  CvalTypes.gamma_cval (ts_unsigned_view 32 sg cv) (CvalTypes.CCInt (Int.unsigned i)).
Proof.
  intros sg cv i W G. unfold ts_unsigned_view.
  unfold CvalCompCertBridge.gamma_cc_val in G. destruct sg; [| exact G].
  pose proof (CvalForwardBackward.forward_cast_sound_int_to_int engine_sc
                (CvalTypes.mk_ikind 32 true) (CvalTypes.mk_ikind 32 false) cv
                (Int.signed i) W) as H.
  cbn [CvalTypes.ik_size CvalTypes.ik_signed] in H.
  rewrite <- CvalCompCertBridge.int_unsigned_repr_z_cast, Int.repr_signed in H.
  apply H; [lia | exact G].
Qed.

Lemma ts_unsigned_view_sound64 : forall sg cv i,
  CvalTypes.wf_cval engine_sc cv ->
  CvalCompCertBridge.gamma_cc_val engine_bm sg cv (Vlong i) ->
  CvalTypes.gamma_cval (ts_unsigned_view 64 sg cv) (CvalTypes.CCInt (Int64.unsigned i)).
Proof.
  intros sg cv i W G. unfold ts_unsigned_view.
  unfold CvalCompCertBridge.gamma_cc_val in G. destruct sg; [| exact G].
  pose proof (CvalForwardBackward.forward_cast_sound_int_to_int engine_sc
                (CvalTypes.mk_ikind 64 true) (CvalTypes.mk_ikind 64 false) cv
                (Int64.signed i) W) as H.
  cbn [CvalTypes.ik_size CvalTypes.ik_signed] in H.
  rewrite <- CvalCompCertBridge.int64_unsigned_repr_z_cast, Int64.repr_signed in H.
  apply H; [lia | exact G].
Qed.

(** The abstract value describes no pointer. *)
Definition ts_int_only (cv : CvalTypes.cval) : bool :=
  match cv with
  | CvalTypes.CVMap ((k, _) :: nil) => Z.eqb k 0
  | _ => false
  end.

Lemma ts_int_only_sound : forall cv b ofs,
  ts_int_only cv = true -> ~ CvalTypes.gamma_cval cv (CvalTypes.CCPtr b ofs).
Proof.
  intros cv b ofs H G. destruct cv as [bs org | m]; [discriminate |].
  destruct m as [| [k iv] [| kv r]]; try discriminate.
  cbn [ts_int_only] in H. apply Z.eqb_eq in H. subst k.
  cbn [CvalTypes.gamma_cval CvalTypes.map_lookup] in G. destruct G as [Hb G].
  destruct (Z.eqb_spec 0 b) as [E | E]; [lia |].
  destruct (b <? 0); exact G.
Qed.

Definition ts_chunk_bits (ty : type) : option Z :=
  match ty with
  | Tint I8 _ _ => Some 8
  | Tint I16 _ _ => Some 16
  | Tint I32 _ _ => Some 32
  | Tint IBool _ _ => Some 8
  | Tlong _ _ => Some 64
  | _ => None
  end.

Definition ts_loc_size_is (loc : location) (n : Z) : bool :=
  match loc_size loc with
  | SValue k => Z.eqb k n
  | STop => false
  end.

Lemma ts_loc_size_is_sound : forall loc n,
  ts_loc_size_is loc n = true -> loc_size loc = SValue n.
Proof.
  intros loc n H. unfold ts_loc_size_is in H.
  destruct (loc_size loc) as [k |]; [| discriminate].
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

(** Abstract contents written for a value of type [ty] described by [cv]. *)
Definition ts_store_val (ty : type) (cv : CvalTypes.cval) : option v_or_uninit :=
  match ty with
  | Tint _ _ _ =>
      Some (CvalOffsetmapBridge.vou_of_cval (ts_unsigned_view 32 (sg_of_type ty) cv))
  | Tlong _ _ =>
      if ts_int_only cv
      then Some (CvalOffsetmapBridge.vou_of_cval (ts_unsigned_view 64 (sg_of_type ty) cv))
      else None
  | _ => None
  end.

Lemma ts_store_val_wf : forall ty cv v,
  CvalTypes.wf_cval engine_sc cv -> ts_store_val ty cv = Some v -> wf_vou v.
Proof.
  intros ty cv v W H. destruct ty; cbn [ts_store_val] in H; try discriminate.
  - inversion H; subst.
    apply (CvalOffsetmapBridge.vou_of_cval_wf engine_sc). apply ts_unsigned_view_wf. exact W.
  - destruct (ts_int_only cv); [| discriminate]. inversion H; subst.
    apply (CvalOffsetmapBridge.vou_of_cval_wf engine_sc). apply ts_unsigned_view_wf. exact W.
Qed.

(** Memory after the assignment [a1 = v] where [loc] describes the address
    of [a1] and [cv] the stored value.  Every case not covered by a store
    theorem of [ModelCompCertBridge] yields [MTop]. *)
Definition ts_store (ax : actx) (a1 : expr) (loc : location) (cv : CvalTypes.cval)
  (mem : model) : model :=
  match mem with
  | MTop => MTop
  | MBottom => MBottom
  | MMap _ =>
      if ts_lvalue_full (ax_cenv ax) a1
      then
        match ts_chunk_bits (typeof a1), ts_store_val (typeof a1) cv with
        | Some n, Some v =>
            if ts_loc_size_is loc n
            then m_add_binding (ax_menv ax) cc_le true mem loc v
            else MTop
        | _, _ => MTop
        end
      else MTop
  end.

Lemma ts_store_wf : forall ax a1 loc cv mem,
  wf_model (ax_menv ax) mem -> wf_loc loc -> CvalTypes.wf_cval engine_sc cv ->
  wf_model (ax_menv ax) (ts_store ax a1 loc cv mem).
Proof.
  intros ax a1 loc cv mem Wm Wl Wc. unfold ts_store.
  destruct mem as [| | mm]; try exact I.
  destruct (ts_lvalue_full (ax_cenv ax) a1); [| exact I].
  destruct (ts_chunk_bits (typeof a1)) as [n |]; [| exact I].
  destruct (ts_store_val (typeof a1) cv) as [v |] eqn:Ev; [| exact I].
  destruct (ts_loc_size_is loc n); [| exact I].
  apply m_add_binding_wf; [exact Wm | exact Wl |].
  eapply ts_store_val_wf; eassumption.
Qed.

Lemma ts_live_of_store : forall chunk M blk ofs v M' cs,
  live_all M cs -> Mem.store chunk M blk ofs v = Some M' ->
  cs_live cs (Z.pos blk) = true.
Proof.
  intros chunk M blk ofs v M' cs Hl Hs. apply Hl; [lia |].
  change (Z.to_pos (Z.pos blk)) with blk.
  eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies; [eapply Mem.store_valid_access_3; exact Hs |].
  constructor.
Qed.

Lemma ts_live_all_store : forall chunk M blk ofs v M' cs b o w cw,
  live_all M cs -> Mem.store chunk M blk ofs v = Some M' ->
  live_all M' (cs_write cs b o w cw).
Proof.
  intros chunk M blk ofs v M' cs b o w cw Hl Hs b' Hb Hv.
  change (cs_live (cs_write cs b o w cw) b') with (cs_live cs b').
  apply Hl; [exact Hb |]. eapply Mem.store_valid_block_2; eassumption.
Qed.

Lemma ts_store_int_sound : forall env mem loc vou M M' blk ofs chunk i,
  chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
  chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32 ->
  wf_env env -> wf_model env mem -> wf_loc loc -> wf_vou vou ->
  mem <> MTop ->
  gamma_mem env mem M ->
  gamma_loc loc (Z.pos blk) (8 * ofs) ->
  loc_size loc = SValue (size_chunk_bits chunk) ->
  gamma_vou_val vou (CV_int (Int.unsigned i)) ->
  Mem.store chunk M blk ofs (Vint i) = Some M' ->
  gamma_mem env (m_add_binding env cc_le true mem loc vou) M'.
Proof.
  intros env mem loc vou M M' blk ofs chunk i Hch We Wm Wl Wv Hnt Gm Gl Hsz Gv Hs.
  destruct (gamma_mem_inv _ _ _ Gm) as [E | (cs & A & B & C & D)]; [contradiction |].
  assert (Hpos : 0 < Z.pos blk) by lia.
  pose proof (ts_live_of_store _ _ _ _ _ _ _ C Hs) as Hlive.
  pose proof (compcert_store_m_add_binding_sound env true mem loc vou cs M M'
                (Z.pos blk) ofs chunk i Hch We Wm Wl Wv D A B Hpos Hlive Gl Hsz Gv Hs)
    as (_ & A' & B' & D').
  apply gamma_mem_intro. eexists. split; [exact A' |]. split; [exact B' |].
  split; [| exact D']. eapply ts_live_all_store; eassumption.
Qed.

Lemma ts_store_long_sound : forall env mem loc vou M M' blk ofs i,
  wf_env env -> wf_model env mem -> wf_loc loc -> wf_vou vou ->
  mem <> MTop ->
  gamma_mem env mem M ->
  gamma_loc loc (Z.pos blk) (8 * ofs) ->
  loc_size loc = SValue 64 ->
  gamma_vou_val vou (CV_int (Int64.unsigned i)) ->
  Mem.store Mint64 M blk ofs (Vlong i) = Some M' ->
  gamma_mem env (m_add_binding env cc_le true mem loc vou) M'.
Proof.
  intros env mem loc vou M M' blk ofs i We Wm Wl Wv Hnt Gm Gl Hsz Gv Hs.
  destruct (gamma_mem_inv _ _ _ Gm) as [E | (cs & A & B & C & D)]; [contradiction |].
  assert (Hpos : 0 < Z.pos blk) by lia.
  pose proof (ts_live_of_store _ _ _ _ _ _ _ C Hs) as Hlive.
  pose proof (compcert_store_int64_m_add_binding_sound env true mem loc vou cs M M'
                (Z.pos blk) ofs i We Wm Wl Wv D A B Hpos Hlive Gl Hsz Gv Hs)
    as (_ & A' & B' & D').
  apply gamma_mem_intro. eexists. split; [exact A' |]. split; [exact B' |].
  split; [| exact D']. eapply ts_live_all_store; eassumption.
Qed.

Lemma ts_storev_store : forall chunk M blk ofs v M',
  Mem.storev chunk M (Vptr blk ofs) v = Some M' ->
  Mem.store chunk M blk (Ptrofs.unsigned ofs) v = Some M'.
Proof.
  intros chunk M blk ofs v M' H. cbn [Mem.storev] in H.
  destruct (zle _ _); [exact H | discriminate].
Qed.

Lemma ts_store_sound : forall ge ax a1 loc cv mem e le m blk ofs bf v m',
  wf_actx ax -> ctx_ok ge ax e ->
  wf_model (ax_menv ax) mem -> wf_loc loc -> CvalTypes.wf_cval engine_sc cv ->
  gamma_mem (ax_menv ax) mem m ->
  gamma_loc loc (Z.pos blk) (8 * Ptrofs.unsigned ofs) ->
  Clight.eval_lvalue ge e le m a1 blk ofs bf ->
  gamma_val_ty (typeof a1) cv v ->
  val_casted v (typeof a1) ->
  assign_loc ge (typeof a1) m blk ofs bf v m' ->
  gamma_mem (ax_menv ax) (ts_store ax a1 loc cv mem) m'.
Proof.
  intros ge ax a1 loc cv mem e le m blk ofs bf v m' Wax Hctx Wm Wl Wc Gm Gl Hlv Gv Hcast Has.
  unfold ts_store.
  destruct mem as [| | mm]; [| exact I |].
  { destruct (gamma_mem_inv _ _ _ Gm) as [E | (cs & _ & _ & _ & D)];
      [discriminate | contradiction]. }
  destruct (ts_lvalue_full (ax_cenv ax) a1) eqn:Efull; [| exact I].
  destruct (ts_chunk_bits (typeof a1)) as [n |] eqn:Ebits; [| exact I].
  destruct (ts_store_val (typeof a1) cv) as [vou |] eqn:Eval; [| exact I].
  destruct (ts_loc_size_is loc n) eqn:Esz; [| exact I].
  apply ts_loc_size_is_sound in Esz.
  pose proof (ts_store_val_wf _ _ _ Wc Eval) as Wv.
  rewrite (proj1 Hctx) in Efull.
  pose proof (ts_lvalue_full_sound _ _ _ _ _ _ _ _ Hlv Efull) as Hbf. subst bf.
  assert (Hnt : MMap mm <> MTop) by discriminate.
  destruct Wax as (We & _).
  unfold gamma_val_ty in Gv.
  destruct (typeof a1) as [| sz sg att | sg att | | | | | |] eqn:Ety;
    cbn [ts_chunk_bits] in Ebits; try discriminate.
  - (* Tint *)
    cbn [ts_store_val] in Eval. inversion Eval; subst vou. clear Eval.
    inversion Hcast; subst;
      try (match goal with H : Archi.ptr64 = false |- _ => discriminate H end).
    destruct Gv as [Gu | Gv]; [discriminate |].
    assert (Gvou : gamma_vou_val
              (CvalOffsetmapBridge.vou_of_cval
                 (ts_unsigned_view 32 (sg_of_type (Tint sz sg att)) cv))
              (CV_int (Int.unsigned n0))).
    { apply (CvalOffsetmapBridge.vou_of_cval_sound_int engine_sc).
      - apply ts_unsigned_view_wf. exact Wc.
      - apply ts_unsigned_view_sound32; assumption. }
    inversion Has as [v0 chunk m0 Hacc Hst | | ]; subst.
    apply ts_storev_store in Hst.
    destruct sz, sg; cbn [access_mode] in Hacc; inversion Hacc; subst chunk;
        cbn [ts_chunk_bits] in Ebits; inversion Ebits; subst n;
        (match type of Hst with
         | Mem.store ?ch _ _ _ _ = _ =>
             eapply (ts_store_int_sound (ax_menv ax) (MMap mm) loc _ m m' blk
                       (Ptrofs.unsigned ofs) ch n0)
         end;
         [ first [ left; reflexivity
                 | right; left; reflexivity
                 | right; right; left; reflexivity
                 | right; right; right; left; reflexivity
                 | right; right; right; right; left; reflexivity
                 | right; right; right; right; right; reflexivity ]
         | exact We | exact Wm | exact Wl | exact Wv | exact Hnt | exact Gm
         | exact Gl | exact Esz | exact Gvou | exact Hst ]).
  - (* Tlong *)
    cbn [ts_store_val] in Eval.
    destruct (ts_int_only cv) eqn:Eio; [| discriminate].
    inversion Eval; subst vou. clear Eval. inversion Ebits; subst n.
    inversion Hcast; subst.
    + destruct Gv as [Gu | Gv]; [discriminate |].
      assert (Gvou : gamma_vou_val
                (CvalOffsetmapBridge.vou_of_cval
                   (ts_unsigned_view 64 (sg_of_type (Tlong sg att)) cv))
                (CV_int (Int64.unsigned n))).
      { apply (CvalOffsetmapBridge.vou_of_cval_sound_int engine_sc).
        - apply ts_unsigned_view_wf. exact Wc.
        - apply ts_unsigned_view_sound64; assumption. }
      inversion Has as [v0 chunk m0 Hacc Hst | | ]; subst.
      apply ts_storev_store in Hst.
      cbn [access_mode] in Hacc. inversion Hacc; subst chunk.
      eapply ts_store_long_sound; eassumption.
    + exfalso. destruct Gv as [Gu | Gv]; [discriminate |].
      unfold CvalCompCertBridge.gamma_cc_val in Gv.
      exact (ts_int_only_sound _ _ _ Eio Gv).
Qed.

(** Status of the [Memory_access] (for writing) alarm of the assignment
    [a1 = ...] where [loc] describes the address of [a1]: [STTrue] only
    when the abstract memory is not [MTop] (the top memory describes
    memories that do not match the base environment), the lvalue is not a
    bitfield, its type is stored by value with some chunk, the size of the
    location is the size of that chunk, and the location is surely valid
    for writing in the base environment ([LocationsSpec.loc_is_valid] with
    [AKWrite]: every base is writable and every offset in bounds).  Every
    other case (read-only base, possibly out-of-bounds or invalid offset,
    top location, size mismatch, by-copy / by-reference / bitfield
    assignment, top memory) is [STUnknown]; [STFalse] is never produced. *)
Definition ts_write_status (ax : actx) (a1 : expr) (loc : location) (mem : model)
  : alarm_status :=
  match mem with
  | MTop => STUnknown
  | _ =>
      if ts_lvalue_full (ax_cenv ax) a1
      then
        match access_mode (typeof a1) with
        | By_value chunk =>
            if ts_loc_size_is loc (8 * size_chunk chunk)
               && LocationsSpec.loc_is_valid (ax_menv ax) AKWrite loc
            then STTrue
            else STUnknown
        | _ => STUnknown
        end
      else STUnknown
  end.

(** The canonical alarm set holding one alarm. *)
Definition ts_alarm1 (key : Z) (s : alarm_status) : alarmset :=
  match s with
  | STTrue => ASJust []
  | _ => ASJust [(key, s)]
  end.

Lemma ts_alarm1_wf : forall key s, wf_alarmset (ts_alarm1 key s).
Proof.
  intros key s. destruct s; cbn [ts_alarm1]; try exact wf_alarmset_none;
    (split; [exact I | constructor; [cbn; discriminate | constructor]]).
Qed.

Lemma ts_alarm1_find : forall key s, as_find key (ts_alarm1 key s) = s.
Proof.
  intros key s. destruct s; cbn [ts_alarm1]; unfold as_find; cbn [as_get am_find];
    try rewrite Z.eqb_refl; reflexivity.
Qed.

Lemma ts_status_join_true : forall a b,
  ts_status_join a b = STTrue -> a = STTrue /\ b = STTrue.
Proof. intros [] [] H; cbn in H; try discriminate H; split; reflexivity. Qed.

(** A write whose alarm status is [STTrue] is a valid CompCert access:
    the block of the lvalue is writable on the whole range of the chunk.
    Alignment is not tracked by the memory model and is a premise. *)
Lemma ts_write_status_valid : forall ax a1 loc mem m blk ofs chunk,
  wf_loc loc ->
  gamma_mem (ax_menv ax) mem m ->
  gamma_loc loc (Z.pos blk) (8 * ofs) ->
  Mem.valid_block m blk ->
  access_mode (typeof a1) = By_value chunk ->
  (align_chunk chunk | ofs) ->
  ts_write_status ax a1 loc mem = STTrue ->
  mem <> MTop /\
  ts_lvalue_full (ax_cenv ax) a1 = true /\
  Mem.valid_access m chunk blk ofs Writable.
Proof.
  intros ax a1 loc mem m blk ofs chunk Wl Gm Gl Hvb Hacc Hal H.
  assert (Hnt : mem <> MTop) by (intros E; subst mem; discriminate H).
  assert (H' : (if ts_lvalue_full (ax_cenv ax) a1
                then
                  match access_mode (typeof a1) with
                  | By_value chunk =>
                      if ts_loc_size_is loc (8 * size_chunk chunk)
                         && LocationsSpec.loc_is_valid (ax_menv ax) AKWrite loc
                      then STTrue
                      else STUnknown
                  | _ => STUnknown
                  end
                else STUnknown) = STTrue)
    by (destruct mem; [exact H | contradiction | exact H]).
  clear H. split; [exact Hnt |].
  destruct (ts_lvalue_full (ax_cenv ax) a1); [| discriminate H'].
  split; [reflexivity |]. rewrite Hacc in H'.
  destruct (ts_loc_size_is loc (8 * size_chunk chunk)) eqn:Es; [| discriminate H'].
  destruct (LocationsSpec.loc_is_valid (ax_menv ax) AKWrite loc) eqn:Ev;
    [| discriminate H'].
  apply ts_loc_size_is_sound in Es.
  destruct (gamma_mem_inv _ _ _ Gm) as [E | (cs & _ & B & C & _)]; [contradiction |].
  assert (Hlive : cs_live cs (Z.pos blk) = true) by (apply C; [lia | exact Hvb]).
  destruct (compcert_loc_is_valid_valid_access (ax_menv ax) m cs AKWrite loc (Z.pos blk)
              ofs chunk (or_intror eq_refl) B Wl Ev Es Gl ltac:(lia) Hlive Hal)
    as [VA _].
  exact VA.
Qed.

Definition ts_assign (ops : eval_ops) (ax : actx) (site : Z) (a1 a2 : expr)
  (st : abs_state) : abs_out :=
  match st with
  | ASBottom => out_bottom
  | ASState tm mem al =>
      let rl := ev_lvalue ops ax site a1 st in
      let rv := ev_expr ops ax site a2 st in
      let rc := ev_cast ops ax site (typeof a2) (typeof a1) (fst rv) in
      let alw :=
        ts_alarm1 (alarm_key AKMemoryAccess site) (ts_write_status ax a1 (fst rl) mem) in
      let als := ts_as_join (snd rl) (ts_as_join (snd rv) (ts_as_join (snd rc) alw)) in
      out_normal
        (ASState tm (ts_store ax a1 (fst rl) (fst rc) mem) (ts_as_join al als))
        als
  end.

Lemma ts_assign_wf : forall ops ax site a1 a2 st,
  eval_ops_wf ops -> wf_actx ax -> wf_state ax st ->
  wf_out ax (ts_assign ops ax site a1 a2 st).
Proof.
  intros ops ax site a1 a2 st (He & Hl & Hc & _) Wax Wst.
  destruct st as [| tm mem al]; [apply out_bottom_wf |].
  destruct (He ax site a2 _ Wax Wst) as [W1 W2].
  destruct (Hl ax site a1 _ Wax Wst) as [W3 W4].
  destruct (Hc ax site (typeof a2) (typeof a1) _ Wax W1) as [W5 W6].
  destruct Wst as (T1 & T2 & T3). unfold ts_assign. cbv zeta.
  assert (Wals : wf_alarmset
            (ts_as_join (snd (ev_lvalue ops ax site a1 (ASState tm mem al)))
               (ts_as_join (snd (ev_expr ops ax site a2 (ASState tm mem al)))
                  (ts_as_join
                     (snd (ev_cast ops ax site (typeof a2) (typeof a1)
                             (fst (ev_expr ops ax site a2 (ASState tm mem al)))))
                     (ts_alarm1 (alarm_key AKMemoryAccess site)
                        (ts_write_status ax a1
                           (fst (ev_lvalue ops ax site a1 (ASState tm mem al))) mem)))))).
  { apply ts_as_join_wf; [exact W4 |]. apply ts_as_join_wf; [exact W2 |].
    apply ts_as_join_wf; [exact W6 | apply ts_alarm1_wf]. }
  apply out_normal_wf; [| exact Wals].
  apply wf_state_as; [exact T1 | | apply ts_as_join_wf; assumption].
  apply ts_store_wf; assumption.
Qed.

(** The write alarm is part of the alarms accumulated by the assignment:
    when the [AKMemoryAccess] alarm of the site is [STTrue] in the alarms
    of the statement, the write status is [STTrue]. *)
Lemma ts_assign_write_alarm_true : forall ops ax site a1 a2 tm mem al,
  eval_ops_wf ops -> wf_actx ax -> wf_state ax (ASState tm mem al) ->
  as_find (alarm_key AKMemoryAccess site)
    (ao_alarms (ts_assign ops ax site a1 a2 (ASState tm mem al))) = STTrue ->
  ts_write_status ax a1 (fst (ev_lvalue ops ax site a1 (ASState tm mem al))) mem = STTrue.
Proof.
  intros ops ax site a1 a2 tm mem al (He & Hl & Hc & _) Wax Wst H.
  destruct (He ax site a2 _ Wax Wst) as [W1 W2].
  destruct (Hl ax site a1 _ Wax Wst) as [W3 W4].
  destruct (Hc ax site (typeof a2) (typeof a1) _ Wax W1) as [W5 W6].
  unfold ts_assign, out_normal in H. cbn [ao_alarms] in H. cbv zeta in H.
  rewrite ts_as_join_find in H;
    [| exact W4
     | apply ts_as_join_wf; [exact W2 |];
       apply ts_as_join_wf; [exact W6 | apply ts_alarm1_wf]].
  apply ts_status_join_true in H. destruct H as [_ H].
  rewrite ts_as_join_find in H;
    [| exact W2 | apply ts_as_join_wf; [exact W6 | apply ts_alarm1_wf]].
  apply ts_status_join_true in H. destruct H as [_ H].
  rewrite ts_as_join_find in H; [| exact W6 | apply ts_alarm1_wf].
  apply ts_status_join_true in H. destruct H as [_ H].
  rewrite ts_alarm1_find in H. exact H.
Qed.

Lemma ts_assign_sound : forall ops ge ax site a1 a2 st e le m blk ofs bf v2 v m',
  eval_ops_sound ops -> wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_lvalue ge e le m a1 blk ofs bf ->
  Clight.eval_expr ge e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  assign_loc ge (typeof a1) m blk ofs bf v m' ->
  gamma_state ax (ao_normal (ts_assign ops ax site a1 a2 st)) (mk_conc e le m').
Proof.
  intros ops ge ax site a1 a2 st e le m blk ofs bf v2 v m'
    (He & Hl & Hc & _ & _) Wax Wst Hctx G Hlv Hev Hcast Has.
  destruct (He ge ax site st e le m a2 v2 Wax Wst Hctx G Hev) as (W1 & W2 & Gv).
  destruct (Hl ge ax site st e le m a1 blk ofs bf Wax Wst Hctx G Hlv) as (W3 & W4 & Gl).
  destruct (Hc ax site (typeof a2) (typeof a1) _ v2 v m Wax W1 Gv Hcast) as (W5 & W6 & Gc).
  destruct st as [| tm mem al]; [contradiction |].
  destruct G as [Gt Gm]. unfold ts_assign, out_normal. cbn [ao_normal gamma_state].
  split; [exact Gt |]. cbn [cc_mem] in *.
  eapply ts_store_sound; try eassumption.
  - exact (proj1 (proj2 Wst)).
  - eapply cast_val_is_casted. exact Hcast.
Qed.

(** *** Sequence, conditional, return *)

Definition ts_seq (ax : actx) (o1 o2 : abs_out) : abs_out :=
  mk_abs_out (ao_normal o2)
    (st_join ax (ao_break o1) (ao_break o2))
    (st_join ax (ao_continue o1) (ao_continue o2))
    (st_join ax (ao_return o1) (ao_return o2))
    (ts_as_join (ao_alarms o1) (ao_alarms o2)).

Lemma ts_seq_wf : forall ax o1 o2,
  wf_out ax o1 -> wf_out ax o2 -> wf_out ax (ts_seq ax o1 o2).
Proof.
  intros ax o1 o2 (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5).
  split; [exact B1 |].
  split; [apply st_join_wf; assumption |].
  split; [apply st_join_wf; assumption |].
  split; [apply st_join_wf; assumption |].
  apply ts_as_join_wf; assumption.
Qed.

(** The first statement ended normally and the second one ran. *)
Lemma ts_seq_sound_1 : forall ax o1 o2 out c,
  wf_out ax o1 -> wf_out ax o2 ->
  gamma_out ax o2 out c -> gamma_out ax (ts_seq ax o1 o2) out c.
Proof.
  intros ax o1 o2 out c (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5) G.
  unfold gamma_out in *. destruct out; cbn [out_channel ts_seq ao_normal ao_break
    ao_continue ao_return] in *; try exact G; apply st_join_sound_r; assumption.
Qed.

(** The first statement ended abnormally. *)
Lemma ts_seq_sound_2 : forall ax o1 o2 out c,
  wf_out ax o1 -> wf_out ax o2 -> out <> Out_normal ->
  gamma_out ax o1 out c -> gamma_out ax (ts_seq ax o1 o2) out c.
Proof.
  intros ax o1 o2 out c (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5) Hn G.
  unfold gamma_out in *. destruct out; cbn [out_channel ts_seq ao_normal ao_break
    ao_continue ao_return] in *; try congruence; apply st_join_sound_l; assumption.
Qed.

Definition ts_add_alarms (al : alarmset) (o : abs_out) : abs_out :=
  mk_abs_out (ao_normal o) (ao_break o) (ao_continue o) (ao_return o)
    (ts_as_join al (ao_alarms o)).

Lemma ts_add_alarms_wf : forall ax al o,
  wf_alarmset al -> wf_out ax o -> wf_out ax (ts_add_alarms al o).
Proof.
  intros ax al o Wa (A1 & A2 & A3 & A4 & A5).
  split; [exact A1 |]. split; [exact A2 |]. split; [exact A3 |]. split; [exact A4 |].
  apply ts_as_join_wf; assumption.
Qed.

Lemma ts_add_alarms_sound : forall ax al o out c,
  gamma_out ax o out c -> gamma_out ax (ts_add_alarms al o) out c.
Proof. intros ax al o out c G. destruct out; exact G. Qed.

Definition ts_if (ops : eval_ops) (ax : actx) (site : Z) (a : expr)
  (T1 T2 : abs_state -> abs_out) (st : abs_state) : abs_out :=
  match st with
  | ASBottom => out_bottom
  | ASState _ _ _ =>
      let al := snd (ev_expr ops ax site a st) in
      ts_add_alarms al
        (out_join ax (T1 (st_add_alarms al (ev_reduce ops ax true a st)))
           (T2 (st_add_alarms al (ev_reduce ops ax false a st))))
  end.

Lemma ts_if_wf : forall ops ax site a T1 T2 st,
  eval_ops_wf ops -> wf_actx ax ->
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  (forall x, wf_state ax x -> wf_out ax (T2 x)) ->
  wf_state ax st -> wf_out ax (ts_if ops ax site a T1 T2 st).
Proof.
  intros ops ax site a T1 T2 st (He & _ & _ & Hr) Wax H1 H2 Wst.
  destruct st as [| tm mem al]; [apply out_bottom_wf |].
  destruct (He ax site a _ Wax Wst) as [_ Wa]. unfold ts_if.
  apply ts_add_alarms_wf; [exact Wa |].
  apply out_join_wf; [apply H1 | apply H2];
    (apply st_add_alarms_wf; [exact Wa | apply Hr; assumption]).
Qed.

(** The state fed to the taken branch contains the concrete state. *)
Lemma ts_if_branch_sound : forall ops ge ax site a st e le m v b,
  eval_ops_sound ops -> eval_ops_wf ops ->
  wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
  gamma_state ax st (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  bool_val v (typeof a) m = Some b ->
  wf_state ax (st_add_alarms (snd (ev_expr ops ax site a st)) (ev_reduce ops ax b a st)) /\
  gamma_state ax
    (st_add_alarms (snd (ev_expr ops ax site a st)) (ev_reduce ops ax b a st))
    (mk_conc e le m).
Proof.
  intros ops ge ax site a st e le m v b (_ & _ & _ & Hr & _) (He & _ & _ & Hrw)
    Wax Wst Hctx G Hev Hb.
  destruct (Hr ge ax st e le m a v b Wax Wst Hctx G Hev Hb) as [_ Gr].
  destruct (He ax site a st Wax Wst) as [_ Wa]. split.
  - apply st_add_alarms_wf; [exact Wa | apply Hrw; assumption].
  - apply gamma_state_add_alarms. exact Gr.
Qed.

Definition ts_return (ops : eval_ops) (ax : actx) (site : Z) (a : expr)
  (st : abs_state) : abs_out :=
  match st with
  | ASBottom => out_bottom
  | ASState _ _ _ =>
      let al := snd (ev_expr ops ax site a st) in
      mk_abs_out ASBottom ASBottom ASBottom (st_add_alarms al st) al
  end.

Lemma ts_return_wf : forall ops ax site a st,
  eval_ops_wf ops -> wf_actx ax -> wf_state ax st ->
  wf_out ax (ts_return ops ax site a st).
Proof.
  intros ops ax site a st (He & _) Wax Wst.
  destruct st as [| tm mem al]; [apply out_bottom_wf |].
  destruct (He ax site a _ Wax Wst) as [_ Wa]. unfold ts_return.
  split; [exact I |]. split; [exact I |]. split; [exact I |].
  split; [apply st_add_alarms_wf; assumption | exact Wa].
Qed.

(** *** Loops *)

Definition ts_loop_mid (ax : actx) (T1 : abs_state -> abs_out) (inv : abs_state)
  : abs_state :=
  st_join ax (ao_normal (T1 inv)) (ao_continue (T1 inv)).

Definition ts_loop_o2 (ax : actx) (T1 T2 : abs_state -> abs_out) (inv : abs_state)
  : abs_out :=
  T2 (ts_loop_mid ax T1 inv).

(** Abstract effect of one iteration from loop head to loop head.  The
    alarm component of loop-head states is pinned to the alarms [al] of the
    loop entry, so the alarms of abandoned (widened) iterates never leak
    into the result. *)
Definition ts_loop_F (ax : actx) (al : alarmset) (T1 T2 : abs_state -> abs_out)
  (x : abs_state) : abs_state :=
  st_set_alarms al (ao_normal (ts_loop_o2 ax T1 T2 (st_set_alarms al x))).

(** Exit channels of a loop whose loop-head invariant is [inv]. *)
Definition ts_loop_exit (ax : actx) (T1 T2 : abs_state -> abs_out) (inv : abs_state)
  : abs_out :=
  let o1 := T1 inv in
  let o2 := ts_loop_o2 ax T1 T2 inv in
  mk_abs_out (st_join ax (ao_break o1) (ao_break o2)) ASBottom ASBottom
    (st_join ax (ao_return o1) (ao_return o2))
    (ts_as_join (ao_alarms o1) (ao_alarms o2)).

Definition ts_loop_inv (ax : actx) (hints : list Z) (wfuel nfuel : nat)
  (T1 T2 : abs_state -> abs_out) (st : abs_state) : abs_state :=
  st_set_alarms (as_alarms st)
    (fixpoint_loop ax hints wfuel nfuel (ts_loop_F ax (as_alarms st) T1 T2) st).

Definition ts_loop (ax : actx) (hints : list Z) (wfuel nfuel : nat)
  (T1 T2 : abs_state -> abs_out) (st : abs_state) : abs_out :=
  match st with
  | ASBottom => out_bottom
  | ASState _ _ _ => ts_loop_exit ax T1 T2 (ts_loop_inv ax hints wfuel nfuel T1 T2 st)
  end.

Lemma ts_loop_mid_wf : forall ax T1 inv,
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  wf_state ax inv -> wf_state ax (ts_loop_mid ax T1 inv).
Proof.
  intros ax T1 inv H1 W. destruct (H1 inv W) as (A1 & A2 & A3 & A4 & A5).
  apply st_join_wf; assumption.
Qed.

Lemma ts_loop_o2_wf : forall ax T1 T2 inv,
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  (forall x, wf_state ax x -> wf_out ax (T2 x)) ->
  wf_state ax inv -> wf_out ax (ts_loop_o2 ax T1 T2 inv).
Proof. intros ax T1 T2 inv H1 H2 W. apply H2. apply ts_loop_mid_wf; assumption. Qed.

Lemma ts_loop_F_wf : forall ax al T1 T2,
  wf_alarmset al ->
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  (forall x, wf_state ax x -> wf_out ax (T2 x)) ->
  forall x, wf_state ax x -> wf_state ax (ts_loop_F ax al T1 T2 x).
Proof.
  intros ax al T1 T2 Wa H1 H2 x W. unfold ts_loop_F.
  apply st_set_alarms_wf; [exact Wa |].
  apply (ts_loop_o2_wf ax T1 T2 _ H1 H2). apply st_set_alarms_wf; assumption.
Qed.

Lemma ts_loop_exit_wf : forall ax T1 T2 inv,
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  (forall x, wf_state ax x -> wf_out ax (T2 x)) ->
  wf_state ax inv -> wf_out ax (ts_loop_exit ax T1 T2 inv).
Proof.
  intros ax T1 T2 inv H1 H2 W.
  destruct (H1 inv W) as (A1 & A2 & A3 & A4 & A5).
  destruct (ts_loop_o2_wf ax T1 T2 inv H1 H2 W) as (B1 & B2 & B3 & B4 & B5).
  split; [apply st_join_wf; assumption |]. split; [exact I |]. split; [exact I |].
  split; [apply st_join_wf; assumption |]. apply ts_as_join_wf; assumption.
Qed.

(** The loop-head invariant: well-formed, contains the entry states, and is
    closed under one abstract iteration of the body. *)
Lemma ts_loop_inv_props : forall ax hints wfuel nfuel T1 T2 st,
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  (forall x, wf_state ax x -> wf_out ax (T2 x)) ->
  wf_state ax st ->
  wf_state ax (ts_loop_inv ax hints wfuel nfuel T1 T2 st) /\
  (forall c, gamma_state ax st c ->
             gamma_state ax (ts_loop_inv ax hints wfuel nfuel T1 T2 st) c) /\
  (forall c,
     gamma_state ax
       (ao_normal (ts_loop_o2 ax T1 T2 (ts_loop_inv ax hints wfuel nfuel T1 T2 st))) c ->
     gamma_state ax (ts_loop_inv ax hints wfuel nfuel T1 T2 st) c).
Proof.
  intros ax hints wfuel nfuel T1 T2 st H1 H2 Wst.
  pose proof (wf_alarms_of_state ax st Wst) as Wa.
  pose proof (ts_loop_F_wf ax (as_alarms st) T1 T2 Wa H1 H2) as HF.
  unfold ts_loop_inv. split; [| split].
  - apply st_set_alarms_wf; [exact Wa |]. apply fixpoint_loop_wf; assumption.
  - intros c G. apply gamma_state_set_alarms. apply fixpoint_loop_init; assumption.
  - intros c G. apply gamma_state_set_alarms.
    apply fixpoint_loop_step; try assumption.
    unfold ts_loop_F at 1. apply gamma_state_set_alarms. exact G.
Qed.

Lemma ts_loop_wf : forall ax hints wfuel nfuel T1 T2 st,
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  (forall x, wf_state ax x -> wf_out ax (T2 x)) ->
  wf_state ax st -> wf_out ax (ts_loop ax hints wfuel nfuel T1 T2 st).
Proof.
  intros ax hints wfuel nfuel T1 T2 st H1 H2 Wst.
  destruct st as [| tm mem al]; [apply out_bottom_wf |]. unfold ts_loop.
  apply ts_loop_exit_wf; try assumption.
  exact (proj1 (ts_loop_inv_props ax hints wfuel nfuel T1 T2 _ H1 H2 Wst)).
Qed.

(** Loop soundness for any closed loop-head invariant, by induction on the
    [exec_stmt] derivation of the loop: the entry state of every iteration
    is in [inv], and every exit is covered by [ts_loop_exit]. *)
Lemma ts_loop_exec_sound : forall fe ge ax (T1 T2 : abs_state -> abs_out) s1 s2 inv,
  (forall x, wf_state ax x -> wf_out ax (T1 x)) ->
  (forall x, wf_state ax x -> wf_out ax (T2 x)) ->
  (forall x e le m t le' m' out,
     ctx_ok ge ax e -> wf_state ax x -> gamma_state ax x (mk_conc e le m) ->
     exec_stmt fe ge e le m s1 t le' m' out ->
     gamma_out ax (T1 x) out (mk_conc e le' m')) ->
  (forall x e le m t le' m' out,
     ctx_ok ge ax e -> wf_state ax x -> gamma_state ax x (mk_conc e le m) ->
     exec_stmt fe ge e le m s2 t le' m' out ->
     gamma_out ax (T2 x) out (mk_conc e le' m')) ->
  wf_state ax inv ->
  (forall c, gamma_state ax (ao_normal (ts_loop_o2 ax T1 T2 inv)) c ->
             gamma_state ax inv c) ->
  forall e le m t le' m' out,
    exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
    ctx_ok ge ax e -> gamma_state ax inv (mk_conc e le m) ->
    gamma_out ax (ts_loop_exit ax T1 T2 inv) out (mk_conc e le' m').
Proof.
  intros fe ge ax T1 T2 s1 s2 inv W1 W2 S1 S2 Winv Hclosed e le m t le' m' out Hex.
  remember (Sloop s1 s2) as s eqn:Es.
  pose proof (W1 inv Winv) as (A1 & A2 & A3 & A4 & A5).
  pose proof (ts_loop_mid_wf ax T1 inv W1 Winv) as Wmid.
  pose proof (ts_loop_o2_wf ax T1 T2 inv W1 W2 Winv) as (B1 & B2 & B3 & B4 & B5).
  assert (Hmid : forall e0 le0 m0 t0 le1 m1 out1,
            ctx_ok ge ax e0 -> gamma_state ax inv (mk_conc e0 le0 m0) ->
            exec_stmt fe ge e0 le0 m0 s1 t0 le1 m1 out1 ->
            out_normal_or_continue out1 ->
            gamma_state ax (ts_loop_mid ax T1 inv) (mk_conc e0 le1 m1)).
  { intros e0 le0 m0 t0 le1 m1 out1 Hctx G Hx Hnc.
    pose proof (S1 inv e0 le0 m0 t0 le1 m1 out1 Hctx Winv G Hx) as Go.
    unfold ts_loop_mid, gamma_out in *. inversion Hnc; subst; cbn [out_channel] in Go.
    - apply st_join_sound_l; assumption.
    - apply st_join_sound_r; assumption. }
  induction Hex; try discriminate; inversion Es; subst; intros Hctx G.
  - (* stop1 *)
    pose proof (S1 inv e le m t le' m' out' Hctx Winv G Hex) as Go.
    unfold gamma_out, ts_loop_exit in *.
    match goal with H : out_break_or_return _ _ |- _ => inversion H; subst end;
      cbn [out_channel ao_normal ao_return] in *; apply st_join_sound_l; assumption.
  - (* stop2 *)
    pose proof (Hmid e le m t1 le1 m1 out1 Hctx G Hex1 H) as Gm.
    pose proof (S2 _ e le1 m1 t2 le2 m2 out2 Hctx Wmid Gm Hex2) as Go.
    fold (ts_loop_o2 ax T1 T2 inv) in Go.
    unfold gamma_out, ts_loop_exit in *.
    match goal with H : out_break_or_return _ _ |- _ => inversion H; subst end;
      cbn [out_channel ao_normal ao_return] in *; apply st_join_sound_r; assumption.
  - (* loop *)
    pose proof (Hmid e le m t1 le1 m1 out1 Hctx G Hex1 H) as Gm.
    pose proof (S2 _ e le1 m1 t2 le2 m2 Out_normal Hctx Wmid Gm Hex2) as Go.
    fold (ts_loop_o2 ax T1 T2 inv) in Go.
    apply IHHex3; [reflexivity | exact Hctx |].
    apply Hclosed. exact Go.
Qed.

(** ========================================================================= *)
(** Section 6: The generic statement transfer function                        *)
(** ========================================================================= *)

Fixpoint transfer_stmt_g (ops : eval_ops) (ax : actx) (hints : list Z)
  (wfuel nfuel : nat) (site : Z) (s : statement) (st : abs_state) {struct s}
  : abs_out :=
  match s with
  | Sskip => out_normal st (ASJust [])
  | Sassign a1 a2 => ts_assign ops ax site a1 a2 st
  | Sset id a => ts_set ops ax site id a st
  | Ssequence s1 s2 =>
      let o1 := transfer_stmt_g ops ax hints wfuel nfuel (2 * site) s1 st in
      ts_seq ax o1
        (transfer_stmt_g ops ax hints wfuel nfuel (2 * site + 1) s2 (ao_normal o1))
  | Sifthenelse a s1 s2 =>
      ts_if ops ax site a
        (transfer_stmt_g ops ax hints wfuel nfuel (2 * site) s1)
        (transfer_stmt_g ops ax hints wfuel nfuel (2 * site + 1) s2) st
  | Sloop s1 s2 =>
      ts_loop ax hints wfuel nfuel
        (transfer_stmt_g ops ax hints wfuel nfuel (2 * site) s1)
        (transfer_stmt_g ops ax hints wfuel nfuel (2 * site + 1) s2) st
  | Sbreak => mk_abs_out ASBottom st ASBottom ASBottom (ASJust [])
  | Scontinue => mk_abs_out ASBottom ASBottom st ASBottom (ASJust [])
  | Sreturn None => mk_abs_out ASBottom ASBottom ASBottom st (ASJust [])
  | Sreturn (Some a) => ts_return ops ax site a st
  | Slabel _ s1 => transfer_stmt_g ops ax hints wfuel nfuel (2 * site) s1 st
  | Scall _ _ _ => ts_top st
  | Sbuiltin _ _ _ _ => ts_top st
  | Sswitch _ _ => ts_top st
  | Sgoto _ => ts_top st
  end.

Lemma transfer_stmt_g_wf : forall ops ax hints wfuel nfuel,
  eval_ops_wf ops -> wf_actx ax ->
  forall s site st,
    wf_state ax st -> wf_out ax (transfer_stmt_g ops ax hints wfuel nfuel site s st).
Proof.
  intros ops ax hints wfuel nfuel Hw Wax.
  induction s as [ | a1 a2 | id a | optid a al0 | optid ef tyl al0
                 | s1 IHs1 s2 IHs2 | a s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2
                 | | | o | a ls | l s IHs | l ];
    intros site st Wst; cbn [transfer_stmt_g]; try apply ts_top_wf.
  - apply out_normal_wf; [exact Wst | exact wf_alarmset_none].
  - apply ts_assign_wf; assumption.
  - apply ts_set_wf; assumption.
  - apply ts_seq_wf; [apply IHs1; exact Wst |].
    apply IHs2. exact (proj1 (IHs1 (2 * site) st Wst)).
  - apply ts_if_wf; try assumption; intros x Wx; [apply IHs1 | apply IHs2]; exact Wx.
  - apply ts_loop_wf; try assumption; intros x Wx; [apply IHs1 | apply IHs2]; exact Wx.
  - split; [exact I |]. split; [exact Wst |]. split; [exact I |]. split; [exact I |].
    exact wf_alarmset_none.
  - split; [exact I |]. split; [exact I |]. split; [exact Wst |]. split; [exact I |].
    exact wf_alarmset_none.
  - destruct o as [a |].
    + apply ts_return_wf; assumption.
    + split; [exact I |]. split; [exact I |]. split; [exact I |]. split; [exact Wst |].
      exact wf_alarmset_none.
  - apply IHs. exact Wst.
Qed.

Lemma transfer_stmt_g_sound : forall ops fe ge ax hints wfuel nfuel,
  eval_ops_sound ops -> eval_ops_wf ops -> wf_actx ax ->
  forall s site st e le m t le' m' out,
    ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    exec_stmt fe ge e le m s t le' m' out ->
    gamma_out ax (transfer_stmt_g ops ax hints wfuel nfuel site s st) out
      (mk_conc e le' m').
Proof.
  intros ops fe ge ax hints wfuel nfuel Hs Hw Wax.
  induction s as [ | a1 a2 | id a | optid a al0 | optid ef tyl al0
                 | s1 IHs1 s2 IHs2 | a s1 IHs1 s2 IHs2 | s1 IHs1 s2 IHs2
                 | | | o | a ls | l s IHs | l ];
    intros site st e le m t le' m' out Hctx Wst G Hex;
    cbn [transfer_stmt_g];
    try (eapply ts_top_sound; exact G).
  - (* Sskip *)
    inversion Hex; subst. exact G.
  - (* Sassign *)
    inversion Hex; subst. unfold gamma_out. cbn [out_channel].
    eapply ts_assign_sound; eassumption.
  - (* Sset *)
    inversion Hex; subst. unfold gamma_out. cbn [out_channel].
    eapply ts_set_sound; eassumption.
  - (* Ssequence *)
    pose proof (transfer_stmt_g_wf ops ax hints wfuel nfuel Hw Wax s1 (2 * site) st Wst)
      as Wo1.
    pose proof (transfer_stmt_g_wf ops ax hints wfuel nfuel Hw Wax s2 (2 * site + 1) _
                  (proj1 Wo1)) as Wo2.
    inversion Hex; subst.
    + apply ts_seq_sound_1; [exact Wo1 | exact Wo2 |].
      match goal with
      | Hx1 : exec_stmt _ _ _ _ _ s1 _ ?l1 ?mm1 Out_normal,
        Hx2 : exec_stmt _ _ _ ?l1 ?mm1 s2 _ _ _ _ |- _ =>
          eapply IHs2; [exact Hctx | exact (proj1 Wo1) | | exact Hx2];
          exact (IHs1 (2 * site) st e le m _ l1 mm1 Out_normal Hctx Wst G Hx1)
      end.
    + apply ts_seq_sound_2; [exact Wo1 | exact Wo2 | assumption |].
      eapply IHs1; eassumption.
  - (* Sifthenelse *)
    inversion Hex; subst.
    destruct st as [| tm mem al]; [contradiction |]. unfold ts_if.
    apply ts_add_alarms_sound.
    match goal with
    | Hev : eval_expr _ _ _ _ _ ?v1, Hb : bool_val ?v1 _ _ = Some ?b |- _ =>
        destruct (ts_if_branch_sound ops ge ax site a _ e le m v1 b Hs Hw Wax Wst
                    Hctx G Hev Hb) as [Wr Gr]
    end.
    assert (Wt : wf_state ax
              (st_add_alarms (snd (ev_expr ops ax site a (ASState tm mem al)))
                 (ev_reduce ops ax true a (ASState tm mem al)))).
    { destruct Hw as (He & _ & _ & Hrw).
      apply st_add_alarms_wf; [exact (proj2 (He ax site a _ Wax Wst)) |].
      apply Hrw; assumption. }
    assert (Wf : wf_state ax
              (st_add_alarms (snd (ev_expr ops ax site a (ASState tm mem al)))
                 (ev_reduce ops ax false a (ASState tm mem al)))).
    { destruct Hw as (He & _ & _ & Hrw).
      apply st_add_alarms_wf; [exact (proj2 (He ax site a _ Wax Wst)) |].
      apply Hrw; assumption. }
    pose proof (transfer_stmt_g_wf ops ax hints wfuel nfuel Hw Wax s1 (2 * site) _ Wt)
      as Wo1.
    pose proof (transfer_stmt_g_wf ops ax hints wfuel nfuel Hw Wax s2 (2 * site + 1) _ Wf)
      as Wo2.
    destruct b.
    + apply out_join_sound_l; [exact Wo1 | exact Wo2 |].
      eapply IHs1; [exact Hctx | exact Wt | exact Gr | eassumption].
    + apply out_join_sound_r; [exact Wo1 | exact Wo2 |].
      eapply IHs2; [exact Hctx | exact Wf | exact Gr | eassumption].
  - (* Sloop *)
    destruct st as [| tm mem al]; [contradiction |]. unfold ts_loop.
    assert (H1 : forall x, wf_state ax x ->
              wf_out ax (transfer_stmt_g ops ax hints wfuel nfuel (2 * site) s1 x))
      by (intros x Wx; apply transfer_stmt_g_wf; assumption).
    assert (H2 : forall x, wf_state ax x ->
              wf_out ax (transfer_stmt_g ops ax hints wfuel nfuel (2 * site + 1) s2 x))
      by (intros x Wx; apply transfer_stmt_g_wf; assumption).
    destruct (ts_loop_inv_props ax hints wfuel nfuel _ _ _ H1 H2 Wst)
      as (Winv & Hinit & Hclosed).
    eapply (ts_loop_exec_sound fe ge ax _ _ s1 s2 _ H1 H2); try eassumption.
    + intros x e1 le1 m1 t1 le1' m1' out1 Hc Wx Gx Hx.
      eapply IHs1; eassumption.
    + intros x e1 le1 m1 t1 le1' m1' out1 Hc Wx Gx Hx.
      eapply IHs2; eassumption.
    + apply Hinit. exact G.
  - (* Sbreak *)
    inversion Hex; subst. exact G.
  - (* Scontinue *)
    inversion Hex; subst. exact G.
  - (* Sreturn *)
    inversion Hex; subst.
    + exact G.
    + destruct st as [| tm mem al]; [contradiction |].
      unfold ts_return, gamma_out. cbn [out_channel ao_return].
      apply gamma_state_add_alarms. exact G.
  - (* Slabel *)
    inversion Hex.
Qed.

(** ========================================================================= *)
(** Section 7: Boolean well-formedness checkers and the guarded evaluator     *)
(** ========================================================================= *)

(** The checkers are sound ([= true] implies the well-formedness
    predicate).  They are only used to guard the outputs of the evaluator:
    an output that fails its check is replaced by a sound well-formed
    over-approximation. *)

Ltac ts_bool_hyps :=
  repeat match goal with
         | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
         | H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
         | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
         | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
         end.

Definition ts_wf_ival_in_b (iv : ival_in) : bool :=
  match iv with
  | IBot => true
  | IRange lo hi rem modu =>
      Z.ltb 0 modu && Z.leb 0 rem && Z.ltb rem modu &&
      match lo with Some a => Z.eqb (a mod modu) rem | None => true end &&
      match hi with Some b => Z.eqb (b mod modu) rem | None => true end &&
      match lo, hi with Some a, Some b => Z.leb a b | _, _ => true end
  end.

Lemma ts_wf_ival_in_b_sound : forall iv, ts_wf_ival_in_b iv = true -> wf_ival_in iv.
Proof.
  intros [| lo hi rem modu] H; [exact I |]. cbn [ts_wf_ival_in_b] in H.
  unfold wf_ival_in. destruct lo as [a |], hi as [b |]; ts_bool_hyps;
    repeat apply conj; try assumption; try exact I; try lia.
Qed.

Definition ts_wf_fval_b (prec emax : Z) (fv : FvalSpec.fval prec emax) : bool :=
  match fv with
  | FvalSpec.FNaN => true
  | FvalSpec.FItv lo hi _ =>
      negb (FvalFloat.flt_is_nan prec emax lo) &&
      negb (FvalFloat.flt_is_nan prec emax hi) &&
      FvalFloat.flt_leb prec emax lo hi
  end.

Lemma ts_wf_fval_b_sound : forall prec emax (fv : FvalSpec.fval prec emax),
  1 < prec -> prec < emax -> ts_wf_fval_b prec emax fv = true -> FvalSpec.wf fv.
Proof.
  intros prec emax [| lo hi nan] Hp He H; [exact I |].
  cbn [ts_wf_fval_b] in H. apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply negb_true_iff in H1. apply negb_true_iff in H2.
  cbn [FvalSpec.wf]. apply (FvalFloat.flt_leb_le prec emax lo hi Hp He H1 H2). exact H3.
Qed.

Definition ts_wf_ival_b (iv : CvalTypes.ival) : bool :=
  match iv with
  | CvalTypes.ISet s => ts_sorted_b s && Z.leb (Z.of_nat (length s)) engine_sc
  | CvalTypes.IFloat32 fv => ts_wf_fval_b 24 128 fv
  | CvalTypes.IFloat64 fv => ts_wf_fval_b 53 1024 fv
  | CvalTypes.ITop t =>
      ts_wf_ival_in_b
        (IRange (IvalSpec.min t) (IvalSpec.max t) (IvalSpec.rem t) (IvalSpec.modu t))
  end.

Lemma ts_wf_ival_b_sound : forall iv,
  ts_wf_ival_b iv = true -> CvalTypes.wf_ival engine_sc iv.
Proof.
  intros [s | fv | fv | t] H; cbn [ts_wf_ival_b] in H; cbn [CvalTypes.wf_ival].
  - apply andb_true_iff in H. destruct H as [H1 H2]. split.
    + apply ts_sorted_b_sound. exact H1.
    + apply Z.leb_le. exact H2.
  - apply (ts_wf_fval_b_sound 24 128); [lia | lia | exact H].
  - apply (ts_wf_fval_b_sound 53 1024); [lia | lia | exact H].
  - destruct t as [mn mx r md]. apply CvalOffsetmapBridge.ival_in_wf_to_itv.
    apply ts_wf_ival_in_b_sound. exact H.
Qed.

Definition ts_ival_non_bottom_b (iv : CvalTypes.ival) : bool :=
  match iv with
  | CvalTypes.ISet nil => false
  | _ => true
  end.

Definition ts_ival_int_only_b (iv : CvalTypes.ival) : bool :=
  match iv with
  | CvalTypes.IFloat32 _ => false
  | CvalTypes.IFloat64 _ => false
  | _ => true
  end.

Definition ts_wf_entry_b (kv : Z * CvalTypes.ival) : bool :=
  Z.leb 0 (fst kv) && ts_wf_ival_b (snd kv) && ts_ival_non_bottom_b (snd kv) &&
  (if Z.ltb 0 (fst kv) then ts_ival_int_only_b (snd kv) else true).

Lemma ts_wf_entry_b_sound : forall kv,
  ts_wf_entry_b kv = true -> CvalTypes.wf_cval_entry engine_sc kv.
Proof.
  intros [k iv] H. unfold ts_wf_entry_b in H. cbn [fst snd] in H.
  apply andb_true_iff in H. destruct H as [H H4].
  apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  unfold CvalTypes.wf_cval_entry. cbn [fst snd].
  split; [apply Z.leb_le; exact H1 |].
  split; [apply ts_wf_ival_b_sound; exact H2 |].
  split.
  - destruct iv as [[| x s] | fv | fv | t]; try exact I. discriminate.
  - intros Hk. apply Z.ltb_lt in Hk. rewrite Hk in H4.
    destruct iv; try exact I; discriminate.
Qed.

Definition ts_wf_cval_b (cv : CvalTypes.cval) : bool :=
  match cv with
  | CvalTypes.CVTop bs _ =>
      match bs with
      | CvalTypes.BSTop => true
      | CvalTypes.BSFin l => ts_sorted_b l && forallb (Z.ltb 0) l
      end
  | CvalTypes.CVMap m => ts_sorted_b (map fst m) && forallb ts_wf_entry_b m
  end.

Lemma ts_wf_cval_b_sound : forall cv,
  ts_wf_cval_b cv = true -> CvalTypes.wf_cval engine_sc cv.
Proof.
  intros [bs org | m] H; cbn [ts_wf_cval_b] in H; cbn [CvalTypes.wf_cval].
  - destruct bs as [| l]; [exact I |].
    apply andb_true_iff in H. destruct H as [H1 H2]. split.
    + apply ts_sorted_b_sound. exact H1.
    + apply Forall_forall. intros b Hb. rewrite forallb_forall in H2.
      apply Z.ltb_lt. apply H2. exact Hb.
  - apply andb_true_iff in H. destruct H as [H1 H2]. split.
    + apply ts_sorted_b_sound. exact H1.
    + apply Forall_forall. intros kv Hin. rewrite forallb_forall in H2.
      apply ts_wf_entry_b_sound. apply H2. exact Hin.
Qed.

Definition ts_wf_addr_b (a : addr_bits) : bool :=
  match a with
  | ABTop bs _ =>
      match bs with
      | CvalTypes.BSTop => true
      | CvalTypes.BSFin l => ts_sorted_b l && forallb (Z.leb 0) l
      end
  | ABMap m =>
      ts_sorted_b (map fst m) &&
      forallb (fun kv => Z.leb 0 (fst kv) && ts_wf_ival_in_b (snd kv) &&
                         match snd kv with IBot => false | _ => true end) m
  end.

Definition ts_wf_loc_b (l : location) : bool :=
  ts_wf_addr_b (loc_addr l) &&
  match loc_size l with
  | SValue n => Z.leb 0 n
  | STop => true
  end.

Lemma ts_wf_loc_b_sound : forall l, ts_wf_loc_b l = true -> wf_loc l.
Proof.
  intros [a sz] H. unfold ts_wf_loc_b in H. cbn [loc_addr loc_size] in H.
  apply andb_true_iff in H. destruct H as [Ha Hs]. split; cbn [loc_addr loc_size].
  - destruct a as [bs org | m]; cbn [ts_wf_addr_b] in Ha; cbn [wf_addr].
    + destruct bs as [| l]; [exact I |].
      apply andb_true_iff in Ha. destruct Ha as [H1 H2]. split.
      * apply ts_sorted_b_sound. exact H1.
      * apply Forall_forall. intros b Hb. rewrite forallb_forall in H2.
        apply Z.leb_le. apply H2. exact Hb.
    + apply andb_true_iff in Ha. destruct Ha as [H1 H2]. split.
      * apply ts_sorted_b_sound. exact H1.
      * apply Forall_forall. intros kv Hin. rewrite forallb_forall in H2.
        specialize (H2 kv Hin).
        apply andb_true_iff in H2. destruct H2 as [H2 H5].
        apply andb_true_iff in H2. destruct H2 as [H3 H4].
        split; [apply Z.leb_le; exact H3 |].
        split; [apply ts_wf_ival_in_b_sound; exact H4 |].
        intro Hc. rewrite Hc in H5. discriminate.
  - destruct sz as [n |]; [apply Z.leb_le; exact Hs | exact I].
Qed.

Definition ts_wf_temps_b (tm : temp_map) : bool :=
  ts_sorted_b (map fst tm) &&
  forallb (fun kv => Z.ltb 0 (fst kv) && ts_wf_cval_b (tv_val (snd kv))) tm.

Lemma ts_wf_temps_b_sound : forall tm, ts_wf_temps_b tm = true -> wf_temps tm.
Proof.
  intros tm H. unfold ts_wf_temps_b in H. apply andb_true_iff in H.
  destruct H as [H1 H2]. split.
  - apply ts_sorted_b_sound. exact H1.
  - apply Forall_forall. intros kv Hin. rewrite forallb_forall in H2.
    specialize (H2 kv Hin). apply andb_true_iff in H2. destruct H2 as [H3 H4].
    split; [apply Z.ltb_lt; exact H3 |]. apply ts_wf_cval_b_sound. exact H4.
Qed.

Definition ts_wf_slice_b (s : slice) : bool :=
  Z.leb (sl_lo s) (sl_hi s) && Z.ltb 0 (sl_modu s) && Z.leb 0 (sl_rem s) &&
  Z.ltb (sl_rem s) (sl_modu s) &&
  match vou_val (sl_val s) with
  | VInt lo hi rem modu => ts_wf_ival_in_b (IRange lo hi rem modu)
  | _ => true
  end &&
  (if vou_is_isotropic (sl_val s)
   then Z.eqb (sl_rem s) 0 && Z.eqb (sl_modu s) 1
   else true).

Lemma ts_wf_slice_b_sound : forall s, ts_wf_slice_b s = true -> wf_slice s.
Proof.
  intros s H. unfold ts_wf_slice_b in H.
  apply andb_true_iff in H. destruct H as [H H6].
  apply andb_true_iff in H. destruct H as [H H5].
  apply andb_true_iff in H. destruct H as [H H4].
  apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3.
  apply Z.ltb_lt in H4. unfold wf_slice.
  split; [exact H1 |]. split; [exact H2 |]. split; [lia |]. split.
  - unfold wf_vou, wf_v_scalar. destruct (vou_val (sl_val s)); try exact I.
    apply ts_wf_ival_in_b_sound. exact H5.
  - intros Hi. rewrite Hi in H6. apply andb_true_iff in H6. destruct H6 as [A B].
    apply Z.eqb_eq in A. apply Z.eqb_eq in B. split; assumption.
Qed.

Fixpoint ts_wf_slices_b (start : Z) (m : offsetmap) {struct m} : bool :=
  match m with
  | [] => true
  | s :: tl =>
      ts_wf_slice_b s && Z.eqb (sl_lo s) start &&
      match tl with
      | [] => true
      | s2 :: _ => negb (slices_can_coalesce s s2)
      end &&
      ts_wf_slices_b (sl_hi s + 1) tl
  end.

Lemma ts_wf_slices_b_sound : forall m start,
  ts_wf_slices_b start m = true -> wf_slices_from start m.
Proof.
  induction m as [| s tl IH]; intros start H; [exact I |].
  cbn [ts_wf_slices_b] in H.
  apply andb_true_iff in H. destruct H as [H H4].
  apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  cbn [wf_slices_from].
  split; [apply ts_wf_slice_b_sound; exact H1 |].
  split; [apply Z.eqb_eq; exact H2 |].
  split; [| apply IH; exact H4].
  destruct tl as [| s2 r]; [exact I | apply negb_true_iff; exact H3].
Qed.

Definition ts_wf_binding_b (env : model_env) (kv : base_id * offsetmap) : bool :=
  Z.leb 0 (fst kv) && ts_wf_slices_b 0 (snd kv) &&
  match size_from_validity (bi_validity (env (fst kv))) with
  | Value k => Z.eqb k (om_size (snd kv))
  | Bottom => false
  end.

Definition ts_wf_model_b (env : model_env) (st : model) : bool :=
  match st with
  | MMap m => ts_sorted_b (map fst m) && forallb (ts_wf_binding_b env) m
  | _ => true
  end.

Lemma ts_wf_model_b_sound : forall env st,
  ts_wf_model_b env st = true -> wf_model env st.
Proof.
  intros env [| | m] H; try exact I. cbn [ts_wf_model_b] in H.
  apply andb_true_iff in H. destruct H as [H1 H2]. split.
  - apply ts_sorted_b_sound. exact H1.
  - apply Forall_forall. intros kv Hin. rewrite forallb_forall in H2.
    specialize (H2 kv Hin). unfold ts_wf_binding_b in H2.
    apply andb_true_iff in H2. destruct H2 as [H2 H5].
    apply andb_true_iff in H2. destruct H2 as [H3 H4].
    split; [apply Z.leb_le; exact H3 |].
    split; [apply ts_wf_slices_b_sound; exact H4 |].
    destruct (size_from_validity (bi_validity (env (fst kv)))) as [| k];
      [discriminate |].
    apply Z.eqb_eq in H5. subst k. reflexivity.
Qed.

Definition ts_wf_state_b (ax : actx) (st : abs_state) : bool :=
  match st with
  | ASBottom => true
  | ASState tm mem al =>
      ts_wf_temps_b tm && ts_wf_model_b (ax_menv ax) mem && ts_wf_alarmset_b al
  end.

Lemma ts_wf_state_b_sound : forall ax st, ts_wf_state_b ax st = true -> wf_state ax st.
Proof.
  intros ax [| tm mem al] H; [exact I |]. cbn [ts_wf_state_b] in H.
  apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply wf_state_as.
  - apply ts_wf_temps_b_sound. exact H1.
  - apply ts_wf_model_b_sound. exact H2.
  - apply ts_wf_alarmset_b_sound. exact H3.
Qed.

(** Guards. *)

Definition ts_loc_top : location := mk_loc (ABTop CvalTypes.BSTop 0) STop.

Definition ts_guard_cval (cv : CvalTypes.cval) : CvalTypes.cval :=
  if ts_wf_cval_b cv then cv else CvalSpec.cv_top.

Definition ts_guard_alarms (al : alarmset) : alarmset :=
  if ts_wf_alarmset_b al then al else ASAllBut [].

Definition ts_guard_loc (l : location) : location :=
  if ts_wf_loc_b l then l else ts_loc_top.

Lemma ts_guard_cval_wf : forall cv, CvalTypes.wf_cval engine_sc (ts_guard_cval cv).
Proof.
  intros cv. unfold ts_guard_cval. destruct (ts_wf_cval_b cv) eqn:E.
  - apply ts_wf_cval_b_sound. exact E.
  - apply CvalSpec.cv_top_wf.
Qed.

Lemma ts_guard_cval_sound : forall sg cv v,
  gamma_val sg cv v -> gamma_val sg (ts_guard_cval cv) v.
Proof.
  intros sg cv v G. unfold ts_guard_cval. destruct (ts_wf_cval_b cv); [exact G |].
  destruct G as [E | G]; [left; exact E | right].
  unfold CvalCompCertBridge.gamma_cc_val in *.
  destruct v; try contradiction; apply CvalSpec.cv_top_sound; try exact I.
  unfold engine_bm. lia.
Qed.

Lemma ts_guard_alarms_wf : forall al, wf_alarmset (ts_guard_alarms al).
Proof.
  intros al. unfold ts_guard_alarms. destruct (ts_wf_alarmset_b al) eqn:E.
  - apply ts_wf_alarmset_b_sound. exact E.
  - exact wf_alarmset_all.
Qed.

Lemma ts_guard_alarms_true : forall al key,
  as_find key (ts_guard_alarms al) = STTrue -> as_find key al = STTrue.
Proof.
  intros al key H. unfold ts_guard_alarms in H.
  destruct (ts_wf_alarmset_b al); [exact H | discriminate].
Qed.

Lemma ts_guard_loc_wf : forall l, wf_loc (ts_guard_loc l).
Proof.
  intros l. unfold ts_guard_loc. destruct (ts_wf_loc_b l) eqn:E.
  - apply ts_wf_loc_b_sound. exact E.
  - split; exact I.
Qed.

Lemma ts_guard_loc_sound : forall l b o,
  0 <= b -> gamma_loc l b o -> gamma_loc (ts_guard_loc l) b o.
Proof.
  intros l b o Hb G. unfold ts_guard_loc. destruct (ts_wf_loc_b l); [exact G |].
  exact Hb.
Qed.

(** The guarded evaluator: every output of [ops] that fails its
    well-formedness check is replaced by a well-formed over-approximation
    ([cv_top], the top location, [ASAllBut []], the unreduced state). *)
Definition ts_guard_ops (ops : eval_ops) : eval_ops :=
  mk_eval_ops
    (fun ax site a st =>
       let r := ev_expr ops ax site a st in
       (ts_guard_cval (fst r), ts_guard_alarms (snd r)))
    (fun ax site a st =>
       let r := ev_lvalue ops ax site a st in
       (ts_guard_loc (fst r), ts_guard_alarms (snd r)))
    (fun ax site t1 t2 cv =>
       let r := ev_cast ops ax site t1 t2 cv in
       (ts_guard_cval (fst r), ts_guard_alarms (snd r)))
    (fun ax b a st =>
       let r := ev_reduce ops ax b a st in
       if ts_wf_state_b ax r then r else st).

Lemma ts_guard_ops_wf : forall ops, eval_ops_wf (ts_guard_ops ops).
Proof.
  intros ops. split; [| split; [| split]].
  - intros ax site a st _ _. cbn [ts_guard_ops ev_expr fst snd].
    split; [apply ts_guard_cval_wf | apply ts_guard_alarms_wf].
  - intros ax site a st _ _. cbn [ts_guard_ops ev_lvalue fst snd].
    split; [apply ts_guard_loc_wf | apply ts_guard_alarms_wf].
  - intros ax site t1 t2 cv _ _. cbn [ts_guard_ops ev_cast fst snd].
    split; [apply ts_guard_cval_wf | apply ts_guard_alarms_wf].
  - intros ax b a st _ Wst. cbn [ts_guard_ops ev_reduce].
    destruct (ts_wf_state_b ax (ev_reduce ops ax b a st)) eqn:E; [| exact Wst].
    apply ts_wf_state_b_sound. exact E.
Qed.

Lemma ts_guard_ops_sound : forall ops,
  eval_ops_sound ops -> eval_ops_sound (ts_guard_ops ops).
Proof.
  intros ops (He & Hl & Hc & Hr & Hd). split; [| split; [| split; [| split]]].
  - intros ge ax site st e le m a v Wax Wst Hctx G Hev.
    destruct (He ge ax site st e le m a v Wax Wst Hctx G Hev) as (_ & _ & Gv).
    cbn [ts_guard_ops ev_expr fst snd].
    split; [apply ts_guard_cval_wf |]. split; [apply ts_guard_alarms_wf |].
    apply ts_guard_cval_sound. exact Gv.
  - intros ge ax site st e le m a blk ofs bf Wax Wst Hctx G Hev.
    destruct (Hl ge ax site st e le m a blk ofs bf Wax Wst Hctx G Hev) as (_ & _ & Gl).
    cbn [ts_guard_ops ev_lvalue fst snd].
    split; [apply ts_guard_loc_wf |]. split; [apply ts_guard_alarms_wf |].
    apply ts_guard_loc_sound; [lia | exact Gl].
  - intros ax site t1 t2 cv v v' m Wax Wcv Gv Hcast.
    destruct (Hc ax site t1 t2 cv v v' m Wax Wcv Gv Hcast) as (_ & _ & Gc).
    cbn [ts_guard_ops ev_cast fst snd].
    split; [apply ts_guard_cval_wf |]. split; [apply ts_guard_alarms_wf |].
    apply ts_guard_cval_sound. exact Gc.
  - intros ge ax st e le m a v b Wax Wst Hctx G Hev Hb.
    destruct (Hr ge ax st e le m a v b Wax Wst Hctx G Hev Hb) as (_ & Gr).
    cbn [ts_guard_ops ev_reduce].
    destruct (ts_wf_state_b ax (ev_reduce ops ax b a st)) eqn:E.
    + split; [apply ts_wf_state_b_sound; exact E | exact Gr].
    + split; [exact Wst | exact G].
  - intros ge ax site st e le m a v Wax Wst Hctx G Hev Ha.
    cbn [ts_guard_ops ev_expr snd] in Ha.
    apply ts_guard_alarms_true in Ha.
    exact (Hd ge ax site st e le m a v Wax Wst Hctx G Hev Ha).
Qed.

(** ========================================================================= *)
(** Section 8: [transfer_stmt], [analyze_stmt] and the headline theorems      *)
(** ========================================================================= *)

Definition transfer_stmt (ops : eval_ops) (ax : actx) (hints : list Z)
  (wfuel nfuel : nat) (site : Z) (s : statement) (st : abs_state) : abs_out :=
  transfer_stmt_g (ts_guard_ops ops) ax hints wfuel nfuel site s st.

Definition analyze_stmt (ops : eval_ops) (ax : actx) (hints : list Z)
  (wfuel nfuel : nat) (s : statement) (st : abs_state) : abs_out :=
  transfer_stmt ops ax hints wfuel nfuel 1 s st.

(** State fed to the branch [b] of a conditional on [a]. *)
Definition ts_branch_state (ops : eval_ops) (ax : actx) (site : Z) (a : expr)
  (b : bool) (st : abs_state) : abs_state :=
  st_add_alarms (snd (ev_expr (ts_guard_ops ops) ax site a st))
    (ev_reduce (ts_guard_ops ops) ax b a st).

Theorem st_join_sound : forall ax a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax a c \/ gamma_state ax b c -> gamma_state ax (st_join ax a b) c.
Proof.
  intros ax a b c Wa Wb [G | G];
    [apply st_join_sound_l | apply st_join_sound_r]; assumption.
Qed.

Theorem st_widen_sound : forall ax hints a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax a c \/ gamma_state ax b c ->
  gamma_state ax (st_widen ax hints a b) c.
Proof.
  intros ax hints a b c Wa Wb [G | G];
    [apply st_widen_sound_l | apply st_widen_sound_r]; assumption.
Qed.

Theorem st_narrow_sound_both : forall ax a b c,
  wf_state ax a -> wf_state ax b ->
  gamma_state ax a c -> gamma_state ax b c -> gamma_state ax (st_narrow ax a b) c.
Proof. exact st_narrow_sound. Qed.

Theorem st_is_included_gamma : forall ax a b c,
  wf_state ax a -> wf_state ax b -> st_is_included ax a b = true ->
  gamma_state ax a c -> gamma_state ax b c.
Proof. exact st_is_included_sound. Qed.

Theorem st_lattice_wf : forall ax hints a b,
  wf_state ax a -> wf_state ax b ->
  wf_state ax (st_join ax a b) /\ wf_state ax (st_widen ax hints a b) /\
  wf_state ax (st_narrow ax a b).
Proof.
  intros ax hints a b Wa Wb. split; [apply st_join_wf; assumption |].
  split; [apply st_widen_wf; assumption | apply st_narrow_wf; assumption].
Qed.

Theorem out_join_sound : forall ax o1 o2 out c,
  wf_out ax o1 -> wf_out ax o2 ->
  gamma_out ax o1 out c \/ gamma_out ax o2 out c ->
  gamma_out ax (out_join ax o1 o2) out c.
Proof.
  intros ax o1 o2 out c W1 W2 [G | G];
    [apply out_join_sound_l | apply out_join_sound_r]; assumption.
Qed.

Theorem out_top_gamma : forall ax out c, gamma_out ax out_top out c.
Proof. exact out_top_sound. Qed.

Theorem transfer_stmt_wf : forall ops ax hints wfuel nfuel site s st,
  wf_actx ax -> wf_state ax st ->
  wf_out ax (transfer_stmt ops ax hints wfuel nfuel site s st).
Proof.
  intros ops ax hints wfuel nfuel site s st Wax Wst. unfold transfer_stmt.
  apply transfer_stmt_g_wf; [apply ts_guard_ops_wf | exact Wax | exact Wst].
Qed.

(** Statement soundness: every terminating execution of [s] without
    undefined behaviour, started in a state described by [st], ends in a
    state described by the channel of its outcome. *)
Theorem transfer_stmt_exec_sound :
  forall ops fe ge ax hints wfuel nfuel site s st e le m t le' m' out,
    eval_ops_sound ops -> wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    exec_stmt fe ge e le m s t le' m' out ->
    gamma_out ax (transfer_stmt ops ax hints wfuel nfuel site s st) out
      (mk_conc e le' m').
Proof.
  intros ops fe ge ax hints wfuel nfuel site s st e le m t le' m' out
    Hs Wax Hctx Wst G Hex. unfold transfer_stmt.
  eapply transfer_stmt_g_sound; try eassumption.
  - apply ts_guard_ops_sound. exact Hs.
  - apply ts_guard_ops_wf.
Qed.

Theorem analyze_stmt_sound :
  forall ops fe ge ax hints wfuel nfuel s st e le m t le' m' out,
    eval_ops_sound ops -> wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    exec_stmt fe ge e le m s t le' m' out ->
    gamma_out ax (analyze_stmt ops ax hints wfuel nfuel s st) out (mk_conc e le' m').
Proof. intros. unfold analyze_stmt. eapply transfer_stmt_exec_sound; eassumption. Qed.

Theorem analyze_stmt_wf : forall ops ax hints wfuel nfuel s st,
  wf_actx ax -> wf_state ax st -> wf_out ax (analyze_stmt ops ax hints wfuel nfuel s st).
Proof. intros. unfold analyze_stmt. apply transfer_stmt_wf; assumption. Qed.

(** Step theorems against the upstream Clight primitives. *)

Theorem transfer_Sset_sound :
  forall ops ge ax hints wfuel nfuel site id a st e le m v,
    eval_ops_sound ops -> wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_expr ge e le m a v ->
    gamma_out ax (transfer_stmt ops ax hints wfuel nfuel site (Sset id a) st)
      Out_normal (mk_conc e (PTree.set id v le) m).
Proof.
  intros ops ge ax hints wfuel nfuel site id a st e le m v Hs Wax Hctx Wst G Hev.
  unfold transfer_stmt, gamma_out. cbn [transfer_stmt_g out_channel].
  eapply ts_set_sound; try eassumption. apply ts_guard_ops_sound. exact Hs.
Qed.

Theorem transfer_Sassign_sound :
  forall ops ge ax hints wfuel nfuel site a1 a2 st e le m blk ofs bf v2 v m',
    eval_ops_sound ops -> wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_lvalue ge e le m a1 blk ofs bf ->
    Clight.eval_expr ge e le m a2 v2 ->
    sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
    assign_loc ge (typeof a1) m blk ofs bf v m' ->
    gamma_out ax (transfer_stmt ops ax hints wfuel nfuel site (Sassign a1 a2) st)
      Out_normal (mk_conc e le m').
Proof.
  intros ops ge ax hints wfuel nfuel site a1 a2 st e le m blk ofs bf v2 v m'
    Hs Wax Hctx Wst G Hlv Hev Hcast Has.
  unfold transfer_stmt, gamma_out. cbn [transfer_stmt_g out_channel].
  eapply ts_assign_sound; try eassumption. apply ts_guard_ops_sound. exact Hs.
Qed.

(** The state fed to the taken branch is well-formed and contains the
    concrete state; the outcome of the conditional covers the outcome of
    that branch. *)
Theorem transfer_Sifthenelse_branch_sound :
  forall ops ge ax hints wfuel nfuel site a s1 s2 st e le m v b,
    eval_ops_sound ops -> wf_actx ax -> ctx_ok ge ax e -> wf_state ax st ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_expr ge e le m a v ->
    bool_val v (typeof a) m = Some b ->
    wf_state ax (ts_branch_state ops ax site a b st) /\
    gamma_state ax (ts_branch_state ops ax site a b st) (mk_conc e le m) /\
    forall out c,
      gamma_out ax
        (transfer_stmt ops ax hints wfuel nfuel
           (if b then 2 * site else 2 * site + 1) (if b then s1 else s2)
           (ts_branch_state ops ax site a b st)) out c ->
      gamma_out ax
        (transfer_stmt ops ax hints wfuel nfuel site (Sifthenelse a s1 s2) st) out c.
Proof.
  intros ops ge ax hints wfuel nfuel site a s1 s2 st e le m v b
    Hs Wax Hctx Wst G Hev Hb.
  pose proof (ts_guard_ops_sound ops Hs) as Hgs.
  pose proof (ts_guard_ops_wf ops) as Hgw.
  destruct (ts_if_branch_sound (ts_guard_ops ops) ge ax site a st e le m v b
              Hgs Hgw Wax Wst Hctx G Hev Hb) as [Wr Gr].
  split; [exact Wr |]. split; [exact Gr |].
  intros out c Go. unfold transfer_stmt in *. cbn [transfer_stmt_g].
  destruct st as [| tm mem al]; [contradiction |]. unfold ts_if.
  apply ts_add_alarms_sound.
  assert (Wt : forall b0, wf_state ax
            (ts_branch_state ops ax site a b0 (ASState tm mem al))).
  { intros b0. destruct Hgw as (He & _ & _ & Hrw). unfold ts_branch_state.
    apply st_add_alarms_wf; [exact (proj2 (He ax site a _ Wax Wst)) |].
    apply Hrw; assumption. }
  pose proof (transfer_stmt_g_wf (ts_guard_ops ops) ax hints wfuel nfuel Hgw Wax s1
                (2 * site) _ (Wt true)) as Wo1.
  pose proof (transfer_stmt_g_wf (ts_guard_ops ops) ax hints wfuel nfuel Hgw Wax s2
                (2 * site + 1) _ (Wt false)) as Wo2.
  destruct b.
  - apply out_join_sound_l; [exact Wo1 | exact Wo2 | exact Go].
  - apply out_join_sound_r; [exact Wo1 | exact Wo2 | exact Go].
Qed.

(** Sequence composition on [gamma_out]. *)
Theorem transfer_Ssequence_sound :
  forall ops ax hints wfuel nfuel site s1 s2 st,
    wf_actx ax -> wf_state ax st ->
    (forall out c,
       gamma_out ax
         (transfer_stmt ops ax hints wfuel nfuel (2 * site + 1) s2
            (ao_normal (transfer_stmt ops ax hints wfuel nfuel (2 * site) s1 st)))
         out c ->
       gamma_out ax (transfer_stmt ops ax hints wfuel nfuel site (Ssequence s1 s2) st)
         out c) /\
    (forall out c,
       out <> Out_normal ->
       gamma_out ax (transfer_stmt ops ax hints wfuel nfuel (2 * site) s1 st) out c ->
       gamma_out ax (transfer_stmt ops ax hints wfuel nfuel site (Ssequence s1 s2) st)
         out c).
Proof.
  intros ops ax hints wfuel nfuel site s1 s2 st Wax Wst.
  pose proof (transfer_stmt_wf ops ax hints wfuel nfuel (2 * site) s1 st Wax Wst) as Wo1.
  pose proof (transfer_stmt_wf ops ax hints wfuel nfuel (2 * site + 1) s2 _ Wax
                (proj1 Wo1)) as Wo2.
  unfold transfer_stmt in *. cbn [transfer_stmt_g]. split.
  - intros out c Go. apply ts_seq_sound_1; assumption.
  - intros out c Hn Go. apply ts_seq_sound_2; assumption.
Qed.

(** Loop unfolding.  [inv] is the loop-head invariant computed by
    [fixpoint_loop]: it is well-formed, contains the entry states, is
    stable under one concrete iteration ([s1] ends normally or by
    [continue], then [s2] ends normally), and the exits of [s1] and [s2]
    from [inv] are covered by the outcome of the loop. *)
Theorem transfer_Sloop_unfold :
  forall ops ax hints wfuel nfuel site s1 s2 tm mem al,
    wf_actx ax -> wf_state ax (ASState tm mem al) ->
    let T1 := transfer_stmt ops ax hints wfuel nfuel (2 * site) s1 in
    let T2 := transfer_stmt ops ax hints wfuel nfuel (2 * site + 1) s2 in
    let inv := ts_loop_inv ax hints wfuel nfuel T1 T2 (ASState tm mem al) in
    let mid := st_join ax (ao_normal (T1 inv)) (ao_continue (T1 inv)) in
    let o := transfer_stmt ops ax hints wfuel nfuel site (Sloop s1 s2)
               (ASState tm mem al) in
    wf_state ax inv /\ wf_state ax mid /\
    (forall c, gamma_state ax (ASState tm mem al) c -> gamma_state ax inv c) /\
    (forall out1 c, out_normal_or_continue out1 ->
                    gamma_out ax (T1 inv) out1 c -> gamma_state ax mid c) /\
    (forall c, gamma_out ax (T2 mid) Out_normal c -> gamma_state ax inv c) /\
    (forall out1 out c, out_break_or_return out1 out ->
                        gamma_out ax (T1 inv) out1 c -> gamma_out ax o out c) /\
    (forall out2 out c, out_break_or_return out2 out ->
                        gamma_out ax (T2 mid) out2 c -> gamma_out ax o out c).
Proof.
  intros ops ax hints wfuel nfuel site s1 s2 tm mem al Wax Wst T1 T2 inv mid o.
  assert (H1 : forall x, wf_state ax x -> wf_out ax (T1 x))
    by (intros x Wx; apply transfer_stmt_wf; assumption).
  assert (H2 : forall x, wf_state ax x -> wf_out ax (T2 x))
    by (intros x Wx; apply transfer_stmt_wf; assumption).
  destruct (ts_loop_inv_props ax hints wfuel nfuel T1 T2 _ H1 H2 Wst)
    as (Winv & Hinit & Hclosed).
  fold inv in Winv, Hinit, Hclosed.
  pose proof (H1 inv Winv) as (A1 & A2 & A3 & A4 & A5).
  assert (Wmid : wf_state ax mid) by (apply st_join_wf; assumption).
  pose proof (H2 mid Wmid) as (B1 & B2 & B3 & B4 & B5).
  assert (Ho : o = ts_loop_exit ax T1 T2 inv) by reflexivity.
  split; [exact Winv |]. split; [exact Wmid |]. split; [exact Hinit |].
  split; [| split; [| split]].
  - intros out1 c Hnc Go. unfold gamma_out in Go.
    inversion Hnc; subst; cbn [out_channel] in Go;
      [apply st_join_sound_l | apply st_join_sound_r]; assumption.
  - intros c Go. apply Hclosed. exact Go.
  - intros out1 out c Hbr Go. rewrite Ho. unfold gamma_out, ts_loop_exit in *.
    inversion Hbr; subst; cbn [out_channel ao_normal ao_return] in *;
      apply st_join_sound_l; assumption.
  - intros out2 out c Hbr Go. rewrite Ho. unfold gamma_out, ts_loop_exit in *.
    fold (ts_loop_mid ax T1 inv) in *.
    inversion Hbr; subst; cbn [out_channel ao_normal ao_return] in *;
      apply st_join_sound_r; assumption.
Qed.
