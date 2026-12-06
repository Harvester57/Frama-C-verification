From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice IvalArith.
From CvalueVerified Require CvalTypes.
From GaugesVerified Require Import GaugesTypes GaugesBounds.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Loop lifecycle and lattice of Gauges_core, mirroring module [G] of        *)
(** Frama-C 34.0~beta [gauges_domain.ml]: [enter_loop], [inc], [leave_loop],  *)
(** [remove_coeffs], [restrict], [join_consecutive_lambda],                   *)
(** [join_same_lambda], [join_iterations], [join], [is_included], [widen],    *)
(** [narrow], [kill_base].                                                    *)
(**                                                                           *)
(** One upstream behaviour is NOT sound for the frozen concretization: the    *)
(** "one more iteration in s1" branch of [join_iterations] returns its two    *)
(** value maps swapped.  The faithful functions are kept under the names      *)
(** [join_iterations_upstream], [g_join_upstream], [g_widen_upstream]; the    *)
(** main names put the maps back in order and are proved sound.  Section 9    *)
(** holds the machine-checked counterexample.                                 *)
(** ========================================================================= *)

Definition gloops : Type := list (loop_id * iter_info).

Definition wf_loops (l : gloops) : Prop :=
  Forall (fun sl => wf_iter_info (snd sl)) l.

Lemma wf_loops_cons_inv : forall sl l,
  wf_loops (sl :: l) -> wf_iter_info (snd sl) /\ wf_loops l.
Proof.
  intros sl l W. inversion W; subst. split; assumption.
Qed.

Lemma wf_loops_cons : forall sl l,
  wf_iter_info (snd sl) -> wf_loops l -> wf_loops (sl :: l).
Proof.
  intros sl l W1 W2. constructor; assumption.
Qed.

Lemma am_wf_nil : forall (A : Type) (P : A -> Prop), am_wf P [].
Proof.
  intros A P b v H. discriminate H.
Qed.

Lemma coeffs_of_cons : forall b sl q,
  coeffs_of b (sl :: q) = coeff_of b (snd sl) :: coeffs_of b q.
Proof.
  reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 1. Definitions: loop lifecycle                                            *)
(** ------------------------------------------------------------------------- *)

(** [enter_loop]. *)
Definition g_enter_loop (l : loop_id) (s : gstate) : gstate :=
  mk_gs (gs_mv s) ((l, PreciseIteration 0) :: gs_loops s).

(** [inc]: back at the head of the innermost loop.  [None] when there is no
    enclosing loop (upstream: [assert false]). *)
Definition g_inc (s : gstate) : option gstate :=
  match gs_loops s with
  | [] => None
  | (id, PreciseIteration n) :: q =>
      Some (mk_gs (gs_mv s) ((id, PreciseIteration (n + 1)) :: q))
  | (id, MultipleIterations nb coeffs) :: q =>
      Some (mk_gs (mv_minus_mc (gs_mv s) coeffs)
                  ((id, MultipleIterations (gb_succ nb) coeffs) :: q))
  end.

(** [leave_loop].  [None] when there is no enclosing loop or when the
    innermost loop is not [l] (upstream: two [assert]s).  Upstream's
    [Cvalue.V.add_untyped v (inject_ival ...)] is [gv_shift]: the right
    operand is an integer, so the base of [v] is kept. *)
Definition g_leave_loop (l : loop_id) (s : gstate) : option gstate :=
  match gs_loops s with
  | [] => None
  | (id, ii) :: q =>
      if Z.eqb l id then
        match ii with
        | PreciseIteration _ => Some (mk_gs (gs_mv s) q)
        | MultipleIterations nb coeffs =>
            Some (mk_gs (mv_forget nb (gs_mv s) coeffs) q)
        end
      else None
  end.

(** [kill_base] on a list of bases. *)
Definition g_kill_bases (bs : list base_id) (s : gstate) : gstate :=
  fold_left (fun acc b => g_kill_base b acc) bs s.

(** ------------------------------------------------------------------------- *)
(** 2. Definitions: join                                                      *)
(** ------------------------------------------------------------------------- *)

(** [remove_coeffs coeffs l ct]: apply [mv_minus_mc] [l] times.  Upstream
    counts down a native [int]; the count is a [Z] here. *)
Fixpoint remove_coeffs_nat (coeffs : amap gbounds) (n : nat) (ct : amap gval) : amap gval :=
  match n with
  | O => ct
  | S n' => remove_coeffs_nat coeffs n' (mv_minus_mc ct coeffs)
  end.

Definition remove_coeffs (coeffs : amap gbounds) (l : Z) (ct : amap gval) : amap gval :=
  remove_coeffs_nat coeffs (Z.to_nat l) ct.

(** [restrict]: drop the coefficients of the bases without a value. *)
Definition restrict_ii (mv : amap gval) (ii : iter_info) : iter_info :=
  match ii with
  | PreciseIteration n => PreciseIteration n
  | MultipleIterations nb coeffs => MultipleIterations nb (mc_restrict mv coeffs)
  end.

Definition restrict (mv : amap gval) (l : gloops) : gloops :=
  map (fun sl => (fst sl, restrict_ii mv (snd sl))) l.

(** [join_consecutive_lambda l ct1 ct2]: [ct1] has seen [l] iterations and
    [ct2] has seen [l + 1]. *)
Definition join_consecutive_lambda (l : Z) (ct1 ct2 : amap gval)
  : amap gbounds * amap gval * amap gval :=
  let coeffs := delta_mv ct1 ct2 in
  (coeffs, remove_coeffs coeffs l ct1, remove_coeffs coeffs (l + 1) ct2).

(** [join_same_lambda]. *)
Definition join_same_lambda : amap gval -> amap gval -> amap gval := mv_join_same.

(** One level of [join_iterations], after the recursive call on the outer
    loops has produced [ct1], [ct2] and [joined_iter].

    With [upstream = true] this is the source, including two oddities:
    - "One more iteration in s1" binds
      [let coeffs, ct1, ct2 = join_consecutive_lambda n2 ct2 ct1], so the map
      derived from [ct2] becomes [ct1] and conversely.  This is harmless at
      the innermost level ([join_same_lambda] is symmetric) and unsound when
      an inner level then treats its two sides differently (Section 9).
      With [upstream = false] the two maps are put back in order.
    - On two [PreciseIteration]s the [joined_iter] of the outer loops is
      shadowed and lost; on two [MultipleIterations] it is propagated.  This
      only steers a heuristic of [widen] and is mirrored as is. *)
Definition join_head (upstream : bool) (i1 i2 : iter_info) (ct1 ct2 : amap gval)
    (joined_iter : bool) : amap gval * amap gval * iter_info * bool :=
  match i1, i2 with
  | MultipleIterations nb1 c1, MultipleIterations nb2 c2 =>
      (ct1, ct2, MultipleIterations (gb_join nb1 nb2) (mc_join c1 c2), joined_iter)
  | PreciseIteration n1, PreciseIteration n2 =>
      let nb := gb_inject_range n1 n2 in
      if Z.eqb (n1 - n2) 0 then (ct1, ct2, PreciseIteration n1, false)
      else if Z.eqb (n1 - n2) 1 then
        let r := join_consecutive_lambda n2 ct2 ct1 in
        if upstream
        then (snd (fst r), snd r, MultipleIterations nb (fst (fst r)), true)
        else (snd r, snd (fst r), MultipleIterations nb (fst (fst r)), true)
      else if Z.eqb (n1 - n2) (-1) then
        let r := join_consecutive_lambda n1 ct1 ct2 in
        (snd (fst r), snd r, MultipleIterations nb (fst (fst r)), true)
      else ([], [], MultipleIterations nb [], true)
  | PreciseIteration n1, MultipleIterations nb2 c2 =>
      (remove_coeffs c2 n1 ct1, ct2, MultipleIterations (gb_enlarge n1 nb2) c2, true)
  | MultipleIterations nb1 c1, PreciseIteration n2 =>
      (ct1, remove_coeffs c1 n2 ct2, MultipleIterations (gb_enlarge n2 nb1) c1, true)
  end.

(** [join_iterations].  [None] is upstream's [MessyJoin]: stacks of different
    depths or different loops at the same depth. *)
Fixpoint join_iterations_gen (upstream : bool) (ct1 : amap gval) (l1 : gloops)
    (ct2 : amap gval) (l2 : gloops) {struct l1}
  : option (amap gval * amap gval * gloops * bool) :=
  match l1, l2 with
  | [], [] => Some (ct1, ct2, [], false)
  | (id1, i1) :: q1, (id2, i2) :: q2 =>
      if Z.eqb id1 id2 then
        match join_iterations_gen upstream ct1 q1 ct2 q2 with
        | None => None
        | Some r =>
            let h := join_head upstream i1 i2 (fst (fst (fst r))) (snd (fst (fst r))) (snd r) in
            Some (fst (fst (fst h)), snd (fst (fst h)),
                  (id1, snd (fst h)) :: snd (fst r), snd h)
        end
      else None
  | _, _ => None
  end.

Definition join_iterations_upstream := join_iterations_gen true.
Definition join_iterations := join_iterations_gen false.

(** [join].  Upstream catches [MessyJoin] and returns [empty], which also
    forgets the loop stack; that state does not describe a concrete state
    inside a loop, so the model returns [None] and lets the caller decide. *)
Definition g_join_gen (upstream : bool) (s1 s2 : gstate) : option gstate :=
  match join_iterations_gen upstream (gs_mv s1) (gs_loops s1) (gs_mv s2) (gs_loops s2) with
  | None => None
  | Some r =>
      let ct := join_same_lambda (fst (fst (fst r))) (snd (fst (fst r))) in
      Some (mk_gs ct (restrict ct (snd (fst r))))
  end.

Definition g_join_upstream := g_join_gen true.
Definition g_join := g_join_gen false.

(** ------------------------------------------------------------------------- *)
(** 3. Definitions: inclusion, widening, narrowing                            *)
(** ------------------------------------------------------------------------- *)

(** [IterationInfo.is_included]. *)
Definition ii_is_included (i1 i2 : iter_info) : bool :=
  match i1, i2 with
  | PreciseIteration n1, PreciseIteration n2 => Z.eqb n1 n2
  | MultipleIterations nb1 c1, MultipleIterations nb2 c2 =>
      gb_is_included nb1 nb2 && mc_is_included c1 c2
  | _, _ => false
  end.

(** [List.for_all2] raises on lists of different lengths: [false] here. *)
Fixpoint loops_is_included (l1 l2 : gloops) : bool :=
  match l1, l2 with
  | [], [] => true
  | (_, i1) :: q1, (_, i2) :: q2 => ii_is_included i1 i2 && loops_is_included q1 q2
  | _, _ => false
  end.

Definition g_is_included (s1 s2 : gstate) : bool :=
  mv_is_included (gs_mv s1) (gs_mv s2) && loops_is_included (gs_loops s1) (gs_loops s2).

(** [IterationInfo.equal]. *)
Definition iter_info_eqb (i1 i2 : iter_info) : bool :=
  match i1, i2 with
  | PreciseIteration n1, PreciseIteration n2 => Z.eqb n1 n2
  | MultipleIterations nb1 c1, MultipleIterations nb2 c2 =>
      gb_equal nb1 nb2 && mc_equal c1 c2
  | _, _ => false
  end.

(** The counter of [MultipleIterations.widen]: a lower end widened to minus
    infinity is forced back to zero. *)
Definition nb_widen (widen_nb : bool) (nb1 nbj : gbounds) : gbounds :=
  if widen_nb then
    let w := gb_widen None nb1 nbj in
    match gb_lo w with
    | None => mk_gb (Some 0) (gb_hi w)
    | Some _ => w
    end
  else gb_join nb1 nbj.

(** One level of [widen_l].  The pair "multiple in [s1], precise in the join"
    is an [assert false] upstream (the join never goes back to a precise
    count); the model returns the joined information there. *)
Definition widen_ii (widen_nb : bool) (i1 ij : iter_info) : iter_info :=
  match i1, ij with
  | MultipleIterations nb1 c1, MultipleIterations nbj cj =>
      MultipleIterations (nb_widen widen_nb nb1 nbj) (mc_widen c1 cj)
  | _, _ => ij
  end.

(** [widen_l]: stops descending at the first level that the widening changes.
    Lists of different lengths are an [assert false] upstream; the model
    returns the rest of the joined list. *)
Fixpoint widen_l (stmt : loop_id) (in_state : bool) (l1 lj : gloops) : gloops :=
  match l1, lj with
  | (s1, i1) :: q1, (sj, ij) :: qj =>
      let i := widen_ii (Z.eqb stmt s1 || negb in_state) i1 ij in
      if iter_info_eqb i ij
      then (s1, i) :: widen_l stmt in_state q1 qj
      else (s1, i) :: qj
  | _, _ => lj
  end.

(** [widen].  Upstream does not catch [MessyJoin] here: [None].  [hints] are
    the widening hints handed to [Cvalue.V.widen]; upstream passes none. *)
Definition g_widen_gen (upstream : bool) (hints : list Z) (stmt : loop_id)
    (s1 s2 : gstate) : option gstate :=
  match join_iterations_gen upstream (gs_mv s1) (gs_loops s1) (gs_mv s2) (gs_loops s2) with
  | None => None
  | Some r =>
      let ct1 := fst (fst (fst r)) in
      let ct2 := snd (fst (fst r)) in
      let lj := snd (fst r) in
      let joined_iter := snd r in
      let ctj := join_same_lambda ct1 ct2 in
      let in_state := existsb (fun sl => Z.eqb stmt (fst sl)) lj in
      let ct := if joined_iter then ctj else mv_widen hints ct1 ctj in
      let l := if mv_equal ctj ct2 then widen_l stmt in_state (gs_loops s1) lj else lj in
      Some (mk_gs ct (restrict ct l))
  end.

Definition g_widen_upstream (stmt : loop_id) (s1 s2 : gstate) : option gstate :=
  g_widen_gen true [] stmt s1 s2.

Definition g_widen (stmt : loop_id) (s1 s2 : gstate) : option gstate :=
  g_widen_gen false [] stmt s1 s2.

(** [narrow x _y = `Value x]. *)
Definition g_narrow (s1 s2 : gstate) : gstate := s1.

(** ------------------------------------------------------------------------- *)
(** 4. A semantic preorder on (value map, loop stack) pairs                   *)
(** ------------------------------------------------------------------------- *)

(** [gs_le mv l mv' l']: with the same counters, every value tracked by
    [(mv', l')] is tracked by [(mv, l)], and each decomposition "constant
    part plus displacements" on the left can be rewritten as one on the
    right.  It does not mention the environment, so it can be lifted under
    an additional inner loop. *)
Definition gs_le (mv : amap gval) (l : gloops) (mv' : amap gval) (l' : gloops) : Prop :=
  forall lams,
    gamma_loops l lams ->
    gamma_loops l' lams /\
    forall b v',
      am_find b mv' = Some v' ->
      exists v,
        am_find b mv = Some v /\
        forall bb x ds,
          gamma_gv v (bb, x) -> disp_ok (coeffs_of b l) lams ds ->
          exists x' ds',
            gamma_gv v' (bb, x') /\
            disp_ok (coeffs_of b l') lams ds' /\
            x + sum_list ds = x' + sum_list ds'.

Theorem gs_le_sound : forall mv l mv' l' cs,
  gs_le mv l mv' l' ->
  gamma_gstate (mk_gs mv l) cs -> gamma_gstate (mk_gs mv' l') cs.
Proof.
  intros mv l mv' l' cs H [HL Hs]. cbn [gs_mv gs_loops] in *.
  destruct (H _ HL) as [HL' Hb]. split; cbn [gs_mv gs_loops]; [exact HL' |].
  intros b v' Hf. destruct (Hb b v' Hf) as [v [Ev Hv]].
  destruct (Hs b v Ev) as [x [ds [G [D S]]]]. cbn [g_ct g_coeffs] in *.
  destruct (Hv _ x ds G D) as [x' [ds' [G' [D' S']]]].
  exists x', ds'. cbn [g_ct g_coeffs]. split; [exact G' | split; [exact D' | lia]].
Qed.

Lemma gs_le_refl : forall mv l, gs_le mv l mv l.
Proof.
  intros mv l lams HL. split; [exact HL |].
  intros b v' Hf. exists v'. split; [exact Hf |].
  intros bb x ds G D. exists x, ds. split; [exact G | split; [exact D | reflexivity]].
Qed.

Lemma gs_le_trans : forall mv1 l1 mv2 l2 mv3 l3,
  gs_le mv1 l1 mv2 l2 -> gs_le mv2 l2 mv3 l3 -> gs_le mv1 l1 mv3 l3.
Proof.
  intros mv1 l1 mv2 l2 mv3 l3 H12 H23 lams HL.
  destruct (H12 _ HL) as [HL2 Hb2]. destruct (H23 _ HL2) as [HL3 Hb3].
  split; [exact HL3 |].
  intros b v3 Hf. destruct (Hb3 b v3 Hf) as [v2 [E2 Hv2]].
  destruct (Hb2 b v2 E2) as [v1 [E1 Hv1]]. exists v1. split; [exact E1 |].
  intros bb x ds G D.
  destruct (Hv1 bb x ds G D) as [x2 [ds2 [G2 [D2 S2]]]].
  destruct (Hv2 bb x2 ds2 G2 D2) as [x3 [ds3 [G3 [D3 S3]]]].
  exists x3, ds3. split; [exact G3 | split; [exact D3 | lia]].
Qed.

(** The same inner loop on both sides. *)
Lemma gs_le_tail : forall mv q mv' q' h,
  gs_le mv q mv' q' -> gs_le mv (h :: q) mv' (h :: q').
Proof.
  intros mv q mv' q' h H lams HL.
  apply gamma_loops_cons_inv in HL. destruct HL as [lam [lq [E [HG HQ]]]]. subst lams.
  destruct (H _ HQ) as [HQ' Hb].
  split; [apply gamma_loops_cons; assumption |].
  intros b v' Hf. destruct (Hb b v' Hf) as [v [Ev Hv]]. exists v. split; [exact Ev |].
  intros bb x ds G D. rewrite coeffs_of_cons in D.
  destruct ds as [| d dq]; cbn [disp_ok hd tl] in D; [contradiction |].
  destruct D as [A B].
  destruct (Hv bb x dq G B) as [x' [dq' [G' [D' S']]]].
  exists x', (d :: dq'). rewrite coeffs_of_cons. cbn [disp_ok hd tl].
  split; [exact G' | split; [split; assumption |]].
  rewrite !sum_list_cons. lia.
Qed.

(** A change of the innermost loop and of the values, same outer loops. *)
Lemma gs_le_head : forall mv mv' id ii id' ii' q,
  (forall lam, gamma_lam ii lam -> gamma_lam ii' lam) ->
  (forall b v',
     am_find b mv' = Some v' ->
     exists v,
       am_find b mv = Some v /\
       forall lam bb x d,
         gamma_lam ii lam -> gamma_gv v (bb, x) -> in_scaled lam (coeff_of b ii) d ->
         exists x' d',
           gamma_gv v' (bb, x') /\ in_scaled lam (coeff_of b ii') d' /\ x + d = x' + d') ->
  gs_le mv ((id, ii) :: q) mv' ((id', ii') :: q).
Proof.
  intros mv mv' id ii id' ii' q Hlam Hb lams HL.
  apply gamma_loops_cons_inv in HL. destruct HL as [lam [lq [E [HG HQ]]]]. subst lams.
  cbn [snd] in HG.
  split; [apply gamma_loops_cons; [exact (Hlam _ HG) | exact HQ] |].
  intros b v' Hf. destruct (Hb b v' Hf) as [v [Ev Hv]]. exists v. split; [exact Ev |].
  intros bb x ds G D. rewrite coeffs_of_cons in D.
  destruct ds as [| d dq]; cbn [disp_ok hd tl snd] in D; [contradiction |].
  destruct D as [A B].
  destruct (Hv lam bb x d HG G A) as [x' [d' [G' [A' S']]]].
  exists x', (d' :: dq). rewrite coeffs_of_cons. cbn [disp_ok hd tl snd].
  split; [exact G' | split; [split; assumption |]].
  rewrite !sum_list_cons. lia.
Qed.

(** Larger values, same loops. *)
Lemma gs_le_mv : forall mv mv' l,
  (forall b v',
     am_find b mv' = Some v' ->
     exists v, am_find b mv = Some v /\ forall c, gamma_gv v c -> gamma_gv v' c) ->
  gs_le mv l mv' l.
Proof.
  intros mv mv' l H lams HL. split; [exact HL |].
  intros b v' Hf. destruct (H b v' Hf) as [v [Ev Hv]]. exists v. split; [exact Ev |].
  intros bb x ds G D. exists x, ds.
  split; [apply Hv; exact G | split; [exact D | reflexivity]].
Qed.

(** Larger loop information, for the bases tracked by [mv]. *)
Definition ii_le_on (mv : amap gval) (ii ii' : iter_info) : Prop :=
  (forall lam, gamma_lam ii lam -> gamma_lam ii' lam) /\
  (forall b v lam d,
     am_find b mv = Some v -> 0 <= lam ->
     in_scaled lam (coeff_of b ii) d -> in_scaled lam (coeff_of b ii') d).

Definition loops_le_on (mv : amap gval) (l l' : gloops) : Prop :=
  Forall2 (fun sl sl' => ii_le_on mv (snd sl) (snd sl')) l l'.

Lemma ii_le_on_refl : forall mv ii, ii_le_on mv ii ii.
Proof.
  intros mv ii. split; auto.
Qed.

Lemma loops_le_on_refl : forall mv l, loops_le_on mv l l.
Proof.
  intros mv l. induction l as [| sl q IH]; constructor; [apply ii_le_on_refl | exact IH].
Qed.

Lemma gs_le_head_ii : forall mv id ii id' ii' q,
  ii_le_on mv ii ii' -> gs_le mv ((id, ii) :: q) mv ((id', ii') :: q).
Proof.
  intros mv id ii id' ii' q [Hlam Hc]. apply gs_le_head; [exact Hlam |].
  intros b v' Hf. exists v'. split; [exact Hf |].
  intros lam bb x d [H0 _] G A. exists x, d.
  split; [exact G | split; [| reflexivity]].
  exact (Hc b v' lam d Hf H0 A).
Qed.

Lemma gs_le_loops : forall mv l l', loops_le_on mv l l' -> gs_le mv l mv l'.
Proof.
  intros mv l l' H. induction H as [| [id ii] [id' ii'] l l' Hii _ IH].
  - apply gs_le_refl.
  - eapply gs_le_trans; [apply gs_le_tail; exact IH |].
    apply gs_le_head_ii. exact Hii.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Loop lifecycle: soundness                                              *)
(** ------------------------------------------------------------------------- *)

Theorem g_enter_loop_wf : forall l s, wf_gstate s -> wf_gstate (g_enter_loop l s).
Proof.
  intros l s [Wm Wl]. split; cbn [g_enter_loop gs_mv gs_loops]; [exact Wm |].
  constructor; [cbn [snd wf_iter_info]; lia | exact Wl].
Qed.

Theorem g_enter_loop_sound : forall l s env lams,
  gamma_gstate s (mk_gcs env lams) ->
  gamma_gstate (g_enter_loop l s) (mk_gcs env (0 :: lams)).
Proof.
  intros l s env lams [HL Hs].
  split; cbn [g_enter_loop gs_mv gs_loops gc_env gc_lams] in *.
  - apply gamma_loops_cons; [| exact HL].
    cbn [snd]. split; [lia | apply gb_singleton_sound].
  - intros b v Hf. destruct (Hs b v Hf) as [x [ds [G [D S]]]].
    cbn [g_ct g_coeffs] in *.
    exists x, (0 :: ds). cbn [g_ct g_coeffs]. rewrite coeffs_of_cons.
    cbn [disp_ok hd tl snd coeff_of].
    split; [exact G | split; [split; [apply in_scaled_zero | exact D] |]].
    rewrite sum_list_cons. lia.
Qed.

(** The innermost loop and its counter change. *)
Lemma gamma_head_change : forall mv mv' id ii id' ii' q env lam lam' lams,
  gamma_gstate (mk_gs mv ((id, ii) :: q)) (mk_gcs env (lam :: lams)) ->
  (gamma_lam ii lam -> gamma_lam ii' lam') ->
  (gamma_lam ii lam ->
   forall b v',
     am_find b mv' = Some v' ->
     exists v,
       am_find b mv = Some v /\
       forall bb x d,
         gamma_gv v (bb, x) -> in_scaled lam (coeff_of b ii) d ->
         exists x' d',
           gamma_gv v' (bb, x') /\ in_scaled lam' (coeff_of b ii') d' /\ x + d = x' + d') ->
  gamma_gstate (mk_gs mv' ((id', ii') :: q)) (mk_gcs env (lam' :: lams)).
Proof.
  intros mv mv' id ii id' ii' q env lam lam' lams [HL Hs] Hlam Hb.
  cbn [gs_mv gs_loops gc_env gc_lams] in *.
  apply gamma_loops_cons_inv in HL. destruct HL as [lam0 [lq [E [HG HQ]]]].
  injection E as E1 E2. subst lam0 lq. cbn [snd] in HG.
  split; cbn [gs_mv gs_loops gc_env gc_lams].
  - apply gamma_loops_cons; [exact (Hlam HG) | exact HQ].
  - intros b v' Hf. destruct (Hb HG b v' Hf) as [v [Ev Hv]].
    destruct (Hs b v Ev) as [x [ds [G [D S]]]]. cbn [g_ct g_coeffs] in *.
    rewrite coeffs_of_cons in D.
    destruct ds as [| d dq]; cbn [disp_ok hd tl snd] in D; [contradiction |].
    destruct D as [A B].
    destruct (Hv _ x d G A) as [x' [d' [G' [A' S']]]].
    exists x', (d' :: dq). cbn [g_ct g_coeffs]. rewrite coeffs_of_cons.
    cbn [disp_ok hd tl snd].
    split; [exact G' | split; [split; assumption |]].
    rewrite sum_list_cons in *. lia.
Qed.

(** The innermost loop disappears: its displacement joins the constant. *)
Lemma gamma_head_drop : forall mv mv' id ii q env lam lams,
  gamma_gstate (mk_gs mv ((id, ii) :: q)) (mk_gcs env (lam :: lams)) ->
  (gamma_lam ii lam ->
   forall b v',
     am_find b mv' = Some v' ->
     exists v,
       am_find b mv = Some v /\
       forall bb x d,
         gamma_gv v (bb, x) -> in_scaled lam (coeff_of b ii) d ->
         gamma_gv v' (bb, x + d)) ->
  gamma_gstate (mk_gs mv' q) (mk_gcs env lams).
Proof.
  intros mv mv' id ii q env lam lams [HL Hs] Hb.
  cbn [gs_mv gs_loops gc_env gc_lams] in *.
  apply gamma_loops_cons_inv in HL. destruct HL as [lam0 [lq [E [HG HQ]]]].
  injection E as E1 E2. subst lam0 lq. cbn [snd] in HG.
  split; cbn [gs_mv gs_loops gc_env gc_lams]; [exact HQ |].
  intros b v' Hf. destruct (Hb HG b v' Hf) as [v [Ev Hv]].
  destruct (Hs b v Ev) as [x [ds [G [D S]]]]. cbn [g_ct g_coeffs] in *.
  rewrite coeffs_of_cons in D.
  destruct ds as [| d dq]; cbn [disp_ok hd tl snd] in D; [contradiction |].
  destruct D as [A B].
  exists (x + d), dq. cbn [g_ct g_coeffs].
  split; [exact (Hv _ x d G A) | split; [exact B |]].
  rewrite sum_list_cons in S. lia.
Qed.

Theorem g_inc_wf : forall s s', wf_gstate s -> g_inc s = Some s' -> wf_gstate s'.
Proof.
  intros [mv l] s' [Wm Wl] H. unfold g_inc in H. cbn [gs_mv gs_loops] in *.
  destruct l as [| [id [n | nb cs]] q]; [discriminate | |];
    inversion H; subst s'; clear H;
    apply wf_loops_cons_inv in Wl; destruct Wl as [Wi Wq]; cbn [snd] in Wi.
  - split; cbn [gs_mv gs_loops]; [exact Wm |].
    apply wf_loops_cons; [cbn [snd wf_iter_info] in *; lia | exact Wq].
  - destruct Wi as [Wn Wc]. split; cbn [gs_mv gs_loops].
    + apply mv_minus_mc_wf. exact Wm.
    + apply wf_loops_cons; [| exact Wq]. cbn [snd wf_iter_info].
      split; [apply gb_succ_wf_nb; exact Wn | exact Wc].
Qed.

Theorem g_inc_sound : forall s s' env lam lams,
  wf_gstate s -> g_inc s = Some s' ->
  gamma_gstate s (mk_gcs env (lam :: lams)) ->
  gamma_gstate s' (mk_gcs env ((lam + 1) :: lams)).
Proof.
  intros [mv l] s' env lam lams [Wm Wl] H G. unfold g_inc in H.
  cbn [gs_mv gs_loops] in *.
  destruct l as [| [id [n | nb cs]] q]; [discriminate | |];
    inversion H; subst s'; clear H;
    apply wf_loops_cons_inv in Wl; destruct Wl as [Wi Wq]; cbn [snd] in Wi.
  - eapply gamma_head_change; [exact G | |].
    + intros [H0 Hn]. cbn [nb_of] in *. apply gb_singleton_inv in Hn. subst lam.
      split; [lia | apply gb_singleton_sound].
    + intros _ b v' Hf. exists v'. split; [exact Hf |].
      intros bb x d Gv A. cbn [coeff_of] in *.
      apply in_scaled_zero_inv in A. subst d.
      exists x, 0. split; [exact Gv | split; [apply in_scaled_zero | reflexivity]].
  - destruct Wi as [Wn Wc]. eapply gamma_head_change; [exact G | |].
    + intros [H0 Hn]. cbn [nb_of] in *.
      split; [lia | apply gb_succ_sound; exact Hn].
    + intros [H0 _] b v' Hf. rewrite am_find_mv_minus_mc in Hf.
      destruct (am_find b mv) as [v|] eqn:Ev; [| discriminate].
      cbn [option_map] in Hf. injection Hf as Hf. subst v'.
      exists v. split; [reflexivity |].
      intros bb x d Gv A.
      exact (gv_minus1_step cs b v bb x lam d Wc H0 Gv A).
Qed.

Theorem g_leave_loop_wf : forall l s s',
  wf_gstate s -> g_leave_loop l s = Some s' -> wf_gstate s'.
Proof.
  intros l0 [mv l] s' [Wm Wl] H. unfold g_leave_loop in H. cbn [gs_mv gs_loops] in *.
  destruct l as [| [id ii] q]; [discriminate |].
  destruct (Z.eqb l0 id); [| discriminate].
  apply wf_loops_cons_inv in Wl. destruct Wl as [Wi Wq]. cbn [snd] in Wi.
  destruct ii as [n | nb cs]; inversion H; subst s'; clear H.
  - split; assumption.
  - destruct Wi as [[Wn _] Wc]. split; cbn [gs_mv gs_loops]; [| exact Wq].
    apply mv_forget_wf; assumption.
Qed.

Theorem g_leave_loop_sound : forall l s s' env lam lams,
  wf_gstate s -> g_leave_loop l s = Some s' ->
  gamma_gstate s (mk_gcs env (lam :: lams)) ->
  gamma_gstate s' (mk_gcs env lams).
Proof.
  intros l0 [mv l] s' env lam lams [Wm Wl] H G. unfold g_leave_loop in H.
  cbn [gs_mv gs_loops] in *.
  destruct l as [| [id ii] q]; [discriminate |].
  destruct (Z.eqb l0 id); [| discriminate].
  apply wf_loops_cons_inv in Wl. destruct Wl as [Wi Wq]. cbn [snd] in Wi.
  destruct ii as [n | nb cs]; inversion H; subst s'; clear H.
  - eapply gamma_head_drop; [exact G |].
    intros _ b v' Hf. exists v'. split; [exact Hf |].
    intros bb x d Gv A. cbn [coeff_of] in A.
    apply in_scaled_zero_inv in A. subst d. rewrite Z.add_0_r. exact Gv.
  - destruct Wi as [[Wn _] Wc]. eapply gamma_head_drop; [exact G |].
    intros [H0 Hn] b v' Hf. cbn [nb_of] in Hn. rewrite am_find_mv_forget in Hf.
    destruct (am_find b mv) as [v|] eqn:Ev; [| discriminate].
    cbn [option_map] in Hf. injection Hf as Hf. subst v'.
    exists v. split; [reflexivity |].
    intros bb x d Gv A.
    exact (gv_forget1_sound nb cs b v bb x lam d Wn Wc (Wm _ _ Ev) H0 Hn Gv A).
Qed.

Theorem g_kill_bases_wf : forall bs s, wf_gstate s -> wf_gstate (g_kill_bases bs s).
Proof.
  induction bs as [| b q IH]; intros s W; cbn [g_kill_bases fold_left]; [exact W |].
  apply IH. apply g_kill_base_wf. exact W.
Qed.

(** The environment may change arbitrarily on the killed bases. *)
Theorem g_kill_bases_sound : forall bs s env env' lams,
  gamma_gstate s (mk_gcs env lams) ->
  (forall b, ~ In b bs -> env' b = env b) ->
  gamma_gstate (g_kill_bases bs s) (mk_gcs env' lams).
Proof.
  induction bs as [| b q IH]; intros s env env' lams G Henv;
    cbn [g_kill_bases fold_left].
  - destruct G as [HL Hs]. split; [exact HL |].
    intros b v Hf. cbn [gc_env gc_lams] in *.
    rewrite (Henv b (fun F => F)). apply Hs. exact Hf.
  - apply IH with (env := env_set env b (env' b)).
    + exact (g_kill_base_sound b s (mk_gcs env lams) (env' b) G).
    + intros b0 Hn. unfold env_set.
      destruct (Z.eqb_spec b0 b) as [E | E]; [subst b0; reflexivity |].
      apply Henv. intros [F | F]; [congruence | contradiction].
Qed.

(** ------------------------------------------------------------------------- *)
(** 6. Join: soundness                                                        *)
(** ------------------------------------------------------------------------- *)

Fixpoint gv_minus_n (mc : amap gbounds) (b : base_id) (n : nat) (v : gval) : gval :=
  match n with
  | O => v
  | S n' => gv_minus_n mc b n' (gv_minus1 mc b v)
  end.

Lemma am_find_remove_coeffs_nat : forall coeffs n ct b,
  am_find b (remove_coeffs_nat coeffs n ct) =
  option_map (gv_minus_n coeffs b n) (am_find b ct).
Proof.
  intros coeffs n. induction n as [| n IH]; intros ct b;
    cbn [remove_coeffs_nat gv_minus_n].
  - destruct (am_find b ct); reflexivity.
  - rewrite IH, am_find_mv_minus_mc. destruct (am_find b ct); reflexivity.
Qed.

Lemma gv_minus_n_wf : forall mc b n v, wf_gv v -> wf_gv (gv_minus_n mc b n v).
Proof.
  intros mc b n. induction n as [| n IH]; intros v W; cbn [gv_minus_n]; [exact W |].
  apply IH. apply gv_minus1_wf. exact W.
Qed.

Theorem remove_coeffs_wf : forall coeffs l ct,
  am_wf wf_gv ct -> am_wf wf_gv (remove_coeffs coeffs l ct).
Proof.
  intros coeffs l ct W b v H. unfold remove_coeffs in H.
  rewrite am_find_remove_coeffs_nat in H.
  destruct (am_find b ct) as [v0|] eqn:E; [| discriminate].
  inversion H. apply gv_minus_n_wf. exact (W _ _ E).
Qed.

(** [n] removals turn a displacement after [lam] iterations into one after
    [lam + n] iterations. *)
Lemma gv_minus_n_step : forall mc b n v bb x lam d,
  am_wf wf_gb mc -> 0 <= lam ->
  gamma_gv v (bb, x) -> in_scaled lam (mc_get b mc) d ->
  exists x' d',
    gamma_gv (gv_minus_n mc b n v) (bb, x') /\
    in_scaled (lam + Z.of_nat n) (mc_get b mc) d' /\
    x + d = x' + d'.
Proof.
  intros mc b n. induction n as [| n IH]; intros v bb x lam d W Hlam G A.
  - exists x, d. cbn [gv_minus_n].
    replace (lam + Z.of_nat 0) with lam by lia.
    split; [exact G | split; [exact A | reflexivity]].
  - destruct (gv_minus1_step mc b v bb x lam d W Hlam G A) as [x1 [d1 [G1 [A1 S1]]]].
    assert (Hlam1 : 0 <= lam + 1) by lia.
    destruct (IH _ bb x1 (lam + 1) d1 W Hlam1 G1 A1) as [x2 [d2 [G2 [A2 S2]]]].
    exists x2, d2. cbn [gv_minus_n].
    replace (lam + Z.of_nat (S n)) with (lam + 1 + Z.of_nat n) by lia.
    split; [exact G2 | split; [exact A2 | lia]].
Qed.

(** The heart of [join_iterations]: a loop known to have run exactly [n]
    times, with no slope, becomes a loop with slopes [cs] once [cs] has been
    removed [n] times from the constant parts.  This holds for ANY non-empty
    coefficients: the choice of [cs] only matters for precision. *)
Lemma gs_le_head_remove : forall mv cs n nb id id' q,
  am_wf wf_gb cs -> gamma_gb nb n ->
  gs_le mv ((id, PreciseIteration n) :: q)
        (remove_coeffs cs n mv) ((id', MultipleIterations nb cs) :: q).
Proof.
  intros mv cs n nb id id' q W Hnb. apply gs_le_head.
  - intros lam [H0 Hn]. cbn [nb_of] in *. apply gb_singleton_inv in Hn. subst lam.
    split; assumption.
  - intros b v' Hf. unfold remove_coeffs in Hf. rewrite am_find_remove_coeffs_nat in Hf.
    destruct (am_find b mv) as [v|] eqn:Ev; [| discriminate].
    cbn [option_map] in Hf. injection Hf as Hf. subst v'.
    exists v. split; [reflexivity |].
    intros lam bb x d [H0 Hn] G A. cbn [nb_of coeff_of] in Hn, A.
    apply gb_singleton_inv in Hn. subst lam.
    apply in_scaled_zero_inv in A. subst d.
    destruct (gv_minus_n_step cs b (Z.to_nat n) v bb x 0 0 W (Z.le_refl 0) G
                (in_scaled_0 _)) as [x' [d' [G' [A' S']]]].
    rewrite Z2Nat.id in A' by exact H0. rewrite Z.add_0_l in A'.
    exists x', d'. split; [exact G' | split; [exact A' | exact S']].
Qed.

Lemma gs_le_head_empty : forall mv id ii id' ii' q,
  (forall lam, gamma_lam ii lam -> gamma_lam ii' lam) ->
  gs_le mv ((id, ii) :: q) [] ((id', ii') :: q).
Proof.
  intros mv id ii id' ii' q Hlam. apply gs_le_head; [exact Hlam |].
  intros b v' Hf. discriminate Hf.
Qed.

Lemma gamma_lam_precise : forall n lam,
  gamma_lam (PreciseIteration n) lam -> lam = n /\ 0 <= n.
Proof.
  intros n lam [H0 Hn]. cbn [nb_of] in Hn. apply gb_singleton_inv in Hn.
  subst lam. split; [reflexivity | exact H0].
Qed.

(** Soundness of one level, for the repaired version. *)
Lemma join_head_sound : forall i1 i2 a b ji a' b' i ji' id1 id2 id q,
  wf_iter_info i1 -> wf_iter_info i2 ->
  join_head false i1 i2 a b ji = (a', b', i, ji') ->
  gs_le a ((id1, i1) :: q) a' ((id, i) :: q) /\
  gs_le b ((id2, i2) :: q) b' ((id, i) :: q).
Proof.
  intros i1 i2 a b ji a' b' i ji' id1 id2 id q W1 W2 H.
  destruct i1 as [n1 | nb1 c1]; destruct i2 as [n2 | nb2 c2]; cbn [join_head] in H.
  - (* precise, precise *)
    cbn [wf_iter_info] in W1, W2.
    destruct (Z.eqb_spec (n1 - n2) 0) as [E0 | E0].
    { inversion H; subst; clear H. assert (n2 = n1) by lia. subst n2.
      split; apply gs_le_head_ii; apply ii_le_on_refl. }
    destruct (Z.eqb_spec (n1 - n2) 1) as [E1 | E1].
    { unfold join_consecutive_lambda in H. cbn [fst snd] in H.
      inversion H; subst; clear H. assert (n1 = n2 + 1) by lia. subst n1.
      split; apply gs_le_head_remove;
        try apply delta_mv_wf;
        [apply gb_inject_range_sound_l | apply gb_inject_range_sound_r]. }
    destruct (Z.eqb_spec (n1 - n2) (-1)) as [E2 | E2].
    { unfold join_consecutive_lambda in H. cbn [fst snd] in H.
      inversion H; subst; clear H. assert (n2 = n1 + 1) by lia. subst n2.
      split; apply gs_le_head_remove;
        try apply delta_mv_wf;
        [apply gb_inject_range_sound_l | apply gb_inject_range_sound_r]. }
    inversion H; subst; clear H.
    split; apply gs_le_head_empty; intros lam Hl;
      apply gamma_lam_precise in Hl; destruct Hl as [El Hn]; subst lam;
      (split; [exact Hn |]); cbn [nb_of];
      [apply gb_inject_range_sound_l | apply gb_inject_range_sound_r].
  - (* precise, multiple *)
    inversion H; subst; clear H. destruct W2 as [Wn2 Wc2]. split.
    + apply gs_le_head_remove; [exact Wc2 | apply gb_enlarge_sound_i].
    + apply gs_le_head_ii. split.
      * intros lam [H0 Hn]. cbn [nb_of] in *.
        split; [exact H0 | apply gb_enlarge_sound; exact Hn].
      * intros b0 v lam d _ _ A. exact A.
  - (* multiple, precise *)
    inversion H; subst; clear H. destruct W1 as [Wn1 Wc1]. split.
    + apply gs_le_head_ii. split.
      * intros lam [H0 Hn]. cbn [nb_of] in *.
        split; [exact H0 | apply gb_enlarge_sound; exact Hn].
      * intros b0 v lam d _ _ A. exact A.
    + apply gs_le_head_remove; [exact Wc1 | apply gb_enlarge_sound_i].
  - (* multiple, multiple *)
    inversion H; subst; clear H. split; apply gs_le_head_ii; split.
    + intros lam [H0 Hn]. cbn [nb_of] in *.
      split; [exact H0 | apply gb_join_sound_l; exact Hn].
    + intros b0 v lam d _ H0 A. rewrite coeff_of_multiple in *.
      rewrite mc_get_join.
      eapply in_scaled_included; [exact H0 | apply gb_join_included_l | exact A].
    + intros lam [H0 Hn]. cbn [nb_of] in *.
      split; [exact H0 | apply gb_join_sound_r; exact Hn].
    + intros b0 v lam d _ H0 A. rewrite coeff_of_multiple in *.
      rewrite mc_get_join.
      eapply in_scaled_included; [exact H0 | apply gb_join_included_r | exact A].
Qed.

(** Well-formedness of one level, for both versions. *)
Lemma join_head_wf : forall up i1 i2 a b ji a' b' i ji',
  wf_iter_info i1 -> wf_iter_info i2 ->
  am_wf wf_gv a -> am_wf wf_gv b ->
  join_head up i1 i2 a b ji = (a', b', i, ji') ->
  wf_iter_info i /\ am_wf wf_gv a' /\ am_wf wf_gv b'.
Proof.
  intros up i1 i2 a b ji a' b' i ji' W1 W2 Wa Wb H.
  destruct i1 as [n1 | nb1 c1]; destruct i2 as [n2 | nb2 c2]; cbn [join_head] in H.
  - cbn [wf_iter_info] in W1, W2.
    destruct (Z.eqb (n1 - n2) 0).
    { inversion H; subst; clear H. split; [exact W1 | split; assumption]. }
    destruct (Z.eqb (n1 - n2) 1).
    { unfold join_consecutive_lambda in H. cbn [fst snd] in H.
      destruct up; inversion H; subst; clear H;
        (split; [split; [apply gb_inject_range_wf_nb; assumption | apply delta_mv_wf] |]);
        split; apply remove_coeffs_wf; assumption. }
    destruct (Z.eqb (n1 - n2) (-1)).
    { unfold join_consecutive_lambda in H. cbn [fst snd] in H.
      inversion H; subst; clear H.
      (split; [split; [apply gb_inject_range_wf_nb; assumption | apply delta_mv_wf] |]);
        split; apply remove_coeffs_wf; assumption. }
    inversion H; subst; clear H.
    split; [split; [apply gb_inject_range_wf_nb; assumption | apply am_wf_nil] |].
    split; apply am_wf_nil.
  - inversion H; subst; clear H. destruct W2 as [Wn2 Wc2]. cbn [wf_iter_info] in W1.
    split; [split; [apply gb_enlarge_wf_nb; assumption | exact Wc2] |].
    split; [apply remove_coeffs_wf; exact Wa | exact Wb].
  - inversion H; subst; clear H. destruct W1 as [Wn1 Wc1]. cbn [wf_iter_info] in W2.
    split; [split; [apply gb_enlarge_wf_nb; assumption | exact Wc1] |].
    split; [exact Wa | apply remove_coeffs_wf; exact Wb].
  - inversion H; subst; clear H. destruct W1 as [Wn1 Wc1]. destruct W2 as [Wn2 Wc2].
    split; [split; [apply gb_join_wf_nb; assumption | apply mc_join_wf; assumption] |].
    split; assumption.
Qed.

Lemma join_iterations_gen_sound : forall l1 l2 ct1 ct2 a b l ji,
  wf_loops l1 -> wf_loops l2 ->
  join_iterations_gen false ct1 l1 ct2 l2 = Some (a, b, l, ji) ->
  gs_le ct1 l1 a l /\ gs_le ct2 l2 b l.
Proof.
  induction l1 as [| [id1 i1] q1 IH]; intros l2 ct1 ct2 a b l ji W1 W2 H;
    destruct l2 as [| [id2 i2] q2]; cbn [join_iterations_gen] in H; try discriminate.
  - inversion H; subst. split; apply gs_le_refl.
  - destruct (Z.eqb id1 id2); [| discriminate].
    destruct (join_iterations_gen false ct1 q1 ct2 q2) as [[[[a0 b0] q] ji0]|] eqn:E;
      [| discriminate].
    cbn [fst snd] in H.
    destruct (join_head false i1 i2 a0 b0 ji0) as [[[a1 b1] i] ji1] eqn:Eh.
    cbn [fst snd] in H. inversion H; subst; clear H.
    apply wf_loops_cons_inv in W1. destruct W1 as [Wi1 Wq1].
    apply wf_loops_cons_inv in W2. destruct W2 as [Wi2 Wq2].
    cbn [snd] in Wi1, Wi2.
    destruct (IH _ _ _ _ _ _ _ Wq1 Wq2 E) as [L1 L2].
    destruct (join_head_sound _ _ _ _ _ _ _ _ _ id1 id2 id1 q Wi1 Wi2 Eh) as [M1 M2].
    split.
    + eapply gs_le_trans; [apply gs_le_tail; exact L1 | exact M1].
    + eapply gs_le_trans; [apply gs_le_tail; exact L2 | exact M2].
Qed.

Lemma join_iterations_gen_wf : forall up l1 l2 ct1 ct2 a b l ji,
  wf_loops l1 -> wf_loops l2 -> am_wf wf_gv ct1 -> am_wf wf_gv ct2 ->
  join_iterations_gen up ct1 l1 ct2 l2 = Some (a, b, l, ji) ->
  wf_loops l /\ am_wf wf_gv a /\ am_wf wf_gv b.
Proof.
  intros up.
  induction l1 as [| [id1 i1] q1 IH]; intros l2 ct1 ct2 a b l ji W1 W2 Wa Wb H;
    destruct l2 as [| [id2 i2] q2]; cbn [join_iterations_gen] in H; try discriminate.
  - inversion H; subst. split; [constructor | split; assumption].
  - destruct (Z.eqb id1 id2); [| discriminate].
    destruct (join_iterations_gen up ct1 q1 ct2 q2) as [[[[a0 b0] q] ji0]|] eqn:E;
      [| discriminate].
    cbn [fst snd] in H.
    destruct (join_head up i1 i2 a0 b0 ji0) as [[[a1 b1] i] ji1] eqn:Eh.
    cbn [fst snd] in H. inversion H; subst; clear H.
    apply wf_loops_cons_inv in W1. destruct W1 as [Wi1 Wq1].
    apply wf_loops_cons_inv in W2. destruct W2 as [Wi2 Wq2].
    cbn [snd] in Wi1, Wi2.
    destruct (IH _ _ _ _ _ _ _ Wq1 Wq2 Wa Wb E) as [Wq [Wa0 Wb0]].
    destruct (join_head_wf _ _ _ _ _ _ _ _ _ _ Wi1 Wi2 Wa0 Wb0 Eh) as [Wi [Wa1 Wb1]].
    split; [apply wf_loops_cons; assumption | split; assumption].
Qed.

Theorem join_iterations_sound : forall ct1 l1 ct2 l2 a b l ji,
  wf_loops l1 -> wf_loops l2 ->
  join_iterations ct1 l1 ct2 l2 = Some (a, b, l, ji) ->
  gs_le ct1 l1 a l /\ gs_le ct2 l2 b l.
Proof.
  intros ct1 l1 ct2 l2 a b l ji W1 W2 H.
  exact (join_iterations_gen_sound l1 l2 ct1 ct2 a b l ji W1 W2 H).
Qed.

(** [join_same_lambda] is above both of its arguments. *)
Lemma join_same_lambda_le_l : forall a b l,
  am_wf wf_gv a -> am_wf wf_gv b -> gs_le a l (join_same_lambda a b) l.
Proof.
  intros a b l Wa Wb. apply gs_le_mv. intros k v' Hf.
  unfold join_same_lambda in Hf. rewrite am_find_mv_join_same in Hf.
  destruct (am_find k a) as [v1|] eqn:E1; [| discriminate].
  destruct (am_find k b) as [v2|] eqn:E2; [| discriminate].
  exists v1. split; [reflexivity |]. intros c G.
  exact (gv_join_same_sound_l _ _ _ _ (Wa _ _ E1) (Wb _ _ E2) Hf G).
Qed.

Lemma join_same_lambda_le_r : forall a b l,
  am_wf wf_gv a -> am_wf wf_gv b -> gs_le b l (join_same_lambda a b) l.
Proof.
  intros a b l Wa Wb. apply gs_le_mv. intros k v' Hf.
  unfold join_same_lambda in Hf. rewrite am_find_mv_join_same in Hf.
  destruct (am_find k a) as [v1|] eqn:E1; [| discriminate].
  destruct (am_find k b) as [v2|] eqn:E2; [| discriminate].
  exists v2. split; [reflexivity |]. intros c G.
  exact (gv_join_same_sound_r _ _ _ _ (Wa _ _ E1) (Wb _ _ E2) Hf G).
Qed.

(** [restrict] only touches the bases without a value. *)
Lemma restrict_le : forall mv l, loops_le_on mv l (restrict mv l).
Proof.
  intros mv l. unfold restrict.
  induction l as [| [id ii] q IH]; cbn [map]; constructor; [| exact IH].
  cbn [fst snd]. destruct ii as [n | nb cs]; cbn [restrict_ii]; [apply ii_le_on_refl |].
  split; [auto |].
  intros b v lam d Hf _ A. rewrite coeff_of_multiple in *.
  rewrite (mc_get_restrict _ mv cs b v Hf). exact A.
Qed.

Lemma restrict_wf : forall mv l, wf_loops l -> wf_loops (restrict mv l).
Proof.
  intros mv l W. unfold restrict. apply wf_loops_map; [| exact W].
  intros [id [n | nb cs]] Wi; cbn [fst snd restrict_ii] in *; [exact Wi |].
  destruct Wi as [Wn Wc]. split; [exact Wn | apply mc_restrict_wf; exact Wc].
Qed.

Lemma g_join_le : forall s1 s2 s,
  wf_gstate s1 -> wf_gstate s2 -> g_join s1 s2 = Some s ->
  wf_gstate s /\
  gs_le (gs_mv s1) (gs_loops s1) (gs_mv s) (gs_loops s) /\
  gs_le (gs_mv s2) (gs_loops s2) (gs_mv s) (gs_loops s).
Proof.
  intros [mv1 l1] [mv2 l2] s [Wm1 Wl1] [Wm2 Wl2] H.
  unfold g_join, g_join_gen in H. cbn [gs_mv gs_loops] in *.
  destruct (join_iterations_gen false mv1 l1 mv2 l2) as [[[[a b] l] ji]|] eqn:E;
    [| discriminate].
  cbn [fst snd] in H. inversion H; subst s; clear H. cbn [gs_mv gs_loops].
  destruct (join_iterations_gen_wf _ _ _ _ _ _ _ _ _ Wl1 Wl2 Wm1 Wm2 E) as [Wl [Wa Wb]].
  destruct (join_iterations_gen_sound _ _ _ _ _ _ _ _ Wl1 Wl2 E) as [L1 L2].
  split; [split; cbn [gs_mv gs_loops];
          [apply mv_join_same_wf; assumption | apply restrict_wf; exact Wl] |].
  split.
  - eapply gs_le_trans; [exact L1 |].
    eapply gs_le_trans; [exact (join_same_lambda_le_l a b _ Wa Wb) |].
    apply gs_le_loops. apply restrict_le.
  - eapply gs_le_trans; [exact L2 |].
    eapply gs_le_trans; [exact (join_same_lambda_le_r a b _ Wa Wb) |].
    apply gs_le_loops. apply restrict_le.
Qed.

Theorem g_join_wf : forall s1 s2 s,
  wf_gstate s1 -> wf_gstate s2 -> g_join s1 s2 = Some s -> wf_gstate s.
Proof.
  intros s1 s2 s W1 W2 H. exact (proj1 (g_join_le s1 s2 s W1 W2 H)).
Qed.

Theorem g_join_sound_l : forall s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> g_join s1 s2 = Some s ->
  gamma_gstate s1 cs -> gamma_gstate s cs.
Proof.
  intros s1 s2 s cs W1 W2 H G.
  destruct (g_join_le s1 s2 s W1 W2 H) as [_ [L _]].
  destruct s1 as [mv1 l1]. destruct s as [mv l]. exact (gs_le_sound _ _ _ _ _ L G).
Qed.

Theorem g_join_sound_r : forall s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> g_join s1 s2 = Some s ->
  gamma_gstate s2 cs -> gamma_gstate s cs.
Proof.
  intros s1 s2 s cs W1 W2 H G.
  destruct (g_join_le s1 s2 s W1 W2 H) as [_ [_ L]].
  destruct s2 as [mv2 l2]. destruct s as [mv l]. exact (gs_le_sound _ _ _ _ _ L G).
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. Inclusion and narrowing: soundness                                     *)
(** ------------------------------------------------------------------------- *)

Lemma ii_is_included_le : forall mv i1 i2,
  ii_is_included i1 i2 = true -> ii_le_on mv i1 i2.
Proof.
  intros mv [n1 | nb1 c1] [n2 | nb2 c2] H; cbn [ii_is_included] in H; try discriminate.
  - apply Z.eqb_eq in H. subst n2. apply ii_le_on_refl.
  - apply andb_true_iff in H. destruct H as [Hn Hc]. split.
    + intros lam [H0 Hl]. cbn [nb_of] in *.
      split; [exact H0 | exact (gb_is_included_sound _ _ _ Hn Hl)].
    + intros b v lam d _ H0 A. rewrite coeff_of_multiple in *.
      eapply in_scaled_included; [exact H0 | apply mc_is_included_spec; exact Hc | exact A].
Qed.

Lemma loops_is_included_le : forall mv l1 l2,
  loops_is_included l1 l2 = true -> loops_le_on mv l1 l2.
Proof.
  intros mv. induction l1 as [| [id1 i1] q1 IH]; intros [| [id2 i2] q2] H;
    cbn [loops_is_included] in H; try discriminate.
  - constructor.
  - apply andb_true_iff in H. destruct H as [Hi Hq].
    constructor; [apply ii_is_included_le; exact Hi | apply IH; exact Hq].
Qed.

Theorem g_is_included_sound : forall s1 s2 cs,
  wf_gstate s1 -> wf_gstate s2 -> g_is_included s1 s2 = true ->
  gamma_gstate s1 cs -> gamma_gstate s2 cs.
Proof.
  intros [mv1 l1] [mv2 l2] cs [Wm1 _] [Wm2 _] H G.
  unfold g_is_included in H. cbn [gs_mv gs_loops] in *.
  apply andb_true_iff in H. destruct H as [Hm Hl].
  refine (gs_le_sound _ _ _ _ _ _ G).
  eapply gs_le_trans.
  - apply gs_le_mv with (mv' := mv2). intros b v2 Hf.
    destruct (mv_is_included_spec _ _ _ _ Hm Hf) as [v1 [E1 Hv]].
    exists v1. split; [exact E1 |]. intros c Gc.
    exact (gv_is_included_sound _ _ _ (Wm1 _ _ E1) (Wm2 _ _ Hf) Hv Gc).
  - apply gs_le_loops. apply loops_is_included_le. exact Hl.
Qed.

Theorem g_narrow_wf : forall s1 s2, wf_gstate s1 -> wf_gstate (g_narrow s1 s2).
Proof.
  intros s1 s2 W. exact W.
Qed.

Theorem g_narrow_sound : forall s1 s2 cs,
  gamma_gstate s1 cs -> gamma_gstate s2 cs -> gamma_gstate (g_narrow s1 s2) cs.
Proof.
  intros s1 s2 cs G1 _. exact G1.
Qed.

(** ------------------------------------------------------------------------- *)
(** 8. Widening: soundness                                                    *)
(** ------------------------------------------------------------------------- *)

Lemma nb_widen_sound_r : forall w nb1 nbj lam,
  0 <= lam -> gamma_gb nbj lam -> gamma_gb (nb_widen w nb1 nbj) lam.
Proof.
  intros w nb1 nbj lam H0 G. unfold nb_widen. destruct w.
  - pose proof (gb_widen_sound_r None nb1 nbj lam G) as [A B]. cbv zeta.
    destruct (gb_lo (gb_widen None nb1 nbj)) eqn:E.
    + split; [rewrite E; exact A | exact B].
    + split; [exact H0 | exact B].
  - apply gb_join_sound_r. exact G.
Qed.

Lemma nb_widen_sound_l : forall w nb1 nbj lam,
  0 <= lam -> gamma_gb nb1 lam -> gamma_gb (nb_widen w nb1 nbj) lam.
Proof.
  intros w nb1 nbj lam H0 G. unfold nb_widen. destruct w.
  - pose proof (gb_widen_sound_l None nb1 nbj lam G) as [A B]. cbv zeta.
    destruct (gb_lo (gb_widen None nb1 nbj)) eqn:E.
    + split; [rewrite E; exact A | exact B].
    + split; [exact H0 | exact B].
  - apply gb_join_sound_l. exact G.
Qed.

Lemma nb_widen_wf_nb : forall w nb1 nbj,
  wf_nb nb1 -> wf_nb nbj -> wf_nb (nb_widen w nb1 nbj).
Proof.
  intros w nb1 nbj W1 Wj. unfold nb_widen. destruct w; [| apply gb_join_wf_nb; assumption].
  cbv zeta.
  destruct nb1 as [[l1|] h1]; destruct nbj as [[l2|] h2];
    destruct W1 as [W1 P1]; destruct Wj as [Wj Pj]; cbn [gb_lo] in P1, Pj;
    try contradiction.
  unfold gb_widen, wf_nb, wf_gb in *. cbn [gb_lo gb_hi opt_z_eqb] in *.
  destruct (Z.eqb_spec l1 l2) as [El | El]; cbn [gb_lo gb_hi].
  - destruct (opt_z_eqb h1 h2); cbn [gb_lo gb_hi]; split; try exact I; try exact P1; exact W1.
  - destruct (opt_z_eqb h1 h2); cbn [gb_lo gb_hi]; split; try exact I; try lia.
    destruct h1 as [h|]; [lia | exact I].
Qed.

Lemma widen_ii_le : forall mv w i1 ij, ii_le_on mv ij (widen_ii w i1 ij).
Proof.
  intros mv w [n1 | nb1 c1] [nj | nbj cj]; cbn [widen_ii]; try apply ii_le_on_refl.
  split.
  - intros lam [H0 Hn]. cbn [nb_of] in *.
    split; [exact H0 | apply nb_widen_sound_r; assumption].
  - intros b v lam d _ H0 A. rewrite coeff_of_multiple in *. rewrite mc_get_widen.
    eapply in_scaled_included; [exact H0 | apply gb_widen_included_r | exact A].
Qed.

Lemma widen_ii_wf : forall w i1 ij,
  wf_iter_info i1 -> wf_iter_info ij -> wf_iter_info (widen_ii w i1 ij).
Proof.
  intros w [n1 | nb1 c1] [nj | nbj cj] W1 Wj; cbn [widen_ii]; try exact Wj.
  destruct W1 as [Wn1 Wc1]. destruct Wj as [Wnj Wcj].
  split; [apply nb_widen_wf_nb; assumption | apply mc_widen_wf; assumption].
Qed.

Lemma widen_l_le : forall mv stmt ins l1 lj,
  loops_le_on mv lj (widen_l stmt ins l1 lj).
Proof.
  intros mv stmt ins. induction l1 as [| [s1 i1] q1 IH]; intros [| [sj ij] qj];
    cbn [widen_l]; try apply loops_le_on_refl.
  cbv zeta.
  destruct (iter_info_eqb (widen_ii (Z.eqb stmt s1 || negb ins) i1 ij) ij);
    constructor; try apply widen_ii_le; [apply IH | apply loops_le_on_refl].
Qed.

Lemma widen_l_wf : forall stmt ins l1 lj,
  wf_loops l1 -> wf_loops lj -> wf_loops (widen_l stmt ins l1 lj).
Proof.
  intros stmt ins. induction l1 as [| [s1 i1] q1 IH]; intros [| [sj ij] qj] W1 Wj;
    cbn [widen_l]; try exact Wj.
  cbv zeta.
  apply wf_loops_cons_inv in W1. destruct W1 as [Wi1 Wq1].
  apply wf_loops_cons_inv in Wj. destruct Wj as [Wij Wqj].
  cbn [snd] in Wi1, Wij.
  destruct (iter_info_eqb (widen_ii (Z.eqb stmt s1 || negb ins) i1 ij) ij);
    apply wf_loops_cons; try (cbn [snd]; apply widen_ii_wf; assumption);
    [apply IH; assumption | exact Wqj].
Qed.

Lemma g_widen_gen_le : forall hints stmt s1 s2 s,
  wf_gstate s1 -> wf_gstate s2 -> g_widen_gen false hints stmt s1 s2 = Some s ->
  wf_gstate s /\
  gs_le (gs_mv s1) (gs_loops s1) (gs_mv s) (gs_loops s) /\
  gs_le (gs_mv s2) (gs_loops s2) (gs_mv s) (gs_loops s).
Proof.
  intros hints stmt [mv1 l1] [mv2 l2] s [Wm1 Wl1] [Wm2 Wl2] H.
  unfold g_widen_gen in H. cbn [gs_mv gs_loops] in *.
  destruct (join_iterations_gen false mv1 l1 mv2 l2) as [[[[a b] lj] ji]|] eqn:E;
    [| discriminate].
  cbn [fst snd] in H. cbv zeta in H.
  destruct (join_iterations_gen_wf _ _ _ _ _ _ _ _ _ Wl1 Wl2 Wm1 Wm2 E) as [Wlj [Wa Wb]].
  destruct (join_iterations_gen_sound _ _ _ _ _ _ _ _ Wl1 Wl2 E) as [L1 L2].
  pose proof (mv_join_same_wf a b Wa Wb) as Wj.
  set (ctj := join_same_lambda a b) in *.
  set (ct := if ji then ctj else mv_widen hints a ctj) in *.
  set (l := if mv_equal ctj b
            then widen_l stmt (existsb (fun sl => Z.eqb stmt (fst sl)) lj) l1 lj
            else lj) in *.
  inversion H; subst s; clear H. cbn [gs_mv gs_loops].
  assert (Wct : am_wf wf_gv ct).
  { unfold ct. destruct ji; [exact Wj | apply mv_widen_wf; assumption]. }
  assert (Wl : wf_loops l).
  { unfold l. destruct (mv_equal ctj b); [apply widen_l_wf; assumption | exact Wlj]. }
  assert (Lct : gs_le ctj lj ct lj).
  { unfold ct. destruct ji; [apply gs_le_refl |].
    apply gs_le_mv. intros k v' Hf. rewrite am_find_mv_widen in Hf.
    destruct (am_find k a) as [v1|] eqn:E1; [| discriminate].
    destruct (am_find k ctj) as [vj|] eqn:Ej; [| discriminate].
    exists vj. split; [reflexivity |]. intros c G.
    exact (gv_widen_sound_r _ _ _ _ _ (Wa _ _ E1) (Wj _ _ Ej) Hf G). }
  assert (Ll : gs_le ct lj ct l).
  { unfold l. destruct (mv_equal ctj b); [| apply gs_le_refl].
    apply gs_le_loops. apply widen_l_le. }
  assert (Lr : gs_le ct l ct (restrict ct l)).
  { apply gs_le_loops. apply restrict_le. }
  split; [split; cbn [gs_mv gs_loops]; [exact Wct | apply restrict_wf; exact Wl] |].
  split.
  - eapply gs_le_trans; [exact L1 |].
    eapply gs_le_trans; [exact (join_same_lambda_le_l a b _ Wa Wb) |].
    eapply gs_le_trans; [exact Lct |].
    eapply gs_le_trans; [exact Ll | exact Lr].
  - eapply gs_le_trans; [exact L2 |].
    eapply gs_le_trans; [exact (join_same_lambda_le_r a b _ Wa Wb) |].
    eapply gs_le_trans; [exact Lct |].
    eapply gs_le_trans; [exact Ll | exact Lr].
Qed.

Theorem g_widen_wf : forall stmt s1 s2 s,
  wf_gstate s1 -> wf_gstate s2 -> g_widen stmt s1 s2 = Some s -> wf_gstate s.
Proof.
  intros stmt s1 s2 s W1 W2 H. exact (proj1 (g_widen_gen_le [] stmt s1 s2 s W1 W2 H)).
Qed.

Theorem g_widen_sound_l : forall stmt s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> g_widen stmt s1 s2 = Some s ->
  gamma_gstate s1 cs -> gamma_gstate s cs.
Proof.
  intros stmt s1 s2 s cs W1 W2 H G.
  destruct (g_widen_gen_le [] stmt s1 s2 s W1 W2 H) as [_ [L _]].
  destruct s1 as [mv1 l1]. destruct s as [mv l]. exact (gs_le_sound _ _ _ _ _ L G).
Qed.

Theorem g_widen_sound_r : forall stmt s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> g_widen stmt s1 s2 = Some s ->
  gamma_gstate s2 cs -> gamma_gstate s cs.
Proof.
  intros stmt s1 s2 s cs W1 W2 H G.
  destruct (g_widen_gen_le [] stmt s1 s2 s W1 W2 H) as [_ [_ L]].
  destruct s2 as [mv2 l2]. destruct s as [mv l]. exact (gs_le_sound _ _ _ _ _ L G).
Qed.

(** The same three facts with widening hints for the values. *)
Theorem g_widen_gen_wf : forall hints stmt s1 s2 s,
  wf_gstate s1 -> wf_gstate s2 -> g_widen_gen false hints stmt s1 s2 = Some s ->
  wf_gstate s.
Proof.
  intros hints stmt s1 s2 s W1 W2 H.
  exact (proj1 (g_widen_gen_le hints stmt s1 s2 s W1 W2 H)).
Qed.

Theorem g_widen_gen_sound_l : forall hints stmt s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> g_widen_gen false hints stmt s1 s2 = Some s ->
  gamma_gstate s1 cs -> gamma_gstate s cs.
Proof.
  intros hints stmt s1 s2 s cs W1 W2 H G.
  destruct (g_widen_gen_le hints stmt s1 s2 s W1 W2 H) as [_ [L _]].
  destruct s1 as [mv1 l1]. destruct s as [mv l]. exact (gs_le_sound _ _ _ _ _ L G).
Qed.

Theorem g_widen_gen_sound_r : forall hints stmt s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> g_widen_gen false hints stmt s1 s2 = Some s ->
  gamma_gstate s2 cs -> gamma_gstate s cs.
Proof.
  intros hints stmt s1 s2 s cs W1 W2 H G.
  destruct (g_widen_gen_le hints stmt s1 s2 s W1 W2 H) as [_ [_ L]].
  destruct s2 as [mv2 l2]. destruct s as [mv l]. exact (gs_le_sound _ _ _ _ _ L G).
Qed.

(** ------------------------------------------------------------------------- *)
(** 9. The upstream join is not sound for the frozen concretization           *)
(** ------------------------------------------------------------------------- *)

(** Two nested loops, inner loop 10 and outer loop 20, one integer variable
    (base 1).
    - [cex_s1]: one iteration of each loop, the variable in [0 .. 4].
    - [cex_s2]: the outer loop has not iterated yet; the inner loop has run
      once with a slope of exactly 100; constant part in [0 .. 10].
    The concrete state "variable = 110, inner counter 1, outer counter 0" is
    in the concretization of [cex_s2] (110 = 10 + 100).

    [join_iterations] first handles the outer loop (1 against 0 iterations,
    the "one more iteration in s1" branch): slope [-6 .. 0], and the two maps
    come back swapped, so "[ct1]" is now [0 .. 10] (from [cex_s2]) and
    "[ct2]" is [4 .. 6] (from [cex_s1]).  The inner loop is precise in
    [cex_s1] and multiple in [cex_s2]: upstream removes the slope 100 once
    from "[ct1]", which is the map of the state that had ALREADY removed it.
    Result: constant part [-100 .. 6] with slopes 100 (inner) and [-6 .. 0]
    (outer).  For the concrete state above the displacements are forced to
    100 and 0, so the constant part would have to be 10. *)

Definition cex_s1 : gstate :=
  mk_gs [(1, mk_gv 0 (IvalSpec.inject_range (Some 0) (Some 4)))]
        [(10, PreciseIteration 1); (20, PreciseIteration 1)].

Definition cex_s2 : gstate :=
  mk_gs [(1, mk_gv 0 (IvalSpec.inject_range (Some 0) (Some 10)))]
        [(10, MultipleIterations (mk_gb (Some 1) (Some 1))
                [(1, mk_gb (Some 100) (Some 100))]);
         (20, PreciseIteration 0)].

Definition cex_out : gstate :=
  mk_gs [(1, mk_gv 0 (IvalSpec.mk_itv (Some (-100)) (Some 6) 0 1))]
        [(10, MultipleIterations (mk_gb (Some 1) (Some 1))
                [(1, mk_gb (Some 100) (Some 100))]);
         (20, MultipleIterations (mk_gb (Some 0) (Some 1))
                [(1, mk_gb (Some (-6)) (Some 0))])].

Definition cex_cs : gcstate := mk_gcs (fun _ => (0, 110)) [1; 0].

Lemma cex_s1_wf : wf_gstate cex_s1.
Proof.
  split.
  - intros b v H. cbn [cex_s1 gs_mv am_find] in H.
    destruct (Z.eqb 1 b); [| discriminate]. inversion H; subst v.
    unfold wf_gv. cbn [gv_itv]. apply IvalSpec.inject_range_wf. lia.
  - cbn [cex_s1 gs_loops]. repeat constructor; cbn [snd wf_iter_info]; lia.
Qed.

Lemma cex_s2_wf : wf_gstate cex_s2.
Proof.
  split.
  - intros b v H. cbn [cex_s2 gs_mv am_find] in H.
    destruct (Z.eqb 1 b); [| discriminate]. inversion H; subst v.
    unfold wf_gv. cbn [gv_itv]. apply IvalSpec.inject_range_wf. lia.
  - cbn [cex_s2 gs_loops]. constructor; [| constructor; [| constructor]].
    + cbn [snd wf_iter_info]. split.
      * unfold wf_nb, wf_gb. cbn [gb_lo gb_hi]. lia.
      * intros b c H. cbn [am_find] in H.
        destruct (Z.eqb 1 b); [| discriminate]. inversion H; subst c.
        unfold wf_gb. cbn [gb_lo gb_hi]. lia.
    + cbn [snd wf_iter_info]. lia.
Qed.

Lemma cex_s2_gamma : gamma_gstate cex_s2 cex_cs.
Proof.
  split.
  - cbn [cex_s2 cex_cs gs_loops gc_lams]. constructor; [| constructor; [| constructor]];
      cbn [snd]; unfold gamma_lam, gamma_gb, IvalSpec.bound_le, IvalSpec.bound_ge;
      cbn [nb_of gb_singleton gb_lo gb_hi]; lia.
  - intros b v H. cbn [cex_s2 gs_mv am_find] in H.
    destruct (Z.eqb_spec 1 b) as [E | E]; [| discriminate].
    inversion H; subst v b; clear H.
    exists 10, [100; 0]. cbn [g_ct g_coeffs cex_cs gc_env gc_lams fst snd].
    split; [| split].
    + split; [reflexivity |]. cbn [gv_itv snd].
      apply IvalSpec.inject_range_sound.
      unfold IvalSpec.bound_le, IvalSpec.bound_ge. lia.
    + unfold coeffs_of, cex_s2.
      cbn [gs_loops map snd coeff_of am_find Z.eqb Pos.eqb disp_ok hd tl].
      split; [| split; [| exact I]];
        unfold in_scaled, gb_zero; cbn [gb_lo gb_hi]; lia.
    + reflexivity.
Qed.

Lemma cex_join_upstream : g_join_upstream cex_s1 cex_s2 = Some cex_out.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma cex_widen_upstream : g_widen_upstream 10 cex_s1 cex_s2 = Some cex_out.
Proof.
  vm_compute. reflexivity.
Qed.

Lemma cex_out_not_gamma : ~ gamma_gstate cex_out cex_cs.
Proof.
  intros [_ H]. specialize (H 1 _ eq_refl).
  destruct H as [c0 [ds [[_ G] [D S]]]].
  cbn [g_ct g_coeffs cex_cs gc_env gc_lams fst snd gv_itv] in *.
  destruct G as [L [U _]].
  cbn [IvalSpec.min IvalSpec.max] in L, U.
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in L, U.
  unfold coeffs_of, cex_out in D.
  cbn [gs_loops map snd coeff_of am_find Z.eqb Pos.eqb] in D.
  destruct ds as [| d1 [| d2 [| d3 r]]]; cbn [disp_ok hd tl] in D; try tauto.
  destruct D as [[_ [A1 B1]] [[Z2 _] _]].
  cbn [gb_lo gb_hi] in A1, B1.
  specialize (Z2 eq_refl). unfold sum_list in S. cbn [fold_right] in S. lia.
Qed.

(** The upstream join loses a concrete state of its second argument. *)
Theorem g_join_upstream_unsound :
  exists s1 s2 s cs,
    wf_gstate s1 /\ wf_gstate s2 /\
    g_join_upstream s1 s2 = Some s /\
    gamma_gstate s2 cs /\ ~ gamma_gstate s cs.
Proof.
  exists cex_s1, cex_s2, cex_out, cex_cs.
  split; [exact cex_s1_wf |]. split; [exact cex_s2_wf |].
  split; [exact cex_join_upstream |].
  split; [exact cex_s2_gamma | exact cex_out_not_gamma].
Qed.

(** So does the upstream widening, which starts with the same
    [join_iterations]. *)
Theorem g_widen_upstream_unsound :
  exists stmt s1 s2 s cs,
    wf_gstate s1 /\ wf_gstate s2 /\
    g_widen_upstream stmt s1 s2 = Some s /\
    gamma_gstate s2 cs /\ ~ gamma_gstate s cs.
Proof.
  exists 10, cex_s1, cex_s2, cex_out, cex_cs.
  split; [exact cex_s1_wf |]. split; [exact cex_s2_wf |].
  split; [exact cex_widen_upstream |].
  split; [exact cex_s2_gamma | exact cex_out_not_gamma].
Qed.

(** The repaired join keeps that concrete state. *)
Theorem cex_join_fixed :
  exists s, g_join cex_s1 cex_s2 = Some s /\ gamma_gstate s cex_cs.
Proof.
  destruct (g_join cex_s1 cex_s2) as [s|] eqn:E.
  - exists s. split; [reflexivity |].
    exact (g_join_sound_r _ _ _ _ cex_s1_wf cex_s2_wf E cex_s2_gamma).
  - vm_compute in E. discriminate E.
Qed.

(** ------------------------------------------------------------------------- *)
(** 10. Loop identifiers                                                      *)
(** ------------------------------------------------------------------------- *)

(** The frozen [wf_gstate] says nothing about the loop identifiers.  Every
    operation of this file keeps the list [map fst (gs_loops s)] (or pushes /
    pops its head), hence keeps it duplicate-free. *)

Lemma map_fst_map : forall (f : loop_id * iter_info -> loop_id * iter_info) l,
  (forall sl, fst (f sl) = fst sl) -> map fst (map f l) = map fst l.
Proof.
  intros f l Hf. induction l as [| sl q IH]; cbn [map]; [reflexivity |].
  rewrite Hf, IH. reflexivity.
Qed.

Theorem g_enter_loop_ids : forall l s,
  map fst (gs_loops (g_enter_loop l s)) = l :: map fst (gs_loops s).
Proof.
  reflexivity.
Qed.

Theorem g_enter_loop_nodup : forall l s,
  ~ In l (map fst (gs_loops s)) -> NoDup (map fst (gs_loops s)) ->
  NoDup (map fst (gs_loops (g_enter_loop l s))).
Proof.
  intros l s Hn Hd. rewrite g_enter_loop_ids. constructor; assumption.
Qed.

Theorem g_inc_ids : forall s s',
  g_inc s = Some s' -> map fst (gs_loops s') = map fst (gs_loops s).
Proof.
  intros [mv l] s' H. unfold g_inc in H. cbn [gs_mv gs_loops] in *.
  destruct l as [| [id [n | nb cs]] q]; [discriminate | |];
    inversion H; reflexivity.
Qed.

Theorem g_inc_nodup : forall s s',
  g_inc s = Some s' -> NoDup (map fst (gs_loops s)) -> NoDup (map fst (gs_loops s')).
Proof.
  intros s s' H Hd. rewrite (g_inc_ids _ _ H). exact Hd.
Qed.

(** [g_leave_loop l] pops the head, which is [l]. *)
Theorem g_leave_loop_ids : forall l s s',
  g_leave_loop l s = Some s' -> map fst (gs_loops s) = l :: map fst (gs_loops s').
Proof.
  intros l0 [mv l] s' H. unfold g_leave_loop in H. cbn [gs_mv gs_loops] in *.
  destruct l as [| [id ii] q]; [discriminate |].
  destruct (Z.eqb_spec l0 id) as [E | E]; [| discriminate]. subst id.
  destruct ii as [n | nb cs]; inversion H; reflexivity.
Qed.

Theorem g_leave_loop_nodup : forall l s s',
  g_leave_loop l s = Some s' -> NoDup (map fst (gs_loops s)) ->
  NoDup (map fst (gs_loops s')) /\ ~ In l (map fst (gs_loops s')).
Proof.
  intros l s s' H Hd. rewrite (g_leave_loop_ids _ _ _ H) in Hd.
  inversion Hd; subst. split; assumption.
Qed.

Lemma g_kill_base_ids : forall b s,
  map fst (gs_loops (g_kill_base b s)) = map fst (gs_loops s).
Proof.
  intros b s. cbn [g_kill_base gs_loops]. apply map_fst_map.
  intros [id [n | nb cs]]; reflexivity.
Qed.

Theorem g_kill_bases_ids : forall bs s,
  map fst (gs_loops (g_kill_bases bs s)) = map fst (gs_loops s).
Proof.
  induction bs as [| b q IH]; intros s; cbn [g_kill_bases fold_left]; [reflexivity |].
  fold (g_kill_bases q (g_kill_base b s)). rewrite IH. apply g_kill_base_ids.
Qed.

Theorem g_kill_bases_nodup : forall bs s,
  NoDup (map fst (gs_loops s)) -> NoDup (map fst (gs_loops (g_kill_bases bs s))).
Proof.
  intros bs s Hd. rewrite g_kill_bases_ids. exact Hd.
Qed.

Theorem g_narrow_ids : forall s1 s2,
  map fst (gs_loops (g_narrow s1 s2)) = map fst (gs_loops s1).
Proof.
  reflexivity.
Qed.

Theorem g_narrow_nodup : forall s1 s2,
  NoDup (map fst (gs_loops s1)) -> NoDup (map fst (gs_loops (g_narrow s1 s2))).
Proof.
  intros s1 s2 Hd. exact Hd.
Qed.

Lemma restrict_ids : forall mv l, map fst (restrict mv l) = map fst l.
Proof.
  intros mv l. unfold restrict. apply map_fst_map. intros sl. reflexivity.
Qed.

(** A successful [join_iterations] (either version) has the identifiers of
    both stacks, which are therefore the same. *)
Lemma join_iterations_gen_ids : forall up l1 l2 ct1 ct2 a b l ji,
  join_iterations_gen up ct1 l1 ct2 l2 = Some (a, b, l, ji) ->
  map fst l = map fst l1 /\ map fst l = map fst l2.
Proof.
  intros up.
  induction l1 as [| [id1 i1] q1 IH]; intros l2 ct1 ct2 a b l ji H;
    destruct l2 as [| [id2 i2] q2]; cbn [join_iterations_gen] in H; try discriminate.
  - inversion H; subst. split; reflexivity.
  - destruct (Z.eqb_spec id1 id2) as [Eid | Eid]; [| discriminate].
    destruct (join_iterations_gen up ct1 q1 ct2 q2) as [[[[a0 b0] q] ji0]|] eqn:E;
      [| discriminate].
    cbn [fst snd] in H.
    destruct (join_head up i1 i2 a0 b0 ji0) as [[[a1 b1] i] ji1] eqn:Eh.
    cbn [fst snd] in H. inversion H; subst; clear H.
    destruct (IH _ _ _ _ _ _ _ E) as [P1 P2].
    cbn [map fst]. split; f_equal; assumption.
Qed.

Lemma widen_l_ids : forall stmt ins l1 lj,
  map fst l1 = map fst lj -> map fst (widen_l stmt ins l1 lj) = map fst lj.
Proof.
  intros stmt ins. induction l1 as [| [s1 i1] q1 IH]; intros [| [sj ij] qj] H;
    cbn [widen_l]; try reflexivity.
  cbn [map fst] in H. injection H as H1 H2. subst s1. cbv zeta.
  match goal with
  | |- context [if ?c then _ else _] => destruct c
  end; cbn [map fst]; [rewrite (IH _ H2) |]; reflexivity.
Qed.

Theorem g_join_gen_ids : forall up s1 s2 s,
  g_join_gen up s1 s2 = Some s ->
  map fst (gs_loops s) = map fst (gs_loops s1) /\
  map fst (gs_loops s) = map fst (gs_loops s2).
Proof.
  intros up [mv1 l1] [mv2 l2] s H. unfold g_join_gen in H. cbn [gs_mv gs_loops] in *.
  destruct (join_iterations_gen up mv1 l1 mv2 l2) as [[[[a b] l] ji]|] eqn:E;
    [| discriminate].
  cbn [fst snd] in H. inversion H; subst s; clear H. cbn [gs_loops].
  rewrite restrict_ids. exact (join_iterations_gen_ids _ _ _ _ _ _ _ _ _ E).
Qed.

Theorem g_join_ids : forall s1 s2 s,
  g_join s1 s2 = Some s ->
  map fst (gs_loops s) = map fst (gs_loops s1) /\
  map fst (gs_loops s) = map fst (gs_loops s2).
Proof.
  intros s1 s2 s H. exact (g_join_gen_ids false s1 s2 s H).
Qed.

Theorem g_join_nodup : forall s1 s2 s,
  g_join s1 s2 = Some s -> NoDup (map fst (gs_loops s1)) ->
  NoDup (map fst (gs_loops s)).
Proof.
  intros s1 s2 s H Hd. rewrite (proj1 (g_join_ids _ _ _ H)). exact Hd.
Qed.

Theorem g_widen_gen_ids : forall up hints stmt s1 s2 s,
  g_widen_gen up hints stmt s1 s2 = Some s ->
  map fst (gs_loops s) = map fst (gs_loops s1) /\
  map fst (gs_loops s) = map fst (gs_loops s2).
Proof.
  intros up hints stmt [mv1 l1] [mv2 l2] s H. unfold g_widen_gen in H.
  cbn [gs_mv gs_loops] in *.
  destruct (join_iterations_gen up mv1 l1 mv2 l2) as [[[[a b] lj] ji]|] eqn:E;
    [| discriminate].
  cbn [fst snd] in H. cbv zeta in H. inversion H; subst s; clear H. cbn [gs_loops].
  destruct (join_iterations_gen_ids _ _ _ _ _ _ _ _ _ E) as [P1 P2].
  rewrite restrict_ids.
  match goal with
  | |- context [if ?c then _ else _] => destruct c
  end; [rewrite widen_l_ids by (symmetry; exact P1) |]; split; assumption.
Qed.

Theorem g_widen_ids : forall stmt s1 s2 s,
  g_widen stmt s1 s2 = Some s ->
  map fst (gs_loops s) = map fst (gs_loops s1) /\
  map fst (gs_loops s) = map fst (gs_loops s2).
Proof.
  intros stmt s1 s2 s H. exact (g_widen_gen_ids false [] stmt s1 s2 s H).
Qed.

Theorem g_widen_nodup : forall stmt s1 s2 s,
  g_widen stmt s1 s2 = Some s -> NoDup (map fst (gs_loops s1)) ->
  NoDup (map fst (gs_loops s)).
Proof.
  intros stmt s1 s2 s H Hd. rewrite (proj1 (g_widen_ids _ _ _ _ H)). exact Hd.
Qed.
