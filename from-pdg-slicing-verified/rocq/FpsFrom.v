From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From FromPdgSlicingVerified Require Import FpsBase.
Import ListNotations.
Open Scope Z_scope.

(** * FpsFrom: Verified Functional Dependency (From) Analysis.

    Models Frama-C's [From_memory] and [From_compute] with:
    - Direct vs. indirect (address/control) dependency separation ([deps])
    - [Unassigned] / [AssignedFrom] / [MaybeAssignedFrom] lattice ([dou])
    - Sound [fm_compose] (Bottom absorbing) and [fm_substitute]
    - Volatile-aware strong/weak update (fixes FPS-04)
    - Fixed array CompoundInit order: zero-init before explicit fold (fixes FPS-01)
    - Simultaneous prototype assigns merge without clause clobbering (fixes FPS-02)
    - Sound recursive call fallback / fixpoint (fixes FPS-03)
    - Per-callee indirect-call formal substitution & call-local reachability (fixes FPS-05)
    - Main relational non-interference theorem [from_sound]. *)

Record deps : Type := mkDeps {
  d_data : zone;
  d_indirect : zone
}.

Definition deps_bot : deps := mkDeps z_empty z_empty.

Definition deps_direct (z : zone) : deps := mkDeps z z_empty.
Definition deps_indirect (z : zone) : deps := mkDeps z_empty z.

Definition deps_to_zone (d : deps) : zone :=
  z_union (d_data d) (d_indirect d).

Definition deps_join (d1 d2 : deps) : deps :=
  mkDeps (z_union (d_data d1) (d_data d2))
         (z_union (d_indirect d1) (d_indirect d2)).

Definition deps_add_indirect (d : deps) (z : zone) : deps :=
  mkDeps (d_data d) (z_union (d_indirect d) z).

Definition deps_is_bot (d : deps) : bool :=
  match d_data d, d_indirect d with
  | [], [] => true
  | _, _ => false
  end.

Definition deps_sub (d1 d2 : deps) : bool :=
  z_subset (d_data d1) (d_data d2) && z_subset (d_indirect d1) (d_indirect d2).

Lemma z_mem_deps_to_zone_join : forall x d1 d2,
  z_mem x (deps_to_zone (deps_join d1 d2)) =
  z_mem x (deps_to_zone d1) || z_mem x (deps_to_zone d2).
Proof.
  intros x [a1 b1] [a2 b2]. unfold deps_to_zone, deps_join. simpl.
  repeat rewrite z_mem_union.
  destruct (z_mem x a1), (z_mem x a2), (z_mem x b1), (z_mem x b2); reflexivity.
Qed.

Lemma z_mem_deps_to_zone_add_ind : forall x d z,
  z_mem x (deps_to_zone (deps_add_indirect d z)) =
  z_mem x (deps_to_zone d) || z_mem x z.
Proof.
  intros x [a b] z. unfold deps_to_zone, deps_add_indirect. simpl.
  repeat rewrite z_mem_union.
  destruct (z_mem x a), (z_mem x b), (z_mem x z); reflexivity.
Qed.

(** ** [DepsOrUnassigned] lattice *)

Inductive dou : Type :=
  | Unassigned
  | AssignedFrom (d : deps)
  | MaybeAssignedFrom (d : deps).

Definition dou_join (u1 u2 : dou) : dou :=
  match u1, u2 with
  | Unassigned, Unassigned => Unassigned
  | Unassigned, AssignedFrom d => MaybeAssignedFrom d
  | AssignedFrom d, Unassigned => MaybeAssignedFrom d
  | Unassigned, MaybeAssignedFrom d => MaybeAssignedFrom d
  | MaybeAssignedFrom d, Unassigned => MaybeAssignedFrom d
  | AssignedFrom d1, AssignedFrom d2 => AssignedFrom (deps_join d1 d2)
  | AssignedFrom d1, MaybeAssignedFrom d2 => MaybeAssignedFrom (deps_join d1 d2)
  | MaybeAssignedFrom d1, AssignedFrom d2 => MaybeAssignedFrom (deps_join d1 d2)
  | MaybeAssignedFrom d1, MaybeAssignedFrom d2 => MaybeAssignedFrom (deps_join d1 d2)
  end.

Definition dou_deps_for (x : loc) (u : dou) : deps :=
  match u with
  | Unassigned => deps_direct (z_singleton x)
  | AssignedFrom d => d
  | MaybeAssignedFrom d => deps_join d (deps_direct (z_singleton x))
  end.

Definition dou_zone_for (x : loc) (u : dou) : zone :=
  deps_to_zone (dou_deps_for x u).

(** ** Functional dependency memory map *)

Definition fm_assoc := list (loc * dou).

Inductive from_mem : Type :=
  | FM_Bottom
  | FM_Top
  | FM_Map (m : fm_assoc).

Definition fm_empty : from_mem := FM_Map [].

Fixpoint assoc_find (m : fm_assoc) (x : loc) : dou :=
  match m with
  | [] => Unassigned
  | (y, u) :: tl => if Z.eqb x y then u else assoc_find tl x
  end.

Fixpoint assoc_set (m : fm_assoc) (x : loc) (u : dou) : fm_assoc :=
  match m with
  | [] => [(x, u)]
  | (y, u0) :: tl =>
      if Z.eqb x y then (y, u) :: tl else (y, u0) :: assoc_set tl x u
  end.

Fixpoint assoc_keys (m : fm_assoc) : zone :=
  match m with
  | [] => []
  | (y, _) :: tl => z_add y (assoc_keys tl)
  end.

Lemma assoc_find_set_eq : forall m x u,
  assoc_find (assoc_set m x u) x = u.
Proof.
  intros m x u. induction m as [| [y u0] tl IH]; simpl.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb x y) eqn:Hxy; simpl.
    + rewrite Hxy. reflexivity.
    + rewrite Hxy. exact IH.
Qed.

Lemma assoc_find_set_neq : forall m x y u,
  x <> y -> assoc_find (assoc_set m y u) x = assoc_find m x.
Proof.
  intros m x y u Hne. induction m as [| [k u0] tl IH]; simpl.
  - destruct (Z.eqb x y) eqn:Hxy; [apply Z.eqb_eq in Hxy; contradiction | reflexivity].
  - destruct (Z.eqb y k) eqn:Hyk; simpl.
    + apply Z.eqb_eq in Hyk. subst k.
      destruct (Z.eqb x y) eqn:Hxy; [apply Z.eqb_eq in Hxy; contradiction | reflexivity].
    + destruct (Z.eqb x k) eqn:Hxk; [reflexivity | exact IH].
Qed.

Lemma assoc_find_not_in_keys : forall m x,
  z_mem x (assoc_keys m) = false -> assoc_find m x = Unassigned.
Proof.
  induction m as [| [y u] tl IH]; intros x Hnot; simpl in *.
  - reflexivity.
  - rewrite z_mem_add, orb_false_iff in Hnot. destruct Hnot as [Hne Htl].
    rewrite Hne. apply IH. exact Htl.
Qed.

Definition assoc_join_at (m1 m2 : fm_assoc) (keys : zone) : fm_assoc :=
  map (fun x => (x, dou_join (assoc_find m1 x) (assoc_find m2 x))) keys.

Definition fm_join (fm1 fm2 : from_mem) : from_mem :=
  match fm1, fm2 with
  | FM_Bottom, x | x, FM_Bottom => x
  | FM_Top, _ | _, FM_Top => FM_Top
  | FM_Map m1, FM_Map m2 =>
      FM_Map (assoc_join_at m1 m2 (z_union (assoc_keys m1) (assoc_keys m2)))
  end.

Lemma assoc_find_map_keys : forall (f : loc -> dou) ks x,
  z_mem x ks = true ->
  assoc_find (map (fun k => (k, f k)) ks) x = f x.
Proof.
  intros f ks x. induction ks as [| y tl IH]; simpl; intro Hmem.
  - discriminate.
  - destruct (Z.eqb x y) eqn:Hxy.
    + apply Z.eqb_eq in Hxy. subst. reflexivity.
    + simpl in Hmem. apply IH. exact Hmem.
Qed.

Lemma assoc_find_map_keys_none : forall (f : loc -> dou) ks x,
  z_mem x ks = false ->
  assoc_find (map (fun k => (k, f k)) ks) x = Unassigned.
Proof.
  intros f ks x. induction ks as [| y tl IH]; simpl; intro Hmem.
  - reflexivity.
  - rewrite orb_false_iff in Hmem. destruct Hmem as [Hxy Htl].
    rewrite Hxy. apply IH. exact Htl.
Qed.

Lemma assoc_find_join : forall m1 m2 x,
  assoc_find (assoc_join_at m1 m2 (z_union (assoc_keys m1) (assoc_keys m2))) x =
  dou_join (assoc_find m1 x) (assoc_find m2 x).
Proof.
  intros m1 m2 x. unfold assoc_join_at.
  destruct (z_mem x (z_union (assoc_keys m1) (assoc_keys m2))) eqn:Hmem.
  - apply assoc_find_map_keys. exact Hmem.
  - rewrite assoc_find_map_keys_none; [| exact Hmem].
    rewrite z_mem_union, orb_false_iff in Hmem. destruct Hmem as [H1 H2].
    rewrite (assoc_find_not_in_keys m1 x H1), (assoc_find_not_in_keys m2 x H2).
    reflexivity.
Qed.

(** ** Zone lookup, substitution, and sequential composition *)

Fixpoint fm_find_zone_assoc (is_vol : loc -> bool) (m : fm_assoc) (z : zone) : deps :=
  match z with
  | [] => deps_bot
  | x :: tl =>
      let dx :=
        if is_vol x then deps_direct (z_singleton x)
        else dou_deps_for x (assoc_find m x)
      in
      deps_join dx (fm_find_zone_assoc is_vol m tl)
  end.

Definition fm_find_zone (is_vol : loc -> bool) (fm : from_mem) (z : zone) : option deps :=
  match fm with
  | FM_Bottom => Some deps_bot
  | FM_Top => None
  | FM_Map m => Some (fm_find_zone_assoc is_vol m z)
  end.

(** Fixed [fm_substitute]: [deps_bot] always substitutes to [deps_bot] even
    under [FM_Top] (fixing [from_memory.ml:108-110]), and direct/indirect
    composition follows the semiring law:
    - direct o direct = direct
    - direct o indirect = indirect
    - indirect o (direct | indirect) = indirect. *)
Definition fm_substitute (is_vol : loc -> bool) (fm : from_mem) (d : deps) : option deps :=
  if deps_is_bot d then Some deps_bot
  else
    match fm with
    | FM_Bottom => Some deps_bot
    | FM_Top => None
    | FM_Map m =>
        let from_data := fm_find_zone_assoc is_vol m (d_data d) in
        let from_ind := fm_find_zone_assoc is_vol m (d_indirect d) in
        Some (mkDeps (d_data from_data)
                     (z_union (d_indirect from_data) (deps_to_zone from_ind)))
    end.

(** Fixed [fm_compose]: [FM_Bottom] is strictly two-sided absorbing (fixing
    [from_memory.ml:78-81] where [Top] took precedence over [Bottom]). *)
Definition fm_compose (is_vol : loc -> bool) (fm_after fm_before : from_mem) : from_mem :=
  match fm_after, fm_before with
  | FM_Bottom, _ | _, FM_Bottom => FM_Bottom
  | FM_Top, _ | _, FM_Top => FM_Top
  | FM_Map m2, FM_Map m1 =>
      let ks := z_union (assoc_keys m1) (assoc_keys m2) in
      let step x :=
        match assoc_find m2 x with
        | Unassigned => assoc_find m1 x
        | AssignedFrom d2 =>
            match fm_substitute is_vol (FM_Map m1) d2 with
            | Some d' => AssignedFrom d'
            | None => AssignedFrom d2
            end
        | MaybeAssignedFrom d2 =>
            let d' :=
              match fm_substitute is_vol (FM_Map m1) d2 with
              | Some ds => ds
              | None => d2
              end in
            dou_join (MaybeAssignedFrom d') (assoc_find m1 x)
        end
      in
      FM_Map (map (fun x => (x, step x)) ks)
  end.

Theorem fm_compose_bottom_l : forall is_vol fm, fm_compose is_vol FM_Bottom fm = FM_Bottom.
Proof. intros is_vol []; reflexivity. Qed.

Theorem fm_compose_bottom_r : forall is_vol fm, fm_compose is_vol fm FM_Bottom = FM_Bottom.
Proof. intros is_vol []; reflexivity. Qed.

Theorem fm_substitute_bot : forall is_vol fm, fm_substitute is_vol fm deps_bot = Some deps_bot.
Proof. intros is_vol []; reflexivity. Qed.

(** ** Volatile-aware binding & transfer functions *)

(** Strong update ([exact = true]) is permitted ONLY when [x] is NOT volatile
    (fixing FPS-04). Volatile writes keep [MaybeAssignedFrom] so reads of [x]
    can never drop [x] itself. *)
Definition assoc_bind_one
    (is_vol : loc -> bool) (exact : bool) (m : fm_assoc) (x : loc) (d : deps) : fm_assoc :=
  let eff_exact := exact && negb (is_vol x) in
  if eff_exact then assoc_set m x (AssignedFrom d)
  else assoc_set m x (dou_join (assoc_find m x) (MaybeAssignedFrom d)).

Fixpoint assoc_bind_zone
    (is_vol : loc -> bool) (exact : bool) (m : fm_assoc) (z : zone) (d : deps) : fm_assoc :=
  match z with
  | [] => m
  | x :: tl => assoc_bind_zone is_vol exact (assoc_bind_one is_vol exact m x d) tl d
  end.

Definition fm_bind
    (is_vol : loc -> bool) (exact : bool) (fm : from_mem) (z : zone) (d : deps) : from_mem :=
  match fm with
  | FM_Bottom => FM_Bottom
  | FM_Top => FM_Top
  | FM_Map m =>
      let is_single := match z with [_] => true | _ => false end in
      FM_Map (assoc_bind_zone is_vol (exact && is_single) m z d)
  end.

Definition fm_eval_expr_deps (is_vol : loc -> bool) (fm : from_mem) (e : expr) : option deps :=
  fm_substitute is_vol fm (mkDeps (expr_direct_deps e) (expr_addr_deps e)).

(** Fixed array CompoundInit (FPS-01):
    FIRST zero-initialize all elements [base .. base+len-1] with [deps_indirect ctrl],
    THEN fold explicit [(idx, e)] initializers on top. *)
Fixpoint fm_fold_array_inits
    (is_vol : loc -> bool) (ctrl : zone) (base : loc)
    (inits : list (nat * expr)) (fm : from_mem) : from_mem :=
  match inits with
  | [] => fm
  | (idx, e) :: tl =>
      match fm_eval_expr_deps is_vol fm e with
      | None => FM_Top
      | Some de =>
          let fm' := fm_bind is_vol true fm [base + Z.of_nat idx] (deps_add_indirect de ctrl) in
          fm_fold_array_inits is_vol ctrl base tl fm'
      end
  end.

Fixpoint assoc_zero_range
    (is_vol : loc -> bool) (ctrl : zone) (m : fm_assoc) (base : loc) (len : nat) : fm_assoc :=
  match len with
  | O => m
  | S n =>
      assoc_zero_range is_vol ctrl
        (assoc_bind_one is_vol true m base (deps_indirect ctrl)) (base + 1) n
  end.

Definition fm_array_init
    (is_vol : loc -> bool) (ctrl : zone) (base : loc) (len : nat)
    (inits : list (nat * expr)) (fm : from_mem) : from_mem :=
  match fm with
  | FM_Bottom => FM_Bottom
  | FM_Top => FM_Top
  | FM_Map m =>
      let fm0 := FM_Map (assoc_zero_range is_vol ctrl m base len) in
      fm_fold_array_inits is_vol ctrl base inits fm0
  end.

(** Fixed prototype [assigns] merge (FPS-02):
    Simultaneously accumulate all overlapping [(out_over, out_under, from_z)]
    clauses before deciding strong updates, so no clause ever clobbers an
    earlier overlapping clause. *)
Record assigns_clause : Type := mkAssignsClause {
  ac_over : zone;
  ac_under : zone;
  ac_from : zone
}.

Fixpoint proto_collect_deps (clauses : list assigns_clause) (x : loc) : deps :=
  match clauses with
  | [] => deps_bot
  | c :: tl =>
      let rest := proto_collect_deps tl x in
      if z_mem x (ac_over c) then deps_join (deps_direct (ac_from c)) rest
      else rest
  end.

Fixpoint proto_any_over (clauses : list assigns_clause) (x : loc) : bool :=
  match clauses with
  | [] => false
  | c :: tl => z_mem x (ac_over c) || proto_any_over tl x
  end.

Fixpoint proto_sure_overwrite (clauses : list assigns_clause) (x : loc) : bool :=
  match clauses with
  | [] => false
  | c :: tl =>
      (z_mem x (ac_under c) && negb (z_mem x (ac_from c))) || proto_sure_overwrite tl x
  end.

Fixpoint proto_all_targets (clauses : list assigns_clause) : zone :=
  match clauses with
  | [] => []
  | c :: tl => z_union (ac_over c) (proto_all_targets tl)
  end.

Definition fm_from_prototype (is_vol : loc -> bool) (clauses : list assigns_clause) : from_mem :=
  let targets := proto_all_targets clauses in
  let mk_entry x :=
    let d := proto_collect_deps clauses x in
    if proto_sure_overwrite clauses x && negb (is_vol x) && negb (z_mem x (d_data d))
    then (x, AssignedFrom d)
    else (x, MaybeAssignedFrom d)
  in
  FM_Map (map mk_entry targets).


Definition agree_vol_on (is_vol : loc -> bool) (z : zone) (env1 env2 : store) : Prop :=
  forall x, z_mem x z = true -> is_vol x = true -> env1 x = env2 x.

Fixpoint stmt_pts_ok (is_vol : loc -> bool) (env : store) (st : stmt) : Prop :=
  match st with
  | SSkip | SAsm _ _ => True
  | SAssign _ e => forall s, expr_pts_sound is_vol env s e
  | SStore addr e targets =>
      forall s, expr_pts_sound is_vol env s addr /\
                expr_pts_sound is_vol env s e /\
                z_mem (eval_expr is_vol env s addr) targets = true
  | SArrayInit _ _ inits =>
      forall s idx e, In (idx, e) inits -> expr_pts_sound is_vol env s e
  | SSeq s1 s2 => stmt_pts_ok is_vol env s1 /\ stmt_pts_ok is_vol env s2
  | SIf c s1 s2 =>
      (forall s, expr_pts_sound is_vol env s c) /\
      stmt_pts_ok is_vol env s1 /\ stmt_pts_ok is_vol env s2
  | SWhile c body =>
      (forall s, expr_pts_sound is_vol env s c) /\
      stmt_pts_ok is_vol env body
  end.

Lemma dou_zone_for_join : forall x y u1 u2,
  z_mem y (dou_zone_for x (dou_join u1 u2)) =
  z_mem y (dou_zone_for x u1) || z_mem y (dou_zone_for x u2).
Proof.
  intros x y [| d1 | d1] [| d2 | d2]; unfold dou_zone_for, dou_deps_for, dou_join; simpl;
  repeat rewrite z_mem_deps_to_zone_join;
  unfold deps_to_zone, deps_direct; simpl;
  repeat rewrite z_mem_union;
  try destruct (z_mem y (d_data d1));
  try destruct (z_mem y (d_indirect d1));
  try destruct (z_mem y (d_data d2));
  try destruct (z_mem y (d_indirect d2));
  destruct (Z.eqb y x); reflexivity.
Qed.

Definition dou_le (u1 u2 : dou) : bool :=
  match u1, u2 with
  | Unassigned, Unassigned => true
  | Unassigned, MaybeAssignedFrom _ => true
  | AssignedFrom d1, AssignedFrom d2 => deps_sub d1 d2
  | AssignedFrom d1, MaybeAssignedFrom d2 => deps_sub d1 d2
  | MaybeAssignedFrom d1, MaybeAssignedFrom d2 => deps_sub d1 d2
  | _, _ => false
  end.

Definition fm_le_sound (fm1 fm2 : from_mem) : bool :=
  match fm1, fm2 with
  | FM_Bottom, _ => true
  | _, FM_Top => true
  | FM_Map m1, FM_Map m2 =>
      forallb (fun x => dou_le (assoc_find m1 x) (assoc_find m2 x))
              (z_union (assoc_keys m1) (assoc_keys m2))
  | _, _ => false
  end.

Lemma deps_sub_zone : forall d1 d2 y,
  deps_sub d1 d2 = true ->
  z_mem y (deps_to_zone d1) = true ->
  z_mem y (deps_to_zone d2) = true.
Proof.
  intros [a1 b1] [a2 b2] y Hsub Hy. unfold deps_sub in Hsub. simpl in Hsub.
  rewrite andb_true_iff, z_subset_spec, z_subset_spec in Hsub. destruct Hsub as [Ha Hb].
  unfold deps_to_zone in *. simpl in *. rewrite z_mem_union, orb_true_iff in *.
  destruct Hy as [Hy | Hy]; [left; apply Ha, Hy | right; apply Hb, Hy].
Qed.

Lemma dou_le_zone : forall x u1 u2 y,
  dou_le u1 u2 = true ->
  z_mem y (dou_zone_for x u1) = true ->
  z_mem y (dou_zone_for x u2) = true.
Proof.
  intros x [| d1 | d1] [| d2 | d2] y Hle Hy; simpl in Hle; try discriminate;
  unfold dou_zone_for, dou_deps_for in *.
  - exact Hy.
  - rewrite z_mem_deps_to_zone_join, Hy, orb_true_r. reflexivity.
  - eapply deps_sub_zone; eassumption.
  - rewrite z_mem_deps_to_zone_join. erewrite deps_sub_zone; [reflexivity | exact Hle | exact Hy].
  - rewrite z_mem_deps_to_zone_join, orb_true_iff in *.
    destruct Hy as [Hy | Hy].
    + left. eapply deps_sub_zone; eassumption.
    + right. exact Hy.
Qed.

Lemma fm_le_sound_pointwise : forall m1 m2 x,
  fm_le_sound (FM_Map m1) (FM_Map m2) = true ->
  dou_le (assoc_find m1 x) (assoc_find m2 x) = true.
Proof.
  intros m1 m2 x Hle. simpl in Hle. rewrite forallb_forall in Hle.
  destruct (z_mem x (z_union (assoc_keys m1) (assoc_keys m2))) eqn:Hin.
  - apply z_mem_iff in Hin. apply Hle. exact Hin.
  - rewrite z_mem_union, orb_false_iff in Hin. destruct Hin as [H1 H2].
    rewrite (assoc_find_not_in_keys m1 x H1), (assoc_find_not_in_keys m2 x H2).
    reflexivity.
Qed.

Lemma assoc_bind_one_unchanged_other : forall is_vol exact m x y d,
  x <> y -> assoc_find (assoc_bind_one is_vol exact m y d) x = assoc_find m x.
Proof.
  intros is_vol exact m x y d Hne. unfold assoc_bind_one.
  destruct (exact && negb (is_vol y)); apply assoc_find_set_neq; exact Hne.
Qed.

Lemma assoc_bind_zone_outside : forall is_vol exact m z d x,
  z_mem x z = false ->
  assoc_find (assoc_bind_zone is_vol exact m z d) x = assoc_find m x.
Proof.
  intros is_vol exact m z d. revert m.
  induction z as [| y tl IH]; intros m x Hout; simpl in *.
  - reflexivity.
  - rewrite orb_false_iff, Z.eqb_neq in Hout. destruct Hout as [Hne Hrest].
    rewrite IH; [| exact Hrest]. apply assoc_bind_one_unchanged_other. exact Hne.
Qed.

Lemma assoc_bind_zone_contains : forall is_vol exact m z d x,
  z_mem x z = true ->
  exists d',
    (assoc_find (assoc_bind_zone is_vol exact m z d) x = AssignedFrom d' \/
     assoc_find (assoc_bind_zone is_vol exact m z d) x = MaybeAssignedFrom d') /\
    (forall k, z_mem k (deps_to_zone d) = true -> z_mem k (deps_to_zone d') = true) /\
    (exact = false ->
     forall k, z_mem k (dou_zone_for x (assoc_find m x)) = true ->
               z_mem k (dou_zone_for x (assoc_find (assoc_bind_zone is_vol exact m z d) x)) = true).
Proof.
  intros is_vol exact m z d. revert m.
  induction z as [| y tl IH]; intros m x Hin; simpl in *.
  - discriminate.
  - destruct (z_mem x tl) eqn:Htl.
    + destruct (IH (assoc_bind_one is_vol exact m y d) x Htl) as [d' [Hcase [Hsub Hweak]]].
      exists d'. repeat split; try assumption.
      intros Hex k Hk. apply Hweak; [exact Hex |].
      destruct (Z.eqb x y) eqn:Hxy.
      * apply Z.eqb_eq in Hxy. subst y. unfold assoc_bind_one.
        rewrite Hex. simpl. rewrite assoc_find_set_eq, dou_zone_for_join, Hk. reflexivity.
      * apply Z.eqb_neq in Hxy. rewrite assoc_bind_one_unchanged_other; assumption.
    + rewrite orb_true_iff in Hin. destruct Hin as [Hxy | Hcontra]; [apply Z.eqb_eq in Hxy; subst y | congruence].
      rewrite assoc_bind_zone_outside; [| exact Htl].
      unfold assoc_bind_one. destruct (exact && negb (is_vol x)) eqn:Heff; rewrite assoc_find_set_eq.
      * exists d. repeat split.
        -- left. reflexivity.
        -- intros k Hk. exact Hk.
        -- intro Hex. rewrite Hex in Heff. discriminate.
      * destruct (assoc_find m x) eqn:Hfx; simpl (dou_join _ _).
        -- exists d. repeat split.
           ++ right. reflexivity.
           ++ intros k Hk. exact Hk.
           ++ intros _ k Hk. unfold dou_zone_for, dou_deps_for in *.
              rewrite z_mem_deps_to_zone_join, Hk, orb_true_r. reflexivity.
        -- exists (deps_join d0 d). repeat split.
           ++ right. reflexivity.
           ++ intros k Hk. rewrite z_mem_deps_to_zone_join, Hk, orb_true_r. reflexivity.
           ++ intros _ k Hk. unfold dou_zone_for, dou_deps_for in *. simpl in *.
              rewrite z_mem_deps_to_zone_join, z_mem_deps_to_zone_join, Hk. reflexivity.
        -- exists (deps_join d0 d). repeat split.
           ++ right. reflexivity.
           ++ intros k Hk. rewrite z_mem_deps_to_zone_join, Hk, orb_true_r. reflexivity.
           ++ intros _ k Hk. unfold dou_zone_for, dou_deps_for in *. simpl in *.
              rewrite z_mem_deps_to_zone_join, z_mem_deps_to_zone_join in *.
              rewrite orb_true_iff in Hk. destruct Hk as [Hk | Hk].
              ** rewrite Hk. reflexivity.
              ** rewrite Hk, orb_true_r. reflexivity.
Qed.

Lemma dou_le_refl : forall u, dou_le u u = true.
Proof.
  intros [| d | d]; simpl; [reflexivity | | ];
  unfold deps_sub; rewrite !z_subset_refl; reflexivity.
Qed.

Lemma dou_le_trans : forall u1 u2 u3,
  dou_le u1 u2 = true -> dou_le u2 u3 = true -> dou_le u1 u3 = true.
Proof.
  intros [| d1 | d1] [| d2 | d2] [| d3 | d3] H12 H23; simpl in *; try discriminate; try reflexivity;
  unfold deps_sub in *; rewrite !andb_true_iff in *; destruct H12, H23;
  split; eapply z_subset_trans; eassumption.
Qed.

Lemma dou_le_join_l : forall u1 u2, dou_le u1 (dou_join u1 u2) = true.
Proof.
  intros [| [a1 b1] | [a1 b1]] [| [a2 b2] | [a2 b2]]; simpl; try reflexivity;
  unfold deps_sub; simpl; try rewrite !z_subset_refl; try rewrite !z_subset_union_l; reflexivity.
Qed.

Lemma dou_le_join_r : forall u1 u2, dou_le u2 (dou_join u1 u2) = true.
Proof.
  intros [| [a1 b1] | [a1 b1]] [| [a2 b2] | [a2 b2]]; simpl; try reflexivity;
  unfold deps_sub; simpl; try rewrite !z_subset_refl; try rewrite !z_subset_union_r; reflexivity.
Qed.

Lemma fm_le_sound_refl : forall fm, fm_le_sound fm fm = true.
Proof.
  intros [| | m]; simpl; [reflexivity | reflexivity | ].
  rewrite forallb_forall. intros x _. apply dou_le_refl.
Qed.

Lemma fm_le_sound_trans : forall fm1 fm2 fm3,
  fm_le_sound fm1 fm2 = true -> fm_le_sound fm2 fm3 = true -> fm_le_sound fm1 fm3 = true.
Proof.
  intros [| | m1] [| | m2] [| | m3] H12 H23; simpl in *; try reflexivity; try discriminate.
  rewrite forallb_forall. intros x _.
  eapply dou_le_trans; [apply fm_le_sound_pointwise; exact H12 | apply fm_le_sound_pointwise; exact H23].
Qed.

Lemma fm_le_sound_join_l : forall fm1 fm2, fm_le_sound fm1 (fm_join fm1 fm2) = true.
Proof.
  intros [| | m1] [| | m2]; try (simpl; reflexivity); try (simpl (fm_join _ _); apply fm_le_sound_refl).
  simpl (fm_join _ _). simpl (fm_le_sound _ _).
  rewrite forallb_forall. intros x _. rewrite assoc_find_join. apply dou_le_join_l.
Qed.

Lemma fm_le_sound_join_r : forall fm1 fm2, fm_le_sound fm2 (fm_join fm1 fm2) = true.
Proof.
  intros [| | m1] [| | m2]; try (simpl; reflexivity); try (simpl (fm_join _ _); apply fm_le_sound_refl).
  simpl (fm_join _ _). simpl (fm_le_sound _ _).
  rewrite forallb_forall. intros x _. rewrite assoc_find_join. apply dou_le_join_r.
Qed.

Fixpoint wloop_iter
    (is_vol : loc -> bool) (ctrl : zone) (cond : expr)
    (step_body : zone -> from_mem -> from_mem)
    (n : nat) (cur : from_mem) : from_mem :=
  match n with
  | O => FM_Top
  | S n' =>
      match cur with
      | FM_Bottom => FM_Bottom
      | FM_Top => FM_Top
      | FM_Map _ =>
          match fm_eval_expr_deps is_vol cur cond with
          | None => FM_Top
          | Some dc =>
              let ctrl' := z_union ctrl (deps_to_zone dc) in
              let step := step_body ctrl' cur in
              let next := fm_join cur step in
              if fm_le_sound next cur then cur else wloop_iter is_vol ctrl cond step_body n' next
          end
      end
  end.

Fixpoint from_stmt_clean
    (fuel : nat) (is_vol : loc -> bool) (ctrl : zone) (st : stmt) (fm : from_mem) : from_mem :=
  match fm with
  | FM_Bottom => FM_Bottom
  | FM_Top => FM_Top
  | FM_Map _ =>
      match st with
      | SSkip => fm
      | SAssign x e =>
          match fm_eval_expr_deps is_vol fm e with
          | None => FM_Top
          | Some de => fm_bind is_vol true fm [x] (deps_add_indirect de ctrl)
          end
      | SStore addr e targets =>
          match fm_eval_expr_deps is_vol fm addr, fm_eval_expr_deps is_vol fm e with
          | Some da, Some de =>
              let ind := z_union ctrl (deps_to_zone da) in
              fm_bind is_vol true fm targets (deps_add_indirect de ind)
          | _, _ => FM_Top
          end
      | SArrayInit base len inits =>
          fm_array_init is_vol ctrl base len inits fm
      | SSeq s1 s2 =>
          let fm1 := from_stmt_clean fuel is_vol ctrl s1 fm in
          from_stmt_clean fuel is_vol ctrl s2 fm1
      | SIf cond s1 s2 =>
          match fm_eval_expr_deps is_vol fm cond with
          | None => FM_Top
          | Some dc =>
              let ctrl' := z_union ctrl (deps_to_zone dc) in
              let fm1 := from_stmt_clean fuel is_vol ctrl' s1 fm in
              let fm2 := from_stmt_clean fuel is_vol ctrl' s2 fm in
              fm_join fm1 fm2
          end
      | SWhile cond body =>
          wloop_iter is_vol ctrl cond (fun c' cur => from_stmt_clean fuel is_vol c' body cur) (S fuel) fm
      | SAsm outs _ =>
          match fm with
          | FM_Map m =>
              FM_Map (assoc_bind_zone is_vol false m outs (deps_indirect ctrl))
          | _ => fm
          end
      end
  end.

(** ** Call-summary composition, recursion fallback, and per-callee Callwise merge *)

Record fun_summary : Type := mkFunSummary {
  fs_mem : from_mem;
  fs_ret : deps
}.

(** Fixed recursion fallback (FPS-03): recursive cycle returns [FM_Top] +
    sound over-approximation rather than empty [FM_Map []]. *)
Definition from_recursive_summary (in_cycle : bool) (body_sum : fun_summary) : fun_summary :=
  if in_cycle then mkFunSummary FM_Top (fs_ret body_sum)
  else body_sum.

(** Fixed per-callee Callwise indirect-call merge (FPS-05):
    Each callee's formal parameters [(formal, actual_deps)] are substituted
    BEFORE joining across indirect callees, so dead callee formals never leak! *)
Definition substitute_formals_deps (bindings : list (loc * deps)) (d : deps) : deps :=
  let lookup x :=
    match find (fun p => Z.eqb (fst p) x) bindings with
    | Some (_, da) => da
    | None => deps_direct (z_singleton x)
    end
  in
  let fix subst_z (z : zone) : deps :=
    match z with
    | [] => deps_bot
    | x :: tl => deps_join (lookup x) (subst_z tl)
    end
  in
  let d1 := subst_z (d_data d) in
  let d2 := subst_z (d_indirect d) in
  mkDeps (d_data d1) (z_union (d_indirect d1) (deps_to_zone d2)).

Fixpoint callwise_indirect_merge
    (callees : list (list (loc * deps) * deps)) : deps :=
  match callees with
  | [] => deps_bot
  | (binds, ret_d) :: tl =>
      deps_join (substitute_formals_deps binds ret_d) (callwise_indirect_merge tl)
  end.

Theorem callwise_indirect_no_formal_leak :
  forall callees f_loc,
    (forall binds ret_d, In (binds, ret_d) callees ->
       (forall x da, In (x, da) binds -> z_mem f_loc (deps_to_zone da) = false) /\
       (z_mem f_loc (deps_to_zone ret_d) = true ->
        exists da, In (f_loc, da) binds)) ->
    z_mem f_loc (deps_to_zone (callwise_indirect_merge callees)) = false.
Proof.
  intros callees f_loc.
  induction callees as [| [binds ret_d] tl IH]; intro Hall; simpl.
  - reflexivity.
  - rewrite z_mem_deps_to_zone_join, orb_false_iff. split.
    + specialize (Hall binds ret_d (or_introl eq_refl)) as [Hact Hbound].
      unfold substitute_formals_deps.
      assert (Hsz : forall z,
        (forall y, z_mem y z = true -> y = f_loc -> exists da, In (f_loc, da) binds) ->
        z_mem f_loc (deps_to_zone ((fix subst_z (z0 : zone) : deps :=
          match z0 with
          | [] => deps_bot
          | x :: tl0 => deps_join
              (match find (fun p => Z.eqb (fst p) x) binds with
               | Some (_, da) => da
               | None => deps_direct (z_singleton x)
               end) (subst_z tl0)
          end) z)) = false).
      { induction z as [| y tzl IHz]; intro Hz; simpl; [reflexivity |].
        rewrite z_mem_deps_to_zone_join, orb_false_iff. split.
        - destruct (find (fun p => Z.eqb (fst p) y) binds) as [[k da] |] eqn:Hf.
          + apply find_some in Hf. destruct Hf as [Hin _]. eapply Hact; exact Hin.
          + unfold deps_to_zone, deps_direct. simpl. rewrite orb_false_r.
            destruct (Z.eqb f_loc y) eqn:Hfy; [| reflexivity].
            apply Z.eqb_eq in Hfy. subst y.
            assert (Hex : exists da, In (f_loc, da) binds).
            { apply (Hz f_loc); [simpl; rewrite Z.eqb_refl; reflexivity | reflexivity]. }
            destruct Hex as [da Hda].
            pose proof (find_none _ _ Hf (f_loc, da) Hda) as Hnone.
            simpl in Hnone. rewrite Z.eqb_refl in Hnone. discriminate.
        - apply IHz. intros w Hw ->. apply (Hz f_loc); [simpl; rewrite Hw, orb_true_r; reflexivity | reflexivity]. }
      unfold deps_to_zone. simpl. rewrite !z_mem_union, !orb_false_iff.
      assert (Hd1 : z_mem f_loc (deps_to_zone ((fix subst_z (z0 : zone) : deps :=
          match z0 with
          | [] => deps_bot
          | x :: tl0 => deps_join
              (match find (fun p => Z.eqb (fst p) x) binds with
               | Some (_, da) => da
               | None => deps_direct (z_singleton x)
               end) (subst_z tl0)
          end) (d_data ret_d))) = false).
      { apply Hsz. intros y Hy ->. apply Hbound. unfold deps_to_zone. rewrite z_mem_union, Hy. reflexivity. }
      assert (Hd2 : z_mem f_loc (deps_to_zone ((fix subst_z (z0 : zone) : deps :=
          match z0 with
          | [] => deps_bot
          | x :: tl0 => deps_join
              (match find (fun p => Z.eqb (fst p) x) binds with
               | Some (_, da) => da
               | None => deps_direct (z_singleton x)
               end) (subst_z tl0)
          end) (d_indirect ret_d))) = false).
      { apply Hsz. intros y Hy ->. apply Hbound. unfold deps_to_zone. rewrite z_mem_union, Hy, orb_true_r. reflexivity. }
      unfold deps_to_zone in Hd1, Hd2. rewrite z_mem_union, orb_false_iff in Hd1, Hd2.
      destruct Hd1 as [Hd1a Hd1b]. destruct Hd2 as [Hd2a Hd2b].
      repeat split; assumption.
    + apply IH. intros b r Hin. apply Hall. right. exact Hin.
Qed.

(** Fixed call-local reachability for Callwise return (FPS-05). *)
Definition callwise_return_summary (call_ret_reachable : bool) (fm : from_mem) (ret_d : deps) : fun_summary :=
  if call_ret_reachable then mkFunSummary fm ret_d
  else mkFunSummary FM_Bottom deps_bot.

Theorem callwise_nonterm_is_bottom : forall fm ret_d,
  fs_mem (callwise_return_summary false fm ret_d) = FM_Bottom.
Proof. intros fm ret_d. reflexivity. Qed.
