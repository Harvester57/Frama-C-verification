(** * Lifetime: memory-lifetime and indeterminate-memory predicates.

    - Part 1: lifetime of bases ([malloc], [free], scopes), and the
      predicates [\freeable], [\allocable] and [\fresh].  Upstream
      [\freeable{Here}] is [Builtins_malloc.freeable] (builtins_malloc.ml:
      584-599), reached from eval_terms.ml:2716-2718: it reads the
      monotonic set [Dynamic_Alloc_Bases] and never the state.  The
      verified version also reads the lifetime of the base in the state of
      the label.
    - Part 2: [\initialized] and [\dangling] on byte ranges whose cells
      carry the flags of [V_Or_Uninitialized] (uninitialized, escaping
      address), which covers bit-fields, unions and padding at byte
      granularity, with the positive reductions of eval_terms.ml:2350-2370.
    - Part 3: the effect of a [frees] clause on the abstract lifetime.

    Offsets of pointers are [IvalVerified] intervals with congruence. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec.
From LogicEvalExtVerified Require Import ExtCommon.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: lifetime of bases                                                 *)
(** ========================================================================= *)

Inductive bkind : Type := KHeap | KStack | KGlobal.

Definition bkind_eqb (a b : bkind) : bool :=
  match a, b with
  | KHeap, KHeap | KStack, KStack | KGlobal, KGlobal => true
  | _, _ => false
  end.

Lemma bkind_eqb_eq : forall a b, bkind_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; intro; congruence. Qed.

Inductive lifetime : Type :=
| Alive
| Freed
| OutOfScope
| Unallocated.

Definition is_alive (l : lifetime) : bool :=
  match l with Alive => true | _ => false end.

(** A concrete state: kind and lifetime of every base. *)
Record cstate : Type := mk_cstate {
  c_kind : Z -> bkind;
  c_life : Z -> lifetime
}.

(** ACSL [\freeable(p)]: [p] is the start of a live heap block. *)
Definition c_freeable (s : cstate) (b o : Z) : Prop :=
  c_kind s b = KHeap /\ c_life s b = Alive /\ o = 0.

(** ACSL [\allocable(p)]: the block of [p] is not allocated. *)
Definition c_allocable (s : cstate) (b : Z) : Prop :=
  c_life s b <> Alive.

(** ACSL [\fresh{Old,Here}(p, n)]: allocated between the two labels. *)
Definition c_fresh (old here : cstate) (b o : Z) : Prop :=
  c_life old b <> Alive /\ c_life here b = Alive /\ o = 0.

(** Abstract lifetime of a base: may it be alive, may it be dead. *)
Record alife : Type := mk_alife { may_alive : bool; may_dead : bool }.

Record astate : Type := mk_astate {
  a_kind : Z -> bkind;
  a_life : Z -> alife;
  (** [Dynamic_Alloc_Bases]: every base allocated so far, freed or not. *)
  a_alloc : list Z
}.

Definition gamma_state (a : astate) (s : cstate) : Prop :=
  (forall b, c_kind s b = a_kind a b) /\
  (forall b, c_life s b = Alive -> may_alive (a_life a b) = true) /\
  (forall b, c_life s b <> Alive -> may_dead (a_life a b) = true) /\
  (forall b, c_kind s b = KHeap -> c_life s b = Alive -> In b (a_alloc a)).

(** Abstract pointer: bases with an interval of byte offsets. *)
Definition aptr : Type := list (Z * IvalSpec.itv).

Definition gamma_ptr (p : aptr) (b o : Z) : Prop :=
  exists t, In (b, t) p /\ IvalSpec.gamma t o.

Definition itv_is_zero (t : IvalSpec.itv) : bool :=
  match IvalSpec.min t, IvalSpec.max t with
  | Some 0, Some 0 => true
  | _, _ => false
  end.

Definition itv_contains_zero (t : IvalSpec.itv) : bool := IvalSpec.mem 0 t.

Lemma itv_is_zero_sound : forall t o, itv_is_zero t = true -> IvalSpec.gamma t o -> o = 0.
Proof.
  intros [mn mx r m] o H [H1 [H2 _]]. unfold itv_is_zero in H. simpl in *.
  destruct mn as [[| p | p] |], mx as [[| q | q] |]; try discriminate.
  simpl in *. lia.
Qed.

Lemma itv_contains_zero_sound : forall t o,
  itv_contains_zero t = false -> IvalSpec.gamma t o -> o <> 0.
Proof.
  intros t o H Hg ->. unfold itv_contains_zero in H.
  apply IvalSpec.mem_iff in Hg. congruence.
Qed.

Definition result_of (r : bool * bool) : status :=
  match r with
  | (true, true) => STrue
  | (false, true) => SUnknown
  | (false, false) => SFalse
  | (true, false) => STrue
  end.

(** Upstream [Builtins_malloc.freeable]: a base counts when it is in
    [Dynamic_Alloc_Bases] and is a heap base. *)
Definition freeable_step_upstream (a : astate) (bt : Z * IvalSpec.itv) (acc : bool * bool) : bool * bool :=
  let (b, t) := bt in
  let (all_ok, one_ok) := acc in
  if bkind_eqb (a_kind a b) KHeap && existsb (Z.eqb b) (a_alloc a) then
    (all_ok && itv_is_zero t, one_ok || itv_contains_zero t)
  else (false, one_ok).

Definition freeable_upstream (a : astate) (p : aptr) : status :=
  result_of (fold_right (freeable_step_upstream a) (true, false) p).

(** Verified: the base must also be alive in the state of the label;
    [all_ok] needs it surely alive, [one_ok] possibly alive. *)
Definition freeable_step (a : astate) (bt : Z * IvalSpec.itv) (acc : bool * bool) : bool * bool :=
  let (b, t) := bt in
  let (all_ok, one_ok) := acc in
  let l := a_life a b in
  if bkind_eqb (a_kind a b) KHeap && existsb (Z.eqb b) (a_alloc a) && may_alive l then
    (all_ok && itv_is_zero t && negb (may_dead l), one_ok || itv_contains_zero t)
  else (false, one_ok).

Definition freeable_fixed (a : astate) (p : aptr) : status :=
  result_of (fold_right (freeable_step a) (true, false) p).

Lemma freeable_fold_all : forall a p,
  fst (fold_right (freeable_step a) (true, false) p) = true ->
  forall b t, In (b, t) p ->
    a_kind a b = KHeap /\ may_dead (a_life a b) = false /\ itv_is_zero t = true.
Proof.
  intros a p. induction p as [| [b0 t0] p IH]; simpl; intros H b t Hin; [contradiction |].
  destruct (fold_right (freeable_step a) (true, false) p) as [all one] eqn:E.
  simpl in H.
  destruct (bkind_eqb (a_kind a b0) KHeap && existsb (Z.eqb b0) (a_alloc a) && may_alive (a_life a b0)) eqn:C;
    simpl in H; [| discriminate].
  apply andb_true_iff in H as [H Hd]. apply andb_true_iff in H as [Hall Hz].
  apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [Ck _].
  apply bkind_eqb_eq in Ck.
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst. split; [exact Ck | split; [destruct (may_dead _); [discriminate | reflexivity] | exact Hz]].
  - apply IH; [exact Hall | exact Hin].
Qed.

Lemma freeable_fold_one : forall a p,
  snd (fold_right (freeable_step a) (true, false) p) = false ->
  forall b t, In (b, t) p ->
    bkind_eqb (a_kind a b) KHeap && existsb (Z.eqb b) (a_alloc a) && may_alive (a_life a b) = false
    \/ itv_contains_zero t = false.
Proof.
  intros a p. induction p as [| [b0 t0] p IH]; simpl; intros H b t Hin; [contradiction |].
  destruct (fold_right (freeable_step a) (true, false) p) as [all one] eqn:E.
  simpl in IH.
  destruct (bkind_eqb (a_kind a b0) KHeap && existsb (Z.eqb b0) (a_alloc a) && may_alive (a_life a b0)) eqn:C;
    simpl in H.
  - apply orb_false_iff in H as [Ho Hz].
    destruct Hin as [Heq | Hin]; [inversion Heq; subst; right; exact Hz | apply IH; assumption].
  - destruct Hin as [Heq | Hin]; [inversion Heq; subst; left; exact C | apply IH; assumption].
Qed.

Definition ptr_set (s : cstate) (a : astate) (p : aptr) : Z * Z -> Prop :=
  fun bo => gamma_state a s /\ gamma_ptr p (fst bo) (snd bo).

Theorem freeable_fixed_sound : forall a s p,
  status_sound (ptr_set s a p) (fun bo => c_freeable s (fst bo) (snd bo)) (freeable_fixed a p).
Proof.
  intros a s p. unfold freeable_fixed.
  pose proof (freeable_fold_all a p) as Hall.
  pose proof (freeable_fold_one a p) as Hone.
  destruct (fold_right (freeable_step a) (true, false) p) as [all one]; simpl in *.
  destruct all, one; simpl; auto.
  - intros [b o] [Hs [t [Hin Ht]]]. simpl in *.
    destruct (Hall eq_refl b t Hin) as [Hk [Hd Hz]].
    destruct Hs as [Hsk [Hsa [Hsd _]]].
    split; [rewrite Hsk; exact Hk |]. split.
    + destruct (c_life s b) eqn:L; try reflexivity;
        rewrite (Hsd b ltac:(rewrite L; discriminate)) in Hd; discriminate.
    + exact (itv_is_zero_sound t o Hz Ht).
  - intros [b o] [Hs [t [Hin Ht]]]. simpl in *.
    destruct (Hall eq_refl b t Hin) as [Hk [Hd Hz]].
    destruct Hs as [Hsk [Hsa [Hsd _]]].
    split; [rewrite Hsk; exact Hk |]. split.
    + destruct (c_life s b) eqn:L; try reflexivity;
        rewrite (Hsd b ltac:(rewrite L; discriminate)) in Hd; discriminate.
    + exact (itv_is_zero_sound t o Hz Ht).
  - intros [b o] [Hs [t [Hin Ht]]] [Hk [Hl Ho]]. simpl in *.
    destruct Hs as [Hsk [Hsa [Hsd Hsal]]].
    destruct (Hone eq_refl b t Hin) as [C | C].
    + rewrite <- Hsk, Hk in C. simpl in C.
      assert (Hin' : existsb (Z.eqb b) (a_alloc a) = true).
      { apply existsb_exists. exists b. split; [exact (Hsal b Hk Hl) | apply Z.eqb_refl]. }
      rewrite Hin', (Hsa b Hl) in C. discriminate.
    + exact (itv_contains_zero_sound t o C Ht Ho).
Qed.

(** [\allocable] and [\fresh] from the abstract lifetime. *)
Definition allocable_fixed (a : astate) (bs : list Z) : status :=
  if forallb (fun b => negb (may_alive (a_life a b))) bs then STrue
  else if forallb (fun b => negb (may_dead (a_life a b))) bs then
    (match bs with [] => STrue | _ => SFalse end)
  else SUnknown.

Theorem allocable_fixed_sound : forall a s bs,
  status_sound (fun b => gamma_state a s /\ In b bs) (fun b => c_allocable s b) (allocable_fixed a bs).
Proof.
  intros a s bs. unfold allocable_fixed.
  destruct (forallb (fun b => negb (may_alive (a_life a b))) bs) eqn:E1.
  - simpl. intros b [[_ [Ha _]] Hin] Hl.
    rewrite forallb_forall in E1. specialize (E1 b Hin).
    rewrite (Ha b Hl) in E1. discriminate.
  - destruct (forallb (fun b => negb (may_dead (a_life a b))) bs) eqn:E2; [| exact I].
    destruct bs as [| b0 bs'].
    + simpl. intros b [_ []].
    + simpl. intros b [[_ [_ [Hd _]]] Hin] Hn.
      rewrite forallb_forall in E2. specialize (E2 b Hin).
      rewrite (Hd b Hn) in E2. discriminate.
Qed.

Definition fresh_fixed (old here : astate) (b : Z) : status :=
  let lo := a_life old b in
  let lh := a_life here b in
  if negb (may_alive lo) && negb (may_dead lh) then STrue
  else if negb (may_dead lo) || negb (may_alive lh) then SFalse
  else SUnknown.

Theorem fresh_fixed_sound : forall old here so sh b,
  gamma_state old so -> gamma_state here sh ->
  status_sound (fun o => o = 0) (fun o => c_fresh so sh b o) (fresh_fixed old here b).
Proof.
  intros old here so sh b [_ [Hoa [Hod _]]] [_ [Hha [Hhd _]]]. unfold fresh_fixed.
  destruct (negb (may_alive (a_life old b)) && negb (may_dead (a_life here b))) eqn:E1.
  - apply andb_true_iff in E1 as [E1 E2]. apply negb_true_iff in E1, E2.
    simpl. intros o Ho. split; [| split; [| exact Ho]].
    + intro Hl. rewrite (Hoa b Hl) in E1. discriminate.
    + destruct (c_life sh b) eqn:L; try reflexivity;
        rewrite (Hhd b ltac:(rewrite L; discriminate)) in E2; discriminate.
  - destruct (negb (may_dead (a_life old b)) || negb (may_alive (a_life here b))) eqn:E2; [| exact I].
    simpl. intros o _ [Hl1 [Hl2 _]].
    apply orb_true_iff in E2 as [E | E]; apply negb_true_iff in E.
    + rewrite (Hod b Hl1) in E. discriminate.
    + rewrite (Hha b Hl2) in E. discriminate.
Qed.

(** ========================================================================= *)
(** Part 2: indeterminate bytes, [\initialized] and [\dangling]               *)
(** ========================================================================= *)

(** Concrete byte: a value, an uninitialized byte, or a byte of a pointer
    to a dead object (an escaping address). *)
Inductive cbyte : Type :=
| BVal (v : Z)
| BUninit
| BEscaping.

(** Abstract byte, as a [V_Or_Uninitialized] cell: whether it may hold a
    value, may be uninitialized, may hold an escaping address. *)
Record abyte : Type := mk_abyte { ab_val : bool; ab_uninit : bool; ab_esc : bool }.

Definition gamma_byte (a : abyte) (c : cbyte) : Prop :=
  match c with
  | BVal _ => ab_val a = true
  | BUninit => ab_uninit a = true
  | BEscaping => ab_esc a = true
  end.

Definition c_init (c : cbyte) : Prop := c <> BUninit.
Definition c_dangling (c : cbyte) : Prop := c = BEscaping.

Definition gamma_bytes (a : list abyte) (c : list cbyte) : Prop := Forall2 gamma_byte a c.

(** [\initialized(p + (0 .. n-1))] on a byte range (bit-fields, unions
    and padding are read through their bytes). *)
Definition a_initialized (bs : list abyte) : status :=
  if forallb (fun b => negb (ab_uninit b)) bs then STrue
  else if existsb (fun b => ab_uninit b && negb (ab_val b) && negb (ab_esc b)) bs then SFalse
  else SUnknown.

Definition c_all_init (c : list cbyte) : Prop := Forall c_init c.
Definition c_all_dangling (c : list cbyte) : Prop := Forall c_dangling c.

Theorem a_initialized_sound : forall bs,
  status_sound (gamma_bytes bs) c_all_init (a_initialized bs).
Proof.
  intros bs. unfold a_initialized.
  destruct (forallb (fun b => negb (ab_uninit b)) bs) eqn:E1.
  - simpl. intros c Hg. unfold c_all_init.
    induction Hg as [| ab cb al cl Hac Hl IH]; constructor.
    + simpl in E1. apply andb_true_iff in E1 as [Ea _].
      intro Hc. subst cb. simpl in Hac. rewrite Hac in Ea. discriminate.
    + simpl in E1. apply andb_true_iff in E1 as [_ El]. exact (IH El).
  - destruct (existsb (fun b => ab_uninit b && negb (ab_val b) && negb (ab_esc b)) bs) eqn:E2; [| exact I].
    simpl. intros c Hg Hall. unfold c_all_init in Hall. clear E1.
    induction Hg as [| ab cb al cl Hac Hl IH]; [discriminate |].
    inversion Hall as [| x y Hi Hr]; subst.
    simpl in E2. apply orb_true_iff in E2 as [E | E].
    + apply andb_true_iff in E as [E Ee]. apply andb_true_iff in E as [_ Ev].
      apply negb_true_iff in Ev, Ee.
      destruct cb; simpl in Hac; try congruence; exfalso; apply Hi; reflexivity.
    + exact (IH E Hr).
Qed.

(** [\dangling(p)] on the bytes of a pointer. *)
Definition a_dangling (bs : list abyte) : status :=
  match bs with
  | [] => STrue
  | _ =>
      if forallb (fun b => ab_esc b && negb (ab_val b) && negb (ab_uninit b)) bs then STrue
      else if existsb (fun b => negb (ab_esc b)) bs then SFalse
      else SUnknown
  end.

Theorem a_dangling_sound : forall bs,
  status_sound (gamma_bytes bs) c_all_dangling (a_dangling bs).
Proof.
  intros bs.
  assert (Htrue : forallb (fun b => ab_esc b && negb (ab_val b) && negb (ab_uninit b)) bs = true ->
                  forall c, gamma_bytes bs c -> c_all_dangling c).
  { intros E c Hg. unfold c_all_dangling.
    induction Hg as [| ab cb al cl Hac Hl IH]; constructor.
    - simpl in E. apply andb_true_iff in E as [Ea _].
      apply andb_true_iff in Ea as [Ea Eu]. apply andb_true_iff in Ea as [_ Ev].
      apply negb_true_iff in Ev, Eu.
      destruct cb; simpl in Hac; congruence.
    - simpl in E. apply andb_true_iff in E as [_ El]. exact (IH El). }
  assert (Hfalse : existsb (fun b => negb (ab_esc b)) bs = true ->
                   forall c, gamma_bytes bs c -> ~ c_all_dangling c).
  { clear Htrue. intros E c Hg Hall. unfold c_all_dangling in Hall.
    induction Hg as [| ab cb al cl Hac Hl IH]; [discriminate |].
    inversion Hall as [| x y Hd Hr]; subst.
    simpl in E. apply orb_true_iff in E as [E | E].
    - apply negb_true_iff in E. unfold c_dangling in Hd. subst cb. simpl in Hac. congruence.
    - exact (IH E Hr). }
  unfold a_dangling. destruct bs as [| b0 bs'].
  - simpl. intros c Hg. inversion Hg. constructor.
  - destruct (forallb _ (b0 :: bs')) eqn:E1; [exact (Htrue eq_refl) |].
    destruct (existsb _ (b0 :: bs')) eqn:E2; [exact (Hfalse eq_refl) | exact I].
Qed.

(** Positive reductions (eval_terms.ml:2350-2370): [\initialized] removes
    the uninitialized flag, [\dangling] keeps only the escaping one; a
    byte left with no possible content makes the state bottom. *)
Definition reduce_byte_init (b : abyte) : option abyte :=
  if ab_val b || ab_esc b then Some (mk_abyte (ab_val b) false (ab_esc b)) else None.

Definition reduce_byte_dangling (b : abyte) : option abyte :=
  if ab_esc b then Some (mk_abyte false false true) else None.

Fixpoint map_opt (f : abyte -> option abyte) (l : list abyte) : option (list abyte) :=
  match l with
  | [] => Some []
  | x :: r =>
      match f x, map_opt f r with
      | Some y, Some r' => Some (y :: r')
      | _, _ => None
      end
  end.

Theorem reduce_initialized_sound : forall bs c,
  gamma_bytes bs c -> c_all_init c ->
  exists bs', map_opt reduce_byte_init bs = Some bs' /\ gamma_bytes bs' c.
Proof.
  intros bs c Hg Hi. unfold c_all_init in Hi.
  induction Hg as [| a x al cl Hax Hl IH]; [exists []; split; [reflexivity | constructor] |].
  inversion Hi as [| y z Hy Hz]; subst.
  destruct (IH Hz) as [bs' [E Hg']].
  simpl. rewrite E. unfold reduce_byte_init.
  destruct x as [v | | ]; simpl in Hax.
  - rewrite Hax. simpl. eexists; split; [reflexivity | constructor; [simpl; first [reflexivity | exact Hax] | exact Hg']].
  - exfalso. apply Hy. reflexivity.
  - rewrite Hax, orb_true_r.
    eexists; split; [reflexivity | constructor; [simpl; first [reflexivity | exact Hax] | exact Hg']].
Qed.

Theorem reduce_dangling_sound : forall bs c,
  gamma_bytes bs c -> c_all_dangling c ->
  exists bs', map_opt reduce_byte_dangling bs = Some bs' /\ gamma_bytes bs' c.
Proof.
  intros bs c Hg Hd. unfold c_all_dangling in Hd.
  induction Hg as [| a x al cl Hax Hl IH]; [exists []; split; [reflexivity | constructor] |].
  inversion Hd as [| y z Hy Hz]; subst.
  destruct (IH Hz) as [bs' [E Hg']].
  unfold c_dangling in Hy. subst x. simpl in Hax. simpl. rewrite E.
  unfold reduce_byte_dangling. rewrite Hax.
  eexists; split; [reflexivity | constructor; [reflexivity | exact Hg']].
Qed.

(** ========================================================================= *)
(** Part 3: [frees] clauses                                                   *)
(** ========================================================================= *)

(** A [frees p] clause of a callee whose body is not analyzed: every base
    [p] may point to may be dead after the call; the base is surely dead
    only when it is the only one. *)
Definition apply_frees (a : astate) (bs : list Z) : astate :=
  mk_astate (a_kind a)
    (fun b =>
       if existsb (Z.eqb b) bs then
         mk_alife (may_alive (a_life a b) && negb (match bs with [_] => true | _ => false end)) true
       else a_life a b)
    (a_alloc a).

(** The post-state frees at most one of the bases (the one [p] points
    to); every other base keeps its lifetime. *)
Definition frees_post (s s' : cstate) (bs : list Z) : Prop :=
  (forall b, c_kind s' b = c_kind s b) /\
  (forall b, ~ In b bs -> c_life s' b = c_life s b) /\
  (forall b, In b bs -> c_life s' b = c_life s b \/ c_life s' b = Freed) /\
  (match bs with [b0] => c_life s' b0 = Freed | _ => True end).

Theorem apply_frees_sound : forall a s s' bs,
  gamma_state a s -> frees_post s s' bs -> gamma_state (apply_frees a bs) s'.
Proof.
  intros a s s' bs [Hk [Ha [Hd Hal]]] [Pk [Pout [Pin Pone]]].
  unfold apply_frees, gamma_state; simpl.
  split; [intro b; rewrite Pk; apply Hk |].
  split; [| split].
  - intros b Hl. destruct (existsb (Z.eqb b) bs) eqn:E.
    + simpl. apply existsb_exists in E as [b' [Hin Hb]]. apply Z.eqb_eq in Hb. subst b'.
      destruct bs as [| b0 [| b1 r]].
      * contradiction.
      * simpl in Pone. destruct Hin as [-> | []]. rewrite Pone in Hl. discriminate.
      * rewrite andb_true_r.
        destruct (Pin b Hin) as [E1 | E1]; [rewrite E1 in Hl; exact (Ha b Hl) | rewrite E1 in Hl; discriminate].
    + assert (Hn : ~ In b bs).
      { intro Hin. assert (existsb (Z.eqb b) bs = true) by
          (apply existsb_exists; exists b; split; [exact Hin | apply Z.eqb_refl]). congruence. }
      rewrite (Pout b Hn) in Hl. exact (Ha b Hl).
  - intros b Hl. destruct (existsb (Z.eqb b) bs) eqn:E; [reflexivity |].
    assert (Hn : ~ In b bs).
    { intro Hin. assert (existsb (Z.eqb b) bs = true) by
        (apply existsb_exists; exists b; split; [exact Hin | apply Z.eqb_refl]). congruence. }
    rewrite (Pout b Hn) in Hl. exact (Hd b Hl).
  - intros b Hkd Hl. rewrite Pk in Hkd.
    destruct (In_dec Z.eq_dec b bs) as [Hin | Hn].
    + destruct (Pin b Hin) as [E1 | E1]; [rewrite E1 in Hl; exact (Hal b Hkd Hl) | rewrite E1 in Hl; discriminate].
    + rewrite (Pout b Hn) in Hl. exact (Hal b Hkd Hl).
Qed.
