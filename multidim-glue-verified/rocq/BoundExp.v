From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalArith.
From MultidimVerified Require Import MultidimTypes Segmentation.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** BoundExp and CellOracle: verified linear C index expressions, total       *)
(** oracle evaluation, variable-dependency extraction, and unsigned           *)
(** wraparound guards.                                                        *)
(**                                                                           *)
(** Mirrors Frama-C 34.0~beta                                                 *)
(** [src/plugins/eva/domains/multidim/cell_oracle.ml] and [Bound.linearity],  *)
(** [Bound.of_exp] in [segmentation.ml], fixing:                              *)
(** - [oracle_addrof_crash]: [co_eval_exp] is total (returns [IvalSpec.top]   *)
(**   on address and unsupported expressions instead of [Self.fatal]);        *)
(** - [linearity_addrof]: [be_linearity] and [be_vars] inspect index          *)
(**   subexpressions inside [AddrOf]/[StartOf]/[AddrDiff];                    *)
(** - [bound_unsigned_wrap] and [incr_unsigned_wrap]: [guard_no_wrap],        *)
(**   [bound_of_exp_guarded], and [incr_of_exp_guarded] require the oracle    *)
(**   to prove absence of unsigned wraparound before emitting a symbolic      *)
(**   bound or linear increment.                                              *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Integer arithmetic types and wraparound semantics                      *)
(** ------------------------------------------------------------------------- *)

Inductive ityp : Type :=
| IUnbounded
| ISigned (bits : Z)
| IUnsigned (bits : Z).

Definition c_unsigned (bits v : Z) : Z := v mod (2 ^ bits).

Definition ityp_eval (ty : ityp) (v : Z) : Z :=
  match ty with
  | IUnbounded => v
  | ISigned _ => v
  | IUnsigned bits => if Z.ltb 0 bits then c_unsigned bits v else v
  end.

Lemma ityp_eval_unsigned_no_wrap : forall bits v,
  0 < bits -> 0 <= v -> v < 2 ^ bits ->
  ityp_eval (IUnsigned bits) v = v.
Proof.
  intros bits v Hpos Hlo Hhi. unfold ityp_eval, c_unsigned.
  destruct (Z.ltb_spec 0 bits); [| lia].
  apply Z.mod_small. lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Linear C index expression AST                                          *)
(** ------------------------------------------------------------------------- *)

Unset Elimination Schemes.
Inductive bexp : Type :=
| BEConst (c : Z)
| BEVar (x : var_id)
| BENeg (ty : ityp) (e : bexp)
| BEAdd (ty : ityp) (e1 e2 : bexp)
| BESub (ty : ityp) (e1 e2 : bexp)
| BEAddrOf (b : base_id) (idxs : list bexp)
| BEStartOf (b : base_id) (idxs : list bexp)
| BEAddrDiff (b : base_id) (idxs1 idxs2 : list bexp)
| BECast (ty : ityp) (e : bexp)
| BEOther (vars : list var_id).
Set Elimination Schemes.

Fixpoint list_sum (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: q => x + list_sum q
  end.

(** Concrete integer evaluation of a [bexp] in environment [e].
    [BEAddrOf b idxs] and [BEStartOf b idxs] depend on the base and the
    evaluated index subexpressions; [BEAddrDiff b idxs1 idxs2] models
    pointer subtraction [&b[idxs1] - &b[idxs2]]. *)
Fixpoint be_eval (e : env) (ex : bexp) : Z :=
  match ex with
  | BEConst c => c
  | BEVar x => e x
  | BENeg ty a => ityp_eval ty (- be_eval e a)
  | BEAdd ty a b => ityp_eval ty (be_eval e a + be_eval e b)
  | BESub ty a b => ityp_eval ty (be_eval e a - be_eval e b)
  | BEAddrOf b idxs => b + list_sum (map (be_eval e) idxs)
  | BEStartOf b idxs => b + list_sum (map (be_eval e) idxs)
  | BEAddrDiff _ idxs1 idxs2 =>
    list_sum (map (be_eval e) idxs1) - list_sum (map (be_eval e) idxs2)
  | BECast ty a => ityp_eval ty (be_eval e a)
  | BEOther _ => 0
  end.

(** Structural induction principle for [bexp] (needed because of [list bexp]). *)
Lemma bexp_ind_full : forall (P : bexp -> Prop),
  (forall c, P (BEConst c)) ->
  (forall x, P (BEVar x)) ->
  (forall ty a, P a -> P (BENeg ty a)) ->
  (forall ty a b, P a -> P b -> P (BEAdd ty a b)) ->
  (forall ty a b, P a -> P b -> P (BESub ty a b)) ->
  (forall b idxs, Forall P idxs -> P (BEAddrOf b idxs)) ->
  (forall b idxs, Forall P idxs -> P (BEStartOf b idxs)) ->
  (forall b idxs1 idxs2, Forall P idxs1 -> Forall P idxs2 -> P (BEAddrDiff b idxs1 idxs2)) ->
  (forall ty a, P a -> P (BECast ty a)) ->
  (forall vars, P (BEOther vars)) ->
  forall ex, P ex.
Proof.
  intros P Hc Hv Hneg Hadd Hsub Haddr Hstart Hdiff Hcast Hoth.
  fix IH 1.
  intros ex. destruct ex.
  - apply Hc.
  - apply Hv.
  - apply Hneg, IH.
  - apply Hadd; apply IH.
  - apply Hsub; apply IH.
  - apply Haddr. induction idxs as [|h t IHl]; [constructor | constructor; [apply IH | exact IHl]].
  - apply Hstart. induction idxs as [|h t IHl]; [constructor | constructor; [apply IH | exact IHl]].
  - apply Hdiff.
    + induction idxs1 as [|h t IHl]; [constructor | constructor; [apply IH | exact IHl]].
    + induction idxs2 as [|h t IHl]; [constructor | constructor; [apply IH | exact IHl]].
  - apply Hcast, IH.
  - apply Hoth.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Variable-dependency extraction ([be_vars]) and linearity               *)
(** ------------------------------------------------------------------------- *)

Fixpoint be_vars (ex : bexp) : list var_id :=
  match ex with
  | BEConst _ => []
  | BEVar x => [x]
  | BENeg _ a => be_vars a
  | BEAdd _ a b => be_vars a ++ be_vars b
  | BESub _ a b => be_vars a ++ be_vars b
  | BEAddrOf _ idxs => flat_map be_vars idxs
  | BEStartOf _ idxs => flat_map be_vars idxs
  | BEAddrDiff _ idxs1 idxs2 => flat_map be_vars idxs1 ++ flat_map be_vars idxs2
  | BECast _ a => be_vars a
  | BEOther vs => vs
  end.

Lemma zmem_in_iff : forall x l, zmem x l = true <-> In x l.
Proof.
  intros x l. induction l as [|h t IH]; simpl.
  - split; [discriminate | contradiction].
  - rewrite orb_true_iff, Z.eqb_eq, IH.
    split; intros [H|H]; [left; exact H | right; exact H | left; exact H | right; exact H].
Qed.

Lemma list_sum_map_ext : forall (e e' : env) idxs,
  Forall (fun a => (forall y, In y (be_vars a) -> e' y = e y) -> be_eval e' a = be_eval e a) idxs ->
  (forall y, In y (flat_map be_vars idxs) -> e' y = e y) ->
  list_sum (map (be_eval e') idxs) = list_sum (map (be_eval e) idxs).
Proof.
  intros e e' idxs HF. induction HF as [|a t Ha Ht IH]; intros Heq; simpl in *; [reflexivity |].
  f_equal.
  - apply Ha. intros y Hy. apply Heq. rewrite in_app_iff. left. exact Hy.
  - apply IH. intros y Hy. apply Heq. rewrite in_app_iff. right. exact Hy.
Qed.

Theorem be_vars_sound : forall (e e' : env) ex,
  (forall y, In y (be_vars ex) -> e' y = e y) ->
  be_eval e' ex = be_eval e ex.
Proof.
  intros e e' ex. induction ex using bexp_ind_full; intros Heq; simpl in *.
  - reflexivity.
  - apply Heq. left. reflexivity.
  - f_equal. f_equal. apply IHex. exact Heq.
  - f_equal. f_equal.
    + apply IHex1. intros y Hy. apply Heq. rewrite in_app_iff. left. exact Hy.
    + apply IHex2. intros y Hy. apply Heq. rewrite in_app_iff. right. exact Hy.
  - f_equal. f_equal.
    + apply IHex1. intros y Hy. apply Heq. rewrite in_app_iff. left. exact Hy.
    + apply IHex2. intros y Hy. apply Heq. rewrite in_app_iff. right. exact Hy.
  - f_equal. apply list_sum_map_ext; assumption.
  - f_equal. apply list_sum_map_ext; assumption.
  - f_equal.
    + apply list_sum_map_ext; [exact H |].
      intros y Hy. apply Heq. rewrite in_app_iff. left. exact Hy.
    + apply list_sum_map_ext; [exact H0 |].
      intros y Hy. apply Heq. rewrite in_app_iff. right. exact Hy.
  - f_equal. apply IHex. exact Heq.
  - reflexivity.
Qed.

(** Linearity extraction: returns [Some k] when [ex] is guaranteed affine in
    [x] with coefficient [k] (including inside [AddrOf]/[StartOf]/[AddrDiff]),
    and [None] when [x] occurs nonlinearly or under an unsigned wraparound
    operator. *)
Fixpoint be_linearity (x : var_id) (ex : bexp) : option Z :=
  let fix lin_list (l : list bexp) : option Z :=
    match l with
    | [] => Some 0
    | h :: t =>
      match be_linearity x h, lin_list t with
      | Some l1, Some l2 => Some (l1 + l2)
      | _, _ => None
      end
    end
  in
  match ex with
  | BEConst _ => Some 0
  | BEVar y => Some (if Z.eqb y x then 1 else 0)
  | BENeg (IUnsigned _) a =>
    if zmem x (be_vars a) then None else Some 0
  | BENeg _ a =>
    match be_linearity x a with
    | Some l => Some (- l)
    | None => None
    end
  | BEAdd (IUnsigned _) a b =>
    if zmem x (be_vars a) || zmem x (be_vars b) then None else Some 0
  | BEAdd _ a b =>
    match be_linearity x a, be_linearity x b with
    | Some l1, Some l2 => Some (l1 + l2)
    | _, _ => None
    end
  | BESub (IUnsigned _) a b =>
    if zmem x (be_vars a) || zmem x (be_vars b) then None else Some 0
  | BESub _ a b =>
    match be_linearity x a, be_linearity x b with
    | Some l1, Some l2 => Some (l1 - l2)
    | _, _ => None
    end
  | BEAddrOf _ idxs => lin_list idxs
  | BEStartOf _ idxs => lin_list idxs
  | BEAddrDiff _ idxs1 idxs2 =>
    match lin_list idxs1, lin_list idxs2 with
    | Some l1, Some l2 => Some (l1 - l2)
    | _, _ => None
    end
  | BECast (IUnsigned _) a =>
    if zmem x (be_vars a) then None else Some 0
  | BECast _ a => be_linearity x a
  | BEOther vs =>
    if zmem x vs then None else Some 0
  end.

Fixpoint be_linearity_list (x : var_id) (l : list bexp) : option Z :=
  match l with
  | [] => Some 0
  | h :: t =>
    match be_linearity x h, be_linearity_list x t with
    | Some l1, Some l2 => Some (l1 + l2)
    | _, _ => None
    end
  end.

Lemma be_linearity_list_sound : forall x e e' d idxs k,
  env_incr e e' x (Some d) ->
  Forall (fun a => forall k', be_linearity x a = Some k' ->
            be_eval e' a = be_eval e a + k' * d) idxs ->
  be_linearity_list x idxs = Some k ->
  list_sum (map (be_eval e') idxs) = list_sum (map (be_eval e) idxs) + k * d.
Proof.
  intros x e e' d idxs k He HF. revert k.
  induction HF as [|a t Ha Ht IH]; intros k Hlin; simpl in *.
  - inversion Hlin. subst. lia.
  - destruct (be_linearity x a) as [l1|] eqn:E1; [| discriminate].
    destruct (be_linearity_list x t) as [l2|] eqn:E2; [| discriminate].
    inversion Hlin. subst k.
    rewrite (Ha l1 eq_refl), (IH l2 eq_refl). ring.
Qed.

Lemma be_linearity_list_eq : forall x l,
  be_linearity x (BEAddrOf 0 l) = be_linearity_list x l.
Proof.
  intros x l. induction l as [|h t IH]; simpl; [reflexivity |].
  destruct (be_linearity x h) as [l1|]; [| reflexivity].
  simpl in IH. rewrite IH. reflexivity.
Qed.

Lemma be_linearity_start_eq : forall x l,
  be_linearity x (BEStartOf 0 l) = be_linearity_list x l.
Proof.
  intros x l. induction l as [|h t IH]; simpl; [reflexivity |].
  destruct (be_linearity x h) as [l1|]; [| reflexivity].
  simpl in IH. rewrite IH. reflexivity.
Qed.

Lemma be_linearity_diff_eq : forall x b l1 l2,
  be_linearity x (BEAddrDiff b l1 l2) =
  match be_linearity_list x l1, be_linearity_list x l2 with
  | Some k1, Some k2 => Some (k1 - k2)
  | _, _ => None
  end.
Proof.
  intros x b l1 l2.
  assert (H1 : (fix lin_list (l : list bexp) : option Z :=
                  match l with
                  | [] => Some 0
                  | h :: t =>
                    match be_linearity x h, lin_list t with
                    | Some a, Some b0 => Some (a + b0)
                    | _, _ => None
                    end
                  end) l1 = be_linearity_list x l1).
  { induction l1 as [|h t IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
  assert (H2 : (fix lin_list (l : list bexp) : option Z :=
                  match l with
                  | [] => Some 0
                  | h :: t =>
                    match be_linearity x h, lin_list t with
                    | Some a, Some b0 => Some (a + b0)
                    | _, _ => None
                    end
                  end) l2 = be_linearity_list x l2).
  { induction l2 as [|h t IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
  simpl. rewrite H1, H2. reflexivity.
Qed.

Lemma be_eval_unchanged_not_in : forall x e e' d a,
  env_incr e e' x (Some d) ->
  zmem x (be_vars a) = false ->
  be_eval e' a = be_eval e a.
Proof.
  intros x e e' d a [Hother _] Hnot.
  apply be_vars_sound. intros y Hy. apply Hother.
  intros Hyx. subst y. apply zmem_in_iff in Hy. rewrite Hy in Hnot. discriminate.
Qed.

Theorem be_linearity_sound : forall x ex e e' d k,
  env_incr e e' x (Some d) ->
  be_linearity x ex = Some k ->
  be_eval e' ex = be_eval e ex + k * d.
Proof.
  intros x ex e e' d.
  induction ex using bexp_ind_full; intros k He Hlin; simpl in *.
  - inversion Hlin. subst. lia.
  - inversion Hlin. subst. destruct He as [Hother Hx].
    destruct (Z.eqb_spec x0 x) as [Heq|Hne].
    + subst x0. rewrite Hx. lia.
    + rewrite (Hother x0 Hne). lia.
  - destruct ty as [|bits|bits]; simpl in *.
    + destruct (be_linearity x ex) as [l|] eqn:El; [| discriminate].
      inversion Hlin. subst k. rewrite (IHex l He eq_refl). ring.
    + destruct (be_linearity x ex) as [l|] eqn:El; [| discriminate].
      inversion Hlin. subst k. rewrite (IHex l He eq_refl). ring.
    + destruct (zmem x (be_vars ex)) eqn:Ez; [discriminate |].
      inversion Hlin. subst k.
      rewrite (be_eval_unchanged_not_in x e e' d ex He Ez). lia.
  - destruct ty as [|bits|bits]; simpl in *.
    + destruct (be_linearity x ex1) as [l1|] eqn:E1; [| discriminate].
      destruct (be_linearity x ex2) as [l2|] eqn:E2; [| discriminate].
      inversion Hlin. subst k.
      rewrite (IHex1 l1 He eq_refl), (IHex2 l2 He eq_refl). ring.
    + destruct (be_linearity x ex1) as [l1|] eqn:E1; [| discriminate].
      destruct (be_linearity x ex2) as [l2|] eqn:E2; [| discriminate].
      inversion Hlin. subst k.
      rewrite (IHex1 l1 He eq_refl), (IHex2 l2 He eq_refl). ring.
    + destruct (zmem x (be_vars ex1)) eqn:Ez1; simpl in Hlin; [discriminate |].
      destruct (zmem x (be_vars ex2)) eqn:Ez2; simpl in Hlin; [discriminate |].
      inversion Hlin. subst k.
      rewrite (be_eval_unchanged_not_in x e e' d ex1 He Ez1).
      rewrite (be_eval_unchanged_not_in x e e' d ex2 He Ez2). lia.
  - destruct ty as [|bits|bits]; simpl in *.
    + destruct (be_linearity x ex1) as [l1|] eqn:E1; [| discriminate].
      destruct (be_linearity x ex2) as [l2|] eqn:E2; [| discriminate].
      inversion Hlin. subst k.
      rewrite (IHex1 l1 He eq_refl), (IHex2 l2 He eq_refl). ring.
    + destruct (be_linearity x ex1) as [l1|] eqn:E1; [| discriminate].
      destruct (be_linearity x ex2) as [l2|] eqn:E2; [| discriminate].
      inversion Hlin. subst k.
      rewrite (IHex1 l1 He eq_refl), (IHex2 l2 He eq_refl). ring.
    + destruct (zmem x (be_vars ex1)) eqn:Ez1; simpl in Hlin; [discriminate |].
      destruct (zmem x (be_vars ex2)) eqn:Ez2; simpl in Hlin; [discriminate |].
      inversion Hlin. subst k.
      rewrite (be_eval_unchanged_not_in x e e' d ex1 He Ez1).
      rewrite (be_eval_unchanged_not_in x e e' d ex2 He Ez2). lia.
  - assert (Hlin' : be_linearity_list x idxs = Some k).
    { rewrite <- be_linearity_list_eq. exact Hlin. }
    assert (HF : Forall (fun a => forall k', be_linearity x a = Some k' ->
                  be_eval e' a = be_eval e a + k' * d) idxs).
    { eapply Forall_impl; [| exact H]. intros a Ha k' Hla. apply Ha; assumption. }
    rewrite (be_linearity_list_sound x e e' d idxs k He HF Hlin'). lia.
  - assert (Hlin' : be_linearity_list x idxs = Some k).
    { rewrite <- be_linearity_start_eq. exact Hlin. }
    assert (HF : Forall (fun a => forall k', be_linearity x a = Some k' ->
                  be_eval e' a = be_eval e a + k' * d) idxs).
    { eapply Forall_impl; [| exact H]. intros a Ha k' Hla. apply Ha; assumption. }
    rewrite (be_linearity_list_sound x e e' d idxs k He HF Hlin'). lia.
  - assert (Hlin' : match be_linearity_list x idxs1, be_linearity_list x idxs2 with
                    | Some l1, Some l2 => Some (l1 - l2)
                    | _, _ => None
                    end = Some k).
    { rewrite <- (be_linearity_diff_eq x b idxs1 idxs2). exact Hlin. }
    destruct (be_linearity_list x idxs1) as [l1|] eqn:E1; [| discriminate].
    destruct (be_linearity_list x idxs2) as [l2|] eqn:E2; [| discriminate].
    inversion Hlin'. subst k.
    assert (HF1 : Forall (fun a => forall k', be_linearity x a = Some k' ->
                   be_eval e' a = be_eval e a + k' * d) idxs1).
    { eapply Forall_impl; [| exact H]. intros a Ha k' Hla. apply Ha; assumption. }
    assert (HF2 : Forall (fun a => forall k', be_linearity x a = Some k' ->
                   be_eval e' a = be_eval e a + k' * d) idxs2).
    { eapply Forall_impl; [| exact H0]. intros a Ha k' Hla. apply Ha; assumption. }
    rewrite (be_linearity_list_sound x e e' d idxs1 l1 He HF1 E1).
    rewrite (be_linearity_list_sound x e e' d idxs2 l2 He HF2 E2). ring.
  - destruct ty as [|bits|bits]; simpl in *.
    + apply IHex; assumption.
    + apply IHex; assumption.
    + destruct (zmem x (be_vars ex)) eqn:Ez; [discriminate |].
      inversion Hlin. subst k.
      rewrite (be_eval_unchanged_not_in x e e' d ex He Ez). lia.
  - destruct (zmem x vars); [discriminate |].
    inversion Hlin. subst k. lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Total and sound CellOracle evaluation                                  *)
(** ------------------------------------------------------------------------- *)

Definition itv_singleton (z : Z) : IvalSpec.itv :=
  IvalSpec.mk_itv (Some z) (Some z) 0 1.

Definition itv_project_singleton (iv : IvalSpec.itv) : option Z :=
  match IvalSpec.min iv, IvalSpec.max iv with
  | Some lo, Some hi => if Z.eqb lo hi then Some lo else None
  | _, _ => None
  end.

Lemma itv_singleton_sound : forall z, IvalSpec.gamma (itv_singleton z) z.
Proof.
  intros z. unfold itv_singleton, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge.
  simpl. repeat split; try lia. rewrite Z.mod_1_r. reflexivity.
Qed.

Lemma itv_top_sound : forall z, IvalSpec.gamma IvalSpec.top z.
Proof.
  intros z. unfold IvalSpec.top, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge.
  simpl. repeat split; try exact I; try lia. rewrite Z.mod_1_r. reflexivity.
Qed.

Lemma itv_project_singleton_sound : forall iv z k,
  IvalSpec.gamma iv z -> itv_project_singleton iv = Some k -> z = k.
Proof.
  intros [mn mx r m] z k Hg Hp. unfold itv_project_singleton in Hp. simpl in Hp.
  destruct mn as [lo|]; [| discriminate].
  destruct mx as [hi|]; [| discriminate].
  destruct (Z.eqb_spec lo hi) as [Heq|Hne]; [| discriminate].
  inversion Hp. subst lo hi.
  unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge in Hg. simpl in Hg.
  lia.
Qed.

(** Total oracle evaluation on [bexp]: never fails or aborts on [AddrOf],
    [StartOf], [AddrDiff], or [BEOther], returning [IvalSpec.top] for any
    unsupported or wrapping subexpression. *)
Fixpoint co_eval_exp (o : oracle) (ex : bexp) : IvalSpec.itv :=
  match ex with
  | BEConst c => itv_singleton c
  | BEVar x => o x
  | BENeg ty a =>
    match itv_project_singleton (co_eval_exp o a) with
    | Some va => itv_singleton (ityp_eval ty (- va))
    | None => IvalSpec.top
    end
  | BEAdd ty a b =>
    match itv_project_singleton (co_eval_exp o a), itv_project_singleton (co_eval_exp o b) with
    | Some va, Some vb => itv_singleton (ityp_eval ty (va + vb))
    | _, _ => IvalSpec.top
    end
  | BESub ty a b =>
    match itv_project_singleton (co_eval_exp o a), itv_project_singleton (co_eval_exp o b) with
    | Some va, Some vb => itv_singleton (ityp_eval ty (va - vb))
    | _, _ => IvalSpec.top
    end
  | BECast ty a =>
    match itv_project_singleton (co_eval_exp o a) with
    | Some va => itv_singleton (ityp_eval ty va)
    | None => IvalSpec.top
    end
  | BEAddrOf _ _ | BEStartOf _ _ | BEAddrDiff _ _ _ | BEOther _ => IvalSpec.top
  end.

Theorem co_eval_exp_sound : forall o e ex,
  oracle_sound o e -> IvalSpec.gamma (co_eval_exp o ex) (be_eval e ex).
Proof.
  intros o e ex Ho. induction ex using bexp_ind_full; simpl.
  - apply itv_singleton_sound.
  - apply Ho.
  - destruct (itv_project_singleton (co_eval_exp o ex)) as [va|] eqn:Ep.
    + pose proof (itv_project_singleton_sound _ _ _ IHex Ep) as Eva.
      rewrite Eva. apply itv_singleton_sound.
    + apply itv_top_sound.
  - destruct (itv_project_singleton (co_eval_exp o ex1)) as [va|] eqn:Ep1;
      [| apply itv_top_sound].
    destruct (itv_project_singleton (co_eval_exp o ex2)) as [vb|] eqn:Ep2;
      [| apply itv_top_sound].
    pose proof (itv_project_singleton_sound _ _ _ IHex1 Ep1) as Eva.
    pose proof (itv_project_singleton_sound _ _ _ IHex2 Ep2) as Evb.
    rewrite Eva, Evb. apply itv_singleton_sound.
  - destruct (itv_project_singleton (co_eval_exp o ex1)) as [va|] eqn:Ep1;
      [| apply itv_top_sound].
    destruct (itv_project_singleton (co_eval_exp o ex2)) as [vb|] eqn:Ep2;
      [| apply itv_top_sound].
    pose proof (itv_project_singleton_sound _ _ _ IHex1 Ep1) as Eva.
    pose proof (itv_project_singleton_sound _ _ _ IHex2 Ep2) as Evb.
    rewrite Eva, Evb. apply itv_singleton_sound.
  - apply itv_top_sound.
  - apply itv_top_sound.
  - apply itv_top_sound.
  - destruct (itv_project_singleton (co_eval_exp o ex)) as [va|] eqn:Ep.
    + pose proof (itv_project_singleton_sound _ _ _ IHex Ep) as Eva.
      rewrite Eva. apply itv_singleton_sound.
    + apply itv_top_sound.
  - apply itv_top_sound.
Qed.

(** Total option-wrapped view for the negative-witness totality spec. *)
Definition co_eval_exp_opt (o : oracle) (ex : bexp) : option IvalSpec.itv :=
  Some (co_eval_exp o ex).

Theorem co_eval_exp_total : forall o ex, co_eval_exp_opt o ex <> None.
Proof. intros o ex. discriminate. Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Exported unsigned wraparound guard and guarded bound/incr extraction   *)
(** ------------------------------------------------------------------------- *)

Definition guard_no_wrap (bits : Z) (o : oracle) (x : var_id) (c : Z) : bool :=
  Z.ltb 0 bits &&
  match b_lo o (BVar x c), b_hi o (BVar x c) with
  | Some l, Some h => Z.leb 0 l && Z.ltb h (2 ^ bits)
  | _, _ => false
  end.

Theorem guard_no_wrap_sound : forall bits o e x c,
  oracle_sound o e ->
  guard_no_wrap bits o x c = true ->
  0 < bits /\ 0 <= e x + c /\ e x + c < 2 ^ bits /\
  eval_bound e (BVar x c) = c_unsigned bits (e x + c).
Proof.
  intros bits o e x c Ho Hg. unfold guard_no_wrap in Hg.
  apply andb_true_iff in Hg. destruct Hg as [Hbits Hrng].
  apply Z.ltb_lt in Hbits.
  destruct (b_lo o (BVar x c)) as [l|] eqn:El; [| discriminate].
  destruct (b_hi o (BVar x c)) as [h|] eqn:Eh; [| discriminate].
  apply andb_true_iff in Hrng. destruct Hrng as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  pose proof (b_lo_sound _ _ _ _ Ho El) as Hl.
  pose proof (b_hi_sound _ _ _ _ Ho Eh) as Hh.
  simpl in Hl, Hh. repeat split; try lia.
  unfold c_unsigned. simpl. symmetry. apply Z.mod_small. lia.
Qed.

Definition co_eval_const (o : oracle) (ex : bexp) : option mbound :=
  match itv_project_singleton (co_eval_exp o ex) with
  | Some k => Some (BConst k)
  | None => None
  end.

(** Guarded translation of a C index expression [ex] into an [mbound]:
    - constants and variables are always exact;
    - [x + c], [c + x], and [x - c] at unsigned width [bits] emit [BVar x c]
      only when [guard_no_wrap bits o x c = true], falling back to a constant
      bound via [co_eval_const] otherwise;
    - all other expressions fall back to [co_eval_const]. *)
Definition bound_of_exp_guarded (o : oracle) (ex : bexp) : option mbound :=
  match ex with
  | BEConst c => Some (BConst c)
  | BEVar x => Some (BVar x 0)
  | BEAdd ty (BEVar x) (BEConst c) | BEAdd ty (BEConst c) (BEVar x) =>
    match ty with
    | IUnsigned bits =>
      if guard_no_wrap bits o x c then Some (BVar x c) else co_eval_const o ex
    | IUnbounded | ISigned _ => Some (BVar x c)
    end
  | BESub ty (BEVar x) (BEConst c) =>
    match ty with
    | IUnsigned bits =>
      if guard_no_wrap bits o x (- c) then Some (BVar x (- c)) else co_eval_const o ex
    | IUnbounded | ISigned _ => Some (BVar x (- c))
    end
  | _ => co_eval_const o ex
  end.

Lemma co_eval_const_sound : forall o e ex bd,
  oracle_sound o e -> co_eval_const o ex = Some bd ->
  eval_bound e bd = be_eval e ex.
Proof.
  intros o e ex bd Ho Hc. unfold co_eval_const in Hc.
  destruct (itv_project_singleton (co_eval_exp o ex)) as [k|] eqn:Ep; [| discriminate].
  inversion Hc. subst bd. simpl.
  symmetry. eapply itv_project_singleton_sound; [apply co_eval_exp_sound; exact Ho | exact Ep].
Qed.

Theorem bound_of_exp_guarded_sound : forall o e ex bd,
  oracle_sound o e ->
  bound_of_exp_guarded o ex = Some bd ->
  eval_bound e bd = be_eval e ex.
Proof.
  intros o e ex bd Ho Hb.
  unfold bound_of_exp_guarded in Hb.
  destruct ex as [c|x|ty a|ty a b|ty a b| | | | |];
    try (eapply co_eval_const_sound; eassumption).
  - inversion Hb. reflexivity.
  - inversion Hb. simpl. lia.
  - destruct a as [c|x| | | | | | | |]; try (eapply co_eval_const_sound; eassumption).
    + destruct b as [|x| | | | | | | |]; try (eapply co_eval_const_sound; eassumption).
      destruct ty as [|bits|bits].
      * inversion Hb. simpl. lia.
      * inversion Hb. simpl. lia.
      * destruct (guard_no_wrap bits o x c) eqn:Hg.
        -- inversion Hb. subst bd.
           destruct (guard_no_wrap_sound bits o e x c Ho Hg) as [Hpos [Hlo [Hhi _]]].
           cbn [eval_bound be_eval]. rewrite ityp_eval_unsigned_no_wrap; lia.
        -- eapply co_eval_const_sound; eassumption.
    + destruct b as [c| | | | | | | | |]; try (eapply co_eval_const_sound; eassumption).
      destruct ty as [|bits|bits].
      * inversion Hb. simpl. lia.
      * inversion Hb. simpl. lia.
      * destruct (guard_no_wrap bits o x c) eqn:Hg.
        -- inversion Hb. subst bd.
           destruct (guard_no_wrap_sound bits o e x c Ho Hg) as [Hpos [Hlo [Hhi _]]].
           cbn [eval_bound be_eval]. rewrite ityp_eval_unsigned_no_wrap; lia.
        -- eapply co_eval_const_sound; eassumption.
  - destruct a as [|x| | | | | | | |]; try (eapply co_eval_const_sound; eassumption).
    destruct b as [c| | | | | | | | |]; try (eapply co_eval_const_sound; eassumption).
    destruct ty as [|bits|bits].
    + inversion Hb. simpl. lia.
    + inversion Hb. simpl. lia.
    + destruct (guard_no_wrap bits o x (- c)) eqn:Hg.
      * inversion Hb. subst bd.
        destruct (guard_no_wrap_sound bits o e x (- c) Ho Hg) as [Hpos [Hlo [Hhi _]]].
        cbn [eval_bound be_eval]. rewrite ityp_eval_unsigned_no_wrap; lia.
      * eapply co_eval_const_sound; eassumption.
Qed.

(** Guarded extraction of a linear increment [dst = dst + d] or [dst = dst - d]
    for [update_var_references]: emits [Some d] for unsigned arithmetic only
    when [guard_no_wrap bits o dst d = true]. *)
Definition incr_of_exp_guarded (o : oracle) (dst : var_id) (ex : bexp) : option Z :=
  match ex with
  | BEAdd ty (BEVar x) (BEConst c) | BEAdd ty (BEConst c) (BEVar x) =>
    if Z.eqb x dst then
      match ty with
      | IUnsigned bits => if guard_no_wrap bits o dst c then Some c else None
      | IUnbounded | ISigned _ => Some c
      end
    else None
  | BESub ty (BEVar x) (BEConst c) =>
    if Z.eqb x dst then
      match ty with
      | IUnsigned bits => if guard_no_wrap bits o dst (- c) then Some (- c) else None
      | IUnbounded | ISigned _ => Some (- c)
      end
    else None
  | _ => None
  end.

Theorem incr_of_exp_guarded_sound : forall o e e' dst ex d,
  oracle_sound o e ->
  (forall y, y <> dst -> e' y = e y) ->
  e' dst = be_eval e ex ->
  incr_of_exp_guarded o dst ex = Some d ->
  env_incr e e' dst (Some d).
Proof.
  intros o e e' dst ex d Ho Hother Hdst Hi.
  split; [exact Hother |].
  unfold incr_of_exp_guarded in Hi.
  destruct ex as [| | |ty a b|ty a b| | | | |]; try discriminate.
  - destruct a as [c|x| | | | | | | |]; try discriminate.
    + destruct b as [|x| | | | | | | |]; try discriminate.
      destruct (Z.eqb_spec x dst) as [Heq|Hne]; [| discriminate].
      subst x. destruct ty as [|bits|bits].
      * inversion Hi. subst d. simpl in Hdst. lia.
      * inversion Hi. subst d. simpl in Hdst. lia.
      * destruct (guard_no_wrap bits o dst c) eqn:Hg; [| discriminate].
        inversion Hi. subst d.
        destruct (guard_no_wrap_sound bits o e dst c Ho Hg) as [Hpos [Hlo [Hhi _]]].
        cbn [be_eval] in Hdst. rewrite Hdst, ityp_eval_unsigned_no_wrap; lia.
    + destruct b as [c| | | | | | | | |]; try discriminate.
      destruct (Z.eqb_spec x dst) as [Heq|Hne]; [| discriminate].
      subst x. destruct ty as [|bits|bits].
      * inversion Hi. subst d. simpl in Hdst. lia.
      * inversion Hi. subst d. simpl in Hdst. lia.
      * destruct (guard_no_wrap bits o dst c) eqn:Hg; [| discriminate].
        inversion Hi. subst d.
        destruct (guard_no_wrap_sound bits o e dst c Ho Hg) as [Hpos [Hlo [Hhi _]]].
        cbn [be_eval] in Hdst. rewrite Hdst, ityp_eval_unsigned_no_wrap; lia.
  - destruct a as [|x| | | | | | | |]; try discriminate.
    destruct b as [c| | | | | | | | |]; try discriminate.
    destruct (Z.eqb_spec x dst) as [Heq|Hne]; [| discriminate].
    subst x. destruct ty as [|bits|bits].
    + inversion Hi. subst d. simpl in Hdst. lia.
    + inversion Hi. subst d. simpl in Hdst. lia.
    + destruct (guard_no_wrap bits o dst (- c)) eqn:Hg; [| discriminate].
      inversion Hi. subst d.
      destruct (guard_no_wrap_sound bits o e dst (- c) Ho Hg) as [Hpos [Hlo [Hhi _]]].
      cbn [be_eval] in Hdst. rewrite Hdst, ityp_eval_unsigned_no_wrap; lia.
Qed.
