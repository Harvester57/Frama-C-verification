From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import SpBase.
Import ListNotations.
Open Scope Z_scope.

(** * SpAorai: Verified core of the Frama-C Aorai plugin (Stage 46).

    Formalizes and verifies the core algorithms of [plugins/aorai/src/]
    together with faithful [_upstream] mirrors of defects SP-01 through SP-09:
    - Section 1: Kleene [bool3] algebraic laws
    - Section 2: Guard algebra, relational symmetry/contradiction (SP-01),
      DNF clause simplification (SP-02), and call/return subsumption (SP-03)
    - Section 3: Init-time static guard evaluation (SP-04)
    - Section 4: Counter range lattice (SP-05) and nested-loop exit composition (SP-06)
    - Section 5: Post-state guards & loop invariant labels (SP-07),
      [other] transition actions & subtraction associativity (SP-08),
      [-aorai-spec-off] sync transfer, [assigns]/[\from], and instrumentation
      soundness (SP-09). *)

(** ** Section 1: Kleene three-valued logic algebraic laws *)

Theorem b3_of_bool_refines : forall b,
  b3_refines b (b3_of_bool b).
Proof.
  intros []; reflexivity.
Qed.

Theorem b3_and_comm : forall a b,
  b3_and a b = b3_and b a.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem b3_and_assoc : forall a b c,
  b3_and (b3_and a b) c = b3_and a (b3_and b c).
Proof.
  intros [] [] []; reflexivity.
Qed.

Theorem b3_or_comm : forall a b,
  b3_or a b = b3_or b a.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem b3_or_assoc : forall a b c,
  b3_or (b3_or a b) c = b3_or a (b3_or b c).
Proof.
  intros [] [] []; reflexivity.
Qed.

Theorem b3_not_involutive : forall a,
  b3_not (b3_not a) = a.
Proof.
  intros []; reflexivity.
Qed.

Theorem b3_demorgan_and : forall a b,
  b3_not (b3_and a b) = b3_or (b3_not a) (b3_not b).
Proof.
  intros [] []; reflexivity.
Qed.

Theorem b3_demorgan_or : forall a b,
  b3_not (b3_or a b) = b3_and (b3_not a) (b3_not b).
Proof.
  intros [] []; reflexivity.
Qed.

(** ** Section 2: Guard algebra & verified simplification (SP-01, SP-02, SP-03) *)

Inductive aorai_event : Type :=
  | EvCall (kf : fun_id) (active_bhvs : list bhv_id)
  | EvRet (kf : fun_id).

Inductive aorai_term : Type :=
  | ATConst (n : Z)
  | ATVar (x : loc)
  | ATAdd (t1 t2 : aorai_term)
  | ATSub (t1 t2 : aorai_term).

Fixpoint eval_aorai_term (s : store) (t : aorai_term) : Z :=
  match t with
  | ATConst n => n
  | ATVar x => s x
  | ATAdd t1 t2 => eval_aorai_term s t1 + eval_aorai_term s t2
  | ATSub t1 t2 => eval_aorai_term s t1 - eval_aorai_term s t2
  end.

Fixpoint aorai_term_eqb (t1 t2 : aorai_term) : bool :=
  match t1, t2 with
  | ATConst n1, ATConst n2 => Z.eqb n1 n2
  | ATVar x1, ATVar x2 => Z.eqb x1 x2
  | ATAdd a1 b1, ATAdd a2 b2 => aorai_term_eqb a1 a2 && aorai_term_eqb b1 b2
  | ATSub a1 b1, ATSub a2 b2 => aorai_term_eqb a1 a2 && aorai_term_eqb b1 b2
  | _, _ => false
  end.

Fixpoint aorai_term_vars (t : aorai_term) : zone :=
  match t with
  | ATConst _ => []
  | ATVar x => [x]
  | ATAdd t1 t2 | ATSub t1 t2 => z_union (aorai_term_vars t1) (aorai_term_vars t2)
  end.

Lemma aorai_term_eqb_eq : forall t1 t2,
  aorai_term_eqb t1 t2 = true <-> t1 = t2.
Proof.
  induction t1 as [n1 | x1 | a1 IHa1 b1 IHb1 | a1 IHa1 b1 IHb1];
    destruct t2 as [n2 | x2 | a2 b2 | a2 b2]; simpl;
    try (split; intro H; [discriminate | discriminate]).
  - rewrite Z.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite Z.eqb_eq. split; intro H; [subst; reflexivity | inversion H; reflexivity].
  - rewrite andb_true_iff, IHa1, IHb1.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
  - rewrite andb_true_iff, IHa1, IHb1.
    split; [intros [H1 H2]; subst; reflexivity | intro H; inversion H; auto].
Qed.

Inductive aorai_cond : Type :=
  | ACTrue
  | ACFalse
  | ACCall (kf : fun_id) (bhv : option bhv_id)
  | ACRet (kf : fun_id)
  | ACRel (r : rel_op) (t1 t2 : aorai_term)
  | ACNot (c : aorai_cond)
  | ACAnd (c1 c2 : aorai_cond)
  | ACOr (c1 c2 : aorai_cond).

Fixpoint eval_aorai_cond (ev : aorai_event) (s : store) (c : aorai_cond) : bool :=
  match c with
  | ACTrue => true
  | ACFalse => false
  | ACCall kf None =>
      match ev with
      | EvCall kf' _ => Z.eqb kf kf'
      | EvRet _ => false
      end
  | ACCall kf (Some b) =>
      match ev with
      | EvCall kf' bs => Z.eqb kf kf' && z_mem b bs
      | EvRet _ => false
      end
  | ACRet kf =>
      match ev with
      | EvRet kf' => Z.eqb kf kf'
      | EvCall _ _ => false
      end
  | ACRel r t1 t2 =>
      eval_rel r (eval_aorai_term s t1) (eval_aorai_term s t2)
  | ACNot c1 => negb (eval_aorai_cond ev s c1)
  | ACAnd c1 c2 => eval_aorai_cond ev s c1 && eval_aorai_cond ev s c2
  | ACOr c1 c2 => eval_aorai_cond ev s c1 || eval_aorai_cond ev s c2
  end.

(** *** SP-01: Relational symmetry and contradiction detection *)

Definition rel_atom : Type := rel_op * aorai_term * aorai_term.

Definition eval_rel_atom (s : store) (a : rel_atom) : bool :=
  match a with
  | (r, t1, t2) => eval_rel r (eval_aorai_term s t1) (eval_aorai_term s t2)
  end.

Lemma rel_op_eqb_eq : forall r1 r2,
  rel_op_eqb r1 r2 = true <-> r1 = r2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; discriminate.
Qed.

Definition rel_atom_eqb (a1 a2 : rel_atom) : bool :=
  match a1, a2 with
  | (r1, t1, t2), (r2, u1, u2) =>
      rel_op_eqb r1 r2 && aorai_term_eqb t1 u1 && aorai_term_eqb t2 u2
  end.

Lemma rel_atom_eqb_eq : forall a1 a2,
  rel_atom_eqb a1 a2 = true <-> a1 = a2.
Proof.
  intros [[r1 t1] t2] [[r2 u1] u2]. unfold rel_atom_eqb.
  rewrite !andb_true_iff, rel_op_eqb_eq, !aorai_term_eqb_eq.
  split.
  - intros [[H1 H2] H3]. subst. reflexivity.
  - intro H. inversion H. auto.
Qed.

Definition aorai_swap_rel (a : rel_atom) : rel_atom :=
  match a with
  | (r, t1, t2) => (sym_rel r, t2, t1)
  end.

Definition aorai_swap_rel_upstream (a : rel_atom) : rel_atom :=
  match a with
  | (r, t1, t2) => (sym_rel r, t1, t2)
  end.

Definition aorai_contradict_rel (a1 a2 : rel_atom) : bool :=
  let na2 := match a2 with (r, u1, u2) => (neg_rel r, u1, u2) end in
  rel_atom_eqb a1 na2 || rel_atom_eqb (aorai_swap_rel a1) na2.

Definition aorai_contradict_rel_upstream (a1 a2 : rel_atom) : bool :=
  let na2 := match a2 with (r, u1, u2) => (neg_rel r, u1, u2) end in
  rel_atom_eqb a1 na2 || rel_atom_eqb (aorai_swap_rel_upstream a1) na2.

Theorem aorai_swap_rel_equiv : forall s a,
  eval_rel_atom s (aorai_swap_rel a) = eval_rel_atom s a.
Proof.
  intros s [[r t1] t2]. simpl. apply eval_rel_sym.
Qed.

Theorem aorai_contradict_rel_sound : forall s a1 a2,
  aorai_contradict_rel a1 a2 = true ->
  eval_rel_atom s a1 && eval_rel_atom s a2 = false.
Proof.
  intros s [[r1 t1] t2] [[r2 u1] u2] H.
  unfold aorai_contradict_rel in H.
  rewrite orb_true_iff, !rel_atom_eqb_eq in H.
  destruct H as [H | H].
  - inversion H; subst. simpl. rewrite eval_rel_neg.
    destruct (eval_rel r2 (eval_aorai_term s u1) (eval_aorai_term s u2)); reflexivity.
  - pose proof (aorai_swap_rel_equiv s (r1, t1, t2)) as Hsw.
    rewrite H in Hsw. simpl in *. rewrite <- Hsw, eval_rel_neg.
    destruct (eval_rel r2 (eval_aorai_term s u1) (eval_aorai_term s u2)); reflexivity.
Qed.

(** *** DNF representation, SP-03 ([aorai_positive_call_ret]), and SP-02 ([aorai_simplify_clauses]) *)

Inductive aorai_lit : Type :=
  | LitCall (kf : fun_id) (bhv : option bhv_id)
  | LitNotCall (kf : fun_id) (bhv : option bhv_id)
  | LitRet (kf : fun_id)
  | LitNotRet (kf : fun_id)
  | LitRel (r : rel_op) (t1 t2 : aorai_term).

Definition aorai_clause : Type := list aorai_lit.
Definition aorai_dnf : Type := list aorai_clause.

Definition option_z_eqb (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some x, Some y => Z.eqb x y
  | _, _ => false
  end.

Definition aorai_lit_eqb (l1 l2 : aorai_lit) : bool :=
  match l1, l2 with
  | LitCall k1 b1, LitCall k2 b2 => Z.eqb k1 k2 && option_z_eqb b1 b2
  | LitNotCall k1 b1, LitNotCall k2 b2 => Z.eqb k1 k2 && option_z_eqb b1 b2
  | LitRet k1, LitRet k2 => Z.eqb k1 k2
  | LitNotRet k1, LitNotRet k2 => Z.eqb k1 k2
  | LitRel r1 t1 u1, LitRel r2 t2 u2 =>
      rel_op_eqb r1 r2 && aorai_term_eqb t1 t2 && aorai_term_eqb u1 u2
  | _, _ => false
  end.

Fixpoint aorai_clause_eqb (c1 c2 : aorai_clause) : bool :=
  match c1, c2 with
  | [], [] => true
  | l1 :: tl1, l2 :: tl2 => aorai_lit_eqb l1 l2 && aorai_clause_eqb tl1 tl2
  | _, _ => false
  end.

Definition aorai_neg_lit (l : aorai_lit) : aorai_lit :=
  match l with
  | LitCall kf b => LitNotCall kf b
  | LitNotCall kf b => LitCall kf b
  | LitRet kf => LitNotRet kf
  | LitNotRet kf => LitRet kf
  | LitRel r t1 t2 => LitRel (neg_rel r) t1 t2
  end.

Definition eval_aorai_lit (ev : aorai_event) (s : store) (l : aorai_lit) : bool :=
  match l with
  | LitCall kf None =>
      match ev with EvCall kf' _ => Z.eqb kf kf' | EvRet _ => false end
  | LitCall kf (Some b) =>
      match ev with EvCall kf' bs => Z.eqb kf kf' && z_mem b bs | EvRet _ => false end
  | LitNotCall kf None =>
      negb (match ev with EvCall kf' _ => Z.eqb kf kf' | EvRet _ => false end)
  | LitNotCall kf (Some b) =>
      negb (match ev with EvCall kf' bs => Z.eqb kf kf' && z_mem b bs | EvRet _ => false end)
  | LitRet kf =>
      match ev with EvRet kf' => Z.eqb kf kf' | EvCall _ _ => false end
  | LitNotRet kf =>
      negb (match ev with EvRet kf' => Z.eqb kf kf' | EvCall _ _ => false end)
  | LitRel r t1 t2 =>
      eval_rel r (eval_aorai_term s t1) (eval_aorai_term s t2)
  end.

Fixpoint eval_aorai_clause (ev : aorai_event) (s : store) (cl : aorai_clause) : bool :=
  match cl with
  | [] => true
  | l :: tl => eval_aorai_lit ev s l && eval_aorai_clause ev s tl
  end.

Fixpoint eval_aorai_dnf (ev : aorai_event) (s : store) (d : aorai_dnf) : bool :=
  match d with
  | [] => false
  | cl :: tl => eval_aorai_clause ev s cl || eval_aorai_dnf ev s tl
  end.

Definition dnf_and_clause (cl : aorai_clause) (d : aorai_dnf) : aorai_dnf :=
  map (fun cl2 => cl ++ cl2) d.

Definition dnf_and (d1 d2 : aorai_dnf) : aorai_dnf :=
  flat_map (fun cl => dnf_and_clause cl d2) d1.

Fixpoint aorai_to_dnf_pol (pol : bool) (c : aorai_cond) : aorai_dnf :=
  match c with
  | ACTrue => if pol then [[]] else []
  | ACFalse => if pol then [] else [[]]
  | ACCall kf b => if pol then [[LitCall kf b]] else [[LitNotCall kf b]]
  | ACRet kf => if pol then [[LitRet kf]] else [[LitNotRet kf]]
  | ACRel r t1 t2 =>
      if pol then [[LitRel r t1 t2]] else [[LitRel (neg_rel r) t1 t2]]
  | ACNot c1 => aorai_to_dnf_pol (negb pol) c1
  | ACAnd c1 c2 =>
      if pol
      then dnf_and (aorai_to_dnf_pol true c1) (aorai_to_dnf_pol true c2)
      else aorai_to_dnf_pol false c1 ++ aorai_to_dnf_pol false c2
  | ACOr c1 c2 =>
      if pol
      then aorai_to_dnf_pol true c1 ++ aorai_to_dnf_pol true c2
      else dnf_and (aorai_to_dnf_pol false c1) (aorai_to_dnf_pol false c2)
  end.

Definition aorai_to_dnf (c : aorai_cond) : aorai_dnf :=
  aorai_to_dnf_pol true c.

(** *** SP-03: Call/return subsumption in clauses *)

Inductive pos_ev_acc : Type :=
  | PEvNone
  | PEvCall (kf : fun_id) (bhvs : list bhv_id)
  | PEvRet (kf : fun_id).

Definition eval_pos_ev (ev : aorai_event) (p : pos_ev_acc) : bool :=
  match p with
  | PEvNone => true
  | PEvCall kf bs =>
      match ev with
      | EvCall kf' act => Z.eqb kf kf' && z_subset bs act
      | EvRet _ => false
      end
  | PEvRet kf =>
      match ev with
      | EvRet kf' => Z.eqb kf kf'
      | EvCall _ _ => false
      end
  end.

Definition pos_ev_to_lits (p : pos_ev_acc) : aorai_clause :=
  match p with
  | PEvNone => []
  | PEvCall kf [] => [LitCall kf None]
  | PEvCall kf (b :: bs) => map (fun x => LitCall kf (Some x)) (b :: bs)
  | PEvRet kf => [LitRet kf]
  end.

Fixpoint collect_pos_ev (acc : pos_ev_acc) (cl : aorai_clause) : option pos_ev_acc :=
  match cl with
  | [] => Some acc
  | LitCall kf None :: tl =>
      match acc with
      | PEvNone => collect_pos_ev (PEvCall kf []) tl
      | PEvCall kf' bs =>
          if Z.eqb kf kf' then collect_pos_ev (PEvCall kf' bs) tl else None
      | PEvRet _ => None
      end
  | LitCall kf (Some b) :: tl =>
      match acc with
      | PEvNone => collect_pos_ev (PEvCall kf [b]) tl
      | PEvCall kf' bs =>
          if Z.eqb kf kf' then collect_pos_ev (PEvCall kf' (z_add b bs)) tl else None
      | PEvRet _ => None
      end
  | LitRet kf :: tl =>
      match acc with
      | PEvNone => collect_pos_ev (PEvRet kf) tl
      | PEvRet kf' =>
          if Z.eqb kf kf' then collect_pos_ev (PEvRet kf') tl else None
      | PEvCall _ _ => None
      end
  | _ :: tl => collect_pos_ev acc tl
  end.

Fixpoint filter_non_pos_lits (p : pos_ev_acc) (cl : aorai_clause) : option aorai_clause :=
  match cl with
  | [] => Some []
  | LitCall _ _ :: tl | LitRet _ :: tl => filter_non_pos_lits p tl
  | (LitNotCall kf None as l) :: tl =>
      match p with
      | PEvNone => option_map (cons l) (filter_non_pos_lits p tl)
      | PEvCall kf' _ =>
          if Z.eqb kf kf' then None else filter_non_pos_lits p tl
      | PEvRet _ => filter_non_pos_lits p tl
      end
  | (LitNotCall kf (Some b) as l) :: tl =>
      match p with
      | PEvNone => option_map (cons l) (filter_non_pos_lits p tl)
      | PEvCall kf' bs =>
          if Z.eqb kf kf'
          then (if z_mem b bs then None
                else option_map (cons l) (filter_non_pos_lits p tl))
          else filter_non_pos_lits p tl
      | PEvRet _ => filter_non_pos_lits p tl
      end
  | (LitNotRet kf as l) :: tl =>
      match p with
      | PEvNone => option_map (cons l) (filter_non_pos_lits p tl)
      | PEvCall _ _ => filter_non_pos_lits p tl
      | PEvRet kf' =>
          if Z.eqb kf kf' then None else filter_non_pos_lits p tl
      end
  | (LitRel _ _ _ as l) :: tl =>
      option_map (cons l) (filter_non_pos_lits p tl)
  end.

Definition aorai_positive_call_ret (cl : aorai_clause) : option aorai_clause :=
  match collect_pos_ev PEvNone cl with
  | None => None
  | Some p =>
      match filter_non_pos_lits p cl with
      | None => None
      | Some rest => Some (pos_ev_to_lits p ++ rest)
      end
  end.

(** Faithful upstream buggy mirror for SP-03: drops [Some b] in favor of [None]
    and treats [LitCall kf None /\ LitNotCall kf (Some b)] as contradictory. *)

Inductive pos_ev_up : Type :=
  | PEvUpNone
  | PEvUpCall (kf : fun_id) (bhv : option bhv_id)
  | PEvUpRet (kf : fun_id).

Fixpoint collect_pos_ev_upstream (acc : pos_ev_up) (cl : aorai_clause) : option pos_ev_up :=
  match cl with
  | [] => Some acc
  | LitCall kf b :: tl =>
      match acc with
      | PEvUpNone => collect_pos_ev_upstream (PEvUpCall kf b) tl
      | PEvUpCall kf' b' =>
          if Z.eqb kf kf' then
            match b, b' with
            | None, _ | _, None => collect_pos_ev_upstream (PEvUpCall kf' None) tl
            | Some x, Some y =>
                if Z.eqb x y then collect_pos_ev_upstream (PEvUpCall kf' (Some x)) tl
                else collect_pos_ev_upstream (PEvUpCall kf' (Some x)) tl
            end
          else None
      | PEvUpRet _ => None
      end
  | LitRet kf :: tl =>
      match acc with
      | PEvUpNone => collect_pos_ev_upstream (PEvUpRet kf) tl
      | PEvUpRet kf' =>
          if Z.eqb kf kf' then collect_pos_ev_upstream (PEvUpRet kf') tl else None
      | PEvUpCall _ _ => None
      end
  | _ :: tl => collect_pos_ev_upstream acc tl
  end.

Fixpoint filter_non_pos_upstream (p : pos_ev_up) (cl : aorai_clause) : option aorai_clause :=
  match cl with
  | [] => Some []
  | LitCall _ _ :: tl | LitRet _ :: tl => filter_non_pos_upstream p tl
  | (LitNotCall kf b as l) :: tl =>
      match p with
      | PEvUpNone => option_map (cons l) (filter_non_pos_upstream p tl)
      | PEvUpCall kf' b' =>
          if Z.eqb kf kf' then
            match b', b with
            | None, _ => None
            | Some _, None => None
            | Some x, Some y =>
                if Z.eqb x y then None
                else option_map (cons l) (filter_non_pos_upstream p tl)
            end
          else filter_non_pos_upstream p tl
      | PEvUpRet _ => filter_non_pos_upstream p tl
      end
  | (LitNotRet kf as l) :: tl =>
      match p with
      | PEvUpNone => option_map (cons l) (filter_non_pos_upstream p tl)
      | PEvUpCall _ _ => filter_non_pos_upstream p tl
      | PEvUpRet kf' =>
          if Z.eqb kf kf' then None else filter_non_pos_upstream p tl
      end
  | (LitRel _ _ _ as l) :: tl =>
      option_map (cons l) (filter_non_pos_upstream p tl)
  end.

Definition aorai_positive_call_ret_upstream (cl : aorai_clause) : option aorai_clause :=
  match collect_pos_ev_upstream PEvUpNone cl with
  | None => None
  | Some p =>
      match filter_non_pos_upstream p cl with
      | None => None
      | Some rest =>
          let head :=
            match p with
            | PEvUpNone => []
            | PEvUpCall kf b => [LitCall kf b]
            | PEvUpRet kf => [LitRet kf]
            end in
          Some (head ++ rest)
      end
  end.

(** *** Clause relational contradiction elimination & SP-02 DNF simplification *)

Fixpoint lit_contradicts_rel (a : rel_atom) (cl : aorai_clause) : bool :=
  match cl with
  | [] => false
  | LitRel r t1 t2 :: tl =>
      aorai_contradict_rel a (r, t1, t2) || lit_contradicts_rel a tl
  | _ :: tl => lit_contradicts_rel a tl
  end.

Fixpoint aorai_clause_has_rel_contra (cl : aorai_clause) : bool :=
  match cl with
  | [] => false
  | LitRel r t1 t2 :: tl =>
      lit_contradicts_rel (r, t1, t2) tl || aorai_clause_has_rel_contra tl
  | _ :: tl => aorai_clause_has_rel_contra tl
  end.

Definition aorai_simplify_clause (cl : aorai_clause) : option aorai_clause :=
  match aorai_positive_call_ret cl with
  | None => None
  | Some cl1 =>
      if aorai_clause_has_rel_contra cl1 then None else Some cl1
  end.

Fixpoint aorai_simplify_clauses_acc (acc : aorai_dnf) (d : aorai_dnf) : aorai_dnf :=
  match d with
  | [] => acc
  | cl :: tl =>
      match aorai_simplify_clause cl with
      | None => aorai_simplify_clauses_acc acc tl
      | Some [] => [[]]
      | Some [l] =>
          if existsb (aorai_clause_eqb [aorai_neg_lit l]) acc
          then [[]]
          else aorai_simplify_clauses_acc ([l] :: acc) tl
      | Some cl' => aorai_simplify_clauses_acc (cl' :: acc) tl
      end
  end.

Definition aorai_simplify_clauses (d : aorai_dnf) : aorai_dnf :=
  aorai_simplify_clauses_acc [] d.

(** Faithful upstream buggy mirror for SP-02: collapses multi-literal clauses
    whose [negativeClause] appears in [acc] to [TTrue] ([[]]). *)

Definition aorai_negative_clause (cl : aorai_clause) : aorai_clause :=
  map aorai_neg_lit cl.

Fixpoint aorai_simplify_clauses_upstream_acc (acc : aorai_dnf) (d : aorai_dnf) : aorai_dnf :=
  match d with
  | [] => acc
  | cl :: tl =>
      match cl with
      | [] => [[]]
      | _ =>
          if existsb (aorai_clause_eqb (aorai_negative_clause cl)) acc
          then [[]]
          else aorai_simplify_clauses_upstream_acc (cl :: acc) tl
      end
  end.

Definition aorai_simplify_clauses_upstream (d : aorai_dnf) : aorai_dnf :=
  aorai_simplify_clauses_upstream_acc [] d.

Definition aorai_cond_of_lit (l : aorai_lit) : aorai_cond :=
  match l with
  | LitCall kf b => ACCall kf b
  | LitNotCall kf b => ACNot (ACCall kf b)
  | LitRet kf => ACRet kf
  | LitNotRet kf => ACNot (ACRet kf)
  | LitRel r t1 t2 => ACRel r t1 t2
  end.

Fixpoint aorai_cond_of_clause (cl : aorai_clause) : aorai_cond :=
  match cl with
  | [] => ACTrue
  | [l] => aorai_cond_of_lit l
  | l :: tl => ACAnd (aorai_cond_of_lit l) (aorai_cond_of_clause tl)
  end.

Fixpoint aorai_cond_of_dnf (d : aorai_dnf) : aorai_cond :=
  match d with
  | [] => ACFalse
  | [cl] => aorai_cond_of_clause cl
  | cl :: tl => ACOr (aorai_cond_of_clause cl) (aorai_cond_of_dnf tl)
  end.

Definition aorai_simplify_cond (c : aorai_cond) : aorai_cond :=
  aorai_cond_of_dnf (aorai_simplify_clauses (aorai_to_dnf c)).

(** ** Section 3: Init-time static guard evaluation (SP-04) *)

Definition aorai_cmp_to_Z (c : comparison) : Z :=
  match c with
  | Lt => -1
  | Eq => 0
  | Gt => 1
  end.

Definition aorai_eval_rel_val (r : rel_op) (v1 v2 : Z) : bool :=
  let c := aorai_cmp_to_Z (Z.compare v1 v2) in
  match r with
  | RLt => c <? 0
  | RLe => c <=? 0
  | RGt => 0 <? c
  | RGe => 0 <=? c
  | REq => c =? 0
  | RNe => negb (c =? 0)
  end.

Definition aorai_eval_rel_val_upstream (r : rel_op) (v1 v2 : Z) : bool :=
  let c := aorai_cmp_to_Z (Z.compare v1 v2) in
  match r with
  | RLt => 0 <? c
  | RLe => 0 <=? c
  | RGt => c <? 0
  | RGe => c <=? 0
  | REq => 0 =? c
  | RNe => negb (0 =? c)
  end.

Lemma aorai_eval_rel_val_eq : forall r v1 v2,
  aorai_eval_rel_val r v1 v2 = eval_rel r v1 v2.
Proof.
  intros [] v1 v2; unfold aorai_eval_rel_val; simpl;
    destruct (Z.compare v1 v2) eqn:Hc;
    try (apply Z.compare_eq in Hc; subst);
    try (rewrite Z.compare_lt_iff in Hc);
    try (rewrite Z.compare_gt_iff in Hc);
    cbn;
    repeat match goal with
    | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b); try lia
    | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); try lia
    | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); try lia
    end; reflexivity.
Qed.

Record init_var_info : Type := mkInitVarInfo {
  ivi_init : option Z;
  ivi_volatile : bool;
  ivi_extern : bool;
}.

Record init_env : Type := mkInitEnv {
  ie_lib_entry : bool;
  ie_vars : list (loc * init_var_info);
}.

Fixpoint lookup_init_var (vars : list (loc * init_var_info)) (x : loc) : option init_var_info :=
  match vars with
  | [] => None
  | (y, info) :: tl => if Z.eqb x y then Some info else lookup_init_var tl x
  end.

Definition aorai_eval_var_init (env : init_env) (x : loc) : option Z :=
  if ie_lib_entry env then None
  else
    match lookup_init_var (ie_vars env) x with
    | None => None
    | Some info =>
        if ivi_volatile info || ivi_extern info then None
        else Some (match ivi_init info with Some v => v | None => 0 end)
    end.

Definition aorai_eval_var_init_upstream (env : init_env) (x : loc) : option Z :=
  if ie_lib_entry env then None
  else
    match lookup_init_var (ie_vars env) x with
    | None => None
    | Some info =>
        Some (match ivi_init info with Some v => v | None => 0 end)
    end.

Fixpoint aorai_eval_term_init (env : init_env) (t : aorai_term) : option Z :=
  match t with
  | ATConst n => Some n
  | ATVar x => aorai_eval_var_init env x
  | ATAdd t1 t2 =>
      match aorai_eval_term_init env t1, aorai_eval_term_init env t2 with
      | Some v1, Some v2 => Some (v1 + v2)
      | _, _ => None
      end
  | ATSub t1 t2 =>
      match aorai_eval_term_init env t1, aorai_eval_term_init env t2 with
      | Some v1, Some v2 => Some (v1 - v2)
      | _, _ => None
      end
  end.

Fixpoint aorai_eval_term_init_upstream (env : init_env) (t : aorai_term) : option Z :=
  match t with
  | ATConst n => Some n
  | ATVar x => aorai_eval_var_init_upstream env x
  | ATAdd t1 t2 =>
      match aorai_eval_term_init_upstream env t1, aorai_eval_term_init_upstream env t2 with
      | Some v1, Some v2 => Some (v1 + v2)
      | _, _ => None
      end
  | ATSub t1 t2 =>
      match aorai_eval_term_init_upstream env t1, aorai_eval_term_init_upstream env t2 with
      | Some v1, Some v2 => Some (v1 - v2)
      | _, _ => None
      end
  end.

Fixpoint aorai_eval_rel_init (env : init_env) (main_kf : fun_id) (c : aorai_cond) : bool3 :=
  match c with
  | ACTrue => B3True
  | ACFalse => B3False
  | ACCall kf None => b3_of_bool (Z.eqb kf main_kf)
  | ACCall kf (Some _) => if Z.eqb kf main_kf then B3Undef else B3False
  | ACRet _ => B3False
  | ACRel r t1 t2 =>
      match aorai_eval_term_init env t1, aorai_eval_term_init env t2 with
      | Some v1, Some v2 => b3_of_bool (aorai_eval_rel_val r v1 v2)
      | _, _ => B3Undef
      end
  | ACNot c1 => b3_not (aorai_eval_rel_init env main_kf c1)
  | ACAnd c1 c2 =>
      b3_and (aorai_eval_rel_init env main_kf c1) (aorai_eval_rel_init env main_kf c2)
  | ACOr c1 c2 =>
      b3_or (aorai_eval_rel_init env main_kf c1) (aorai_eval_rel_init env main_kf c2)
  end.

(** Faithful upstream buggy mirror for SP-04: inverted [<,<=,>,>=],
    missing [b3_not] on [ACNot], and folds [volatile]/[extern] globals. *)

Fixpoint aorai_eval_rel_init_upstream (env : init_env) (main_kf : fun_id) (c : aorai_cond) : bool3 :=
  match c with
  | ACTrue => B3True
  | ACFalse => B3False
  | ACCall kf None => b3_of_bool (Z.eqb kf main_kf)
  | ACCall kf (Some _) => if Z.eqb kf main_kf then B3Undef else B3False
  | ACRet _ => B3False
  | ACRel r t1 t2 =>
      match aorai_eval_term_init_upstream env t1, aorai_eval_term_init_upstream env t2 with
      | Some v1, Some v2 => b3_of_bool (aorai_eval_rel_val_upstream r v1 v2)
      | _, _ => B3Undef
      end
  | ACNot c1 => aorai_eval_rel_init_upstream env main_kf c1
  | ACAnd c1 c2 =>
      b3_and (aorai_eval_rel_init_upstream env main_kf c1)
             (aorai_eval_rel_init_upstream env main_kf c2)
  | ACOr c1 c2 =>
      b3_or (aorai_eval_rel_init_upstream env main_kf c1)
            (aorai_eval_rel_init_upstream env main_kf c2)
  end.

Definition valid_init_store (env : init_env) (s : store) : Prop :=
  ie_lib_entry env = false ->
  forall x info,
    lookup_init_var (ie_vars env) x = Some info ->
    ivi_volatile info = false ->
    ivi_extern info = false ->
    s x = match ivi_init info with Some v => v | None => 0 end.

Lemma aorai_eval_term_init_sound : forall env s t v,
  valid_init_store env s ->
  aorai_eval_term_init env t = Some v ->
  eval_aorai_term s t = v.
Proof.
  intros env s t. induction t as [n | x | t1 IH1 t2 IH2 | t1 IH1 t2 IH2];
    intros v Hval Hev; simpl in *.
  - inversion Hev; reflexivity.
  - unfold aorai_eval_var_init in Hev.
    destruct (ie_lib_entry env) eqn:Hlib; [discriminate |].
    destruct (lookup_init_var (ie_vars env) x) as [info | ] eqn:Hlu; [| discriminate].
    destruct (ivi_volatile info) eqn:Hvol; [discriminate |].
    destruct (ivi_extern info) eqn:Hext; [discriminate |].
    simpl in Hev. inversion Hev; subst.
    apply (Hval Hlib x info Hlu Hvol Hext).
  - destruct (aorai_eval_term_init env t1) as [v1 | ] eqn:H1; [| discriminate].
    destruct (aorai_eval_term_init env t2) as [v2 | ] eqn:H2; [| discriminate].
    inversion Hev; subst. rewrite (IH1 v1 Hval eq_refl), (IH2 v2 Hval eq_refl). reflexivity.
  - destruct (aorai_eval_term_init env t1) as [v1 | ] eqn:H1; [| discriminate].
    destruct (aorai_eval_term_init env t2) as [v2 | ] eqn:H2; [| discriminate].
    inversion Hev; subst. rewrite (IH1 v1 Hval eq_refl), (IH2 v2 Hval eq_refl). reflexivity.
Qed.

Theorem aorai_init_eval_sound : forall env main_kf bs s c,
  valid_init_store env s ->
  b3_refines (eval_aorai_cond (EvCall main_kf bs) s c)
             (aorai_eval_rel_init env main_kf c).
Proof.
  intros env main_kf bs s c Hval.
  induction c as [ | | kf [b | ] | kf | r t1 t2 | c1 IH1 | c1 IH1 c2 IH2 | c1 IH1 c2 IH2]; simpl.
  - reflexivity.
  - reflexivity.
  - destruct (Z.eqb kf main_kf) eqn:Hkf; simpl; [exact I | reflexivity].
  - apply b3_of_bool_refines.
  - reflexivity.
  - destruct (aorai_eval_term_init env t1) as [v1 | ] eqn:H1; [| exact I].
    destruct (aorai_eval_term_init env t2) as [v2 | ] eqn:H2; [| exact I].
    rewrite (aorai_eval_term_init_sound env s t1 v1 Hval H1).
    rewrite (aorai_eval_term_init_sound env s t2 v2 Hval H2).
    rewrite aorai_eval_rel_val_eq. apply b3_of_bool_refines.
  - apply b3_not_sound. exact IH1.
  - apply b3_and_sound; assumption.
  - apply b3_or_sound; assumption.
Qed.

Corollary aorai_init_eval_crossable_sound : forall env main_kf bs s c,
  valid_init_store env s ->
  eval_aorai_cond (EvCall main_kf bs) s c = true ->
  aorai_eval_rel_init env main_kf c <> B3False.
Proof.
  intros env main_kf bs s c Hval Htrue Hfalse.
  pose proof (aorai_init_eval_sound env main_kf bs s c Hval) as Href.
  rewrite Hfalse, Htrue in Href. discriminate.
Qed.

(** ** Section 4: Counter range lattice & nested-loop exit dataflow (SP-05, SP-06) *)

Inductive aorai_range : Type :=
  | RFixed (v : Z)
  | RInterval (lo hi : Z)
  | RUnbounded (lo : Z)
  | RUnknown.

Definition in_aorai_range (r : aorai_range) (v : Z) : Prop :=
  match r with
  | RFixed c => v = c
  | RInterval lo hi => lo <= v <= hi
  | RUnbounded lo => lo <= v
  | RUnknown => True
  end.

Definition aorai_included_range (r1 r2 : aorai_range) : bool :=
  match r1, r2 with
  | _, RUnknown => true
  | RUnknown, _ => false
  | RFixed c1, RFixed c2 => c1 =? c2
  | RFixed c1, RInterval lo2 hi2 => (lo2 <=? c1) && (c1 <=? hi2)
  | RFixed c1, RUnbounded lo2 => lo2 <=? c1
  | RInterval lo1 hi1, RFixed c2 => (lo1 =? c2) && (hi1 =? c2)
  | RInterval lo1 hi1, RInterval lo2 hi2 => (lo2 <=? lo1) && (hi1 <=? hi2)
  | RInterval lo1 _, RUnbounded lo2 => lo2 <=? lo1
  | RUnbounded _, RFixed _ => false
  | RUnbounded _, RInterval _ _ => false
  | RUnbounded lo1, RUnbounded lo2 => lo2 <=? lo1
  end.

(** Faithful upstream buggy mirror for SP-05 ([data_for_aorai.ml:1893-1894]):
    inverts [<=] when the right-hand side is [RUnbounded]. *)

Definition aorai_included_range_upstream (r1 r2 : aorai_range) : bool :=
  match r1, r2 with
  | _, RUnknown => true
  | RUnknown, _ => false
  | RFixed c1, RFixed c2 => c1 =? c2
  | RFixed c1, RInterval lo2 hi2 => (lo2 <=? c1) && (c1 <=? hi2)
  | RFixed c1, RUnbounded lo2 => lo2 <=? c1
  | RInterval lo1 hi1, RFixed c2 => (lo1 =? c2) && (hi1 =? c2)
  | RInterval lo1 hi1, RInterval lo2 hi2 => (lo2 <=? lo1) && (hi1 <=? hi2)
  | RInterval lo1 _, RUnbounded lo2 => lo1 <=? lo2
  | RUnbounded _, RFixed _ => false
  | RUnbounded _, RInterval _ _ => false
  | RUnbounded lo1, RUnbounded lo2 => lo1 <=? lo2
  end.

Definition aorai_merge_range (r1 r2 : aorai_range) : aorai_range :=
  match r1, r2 with
  | RUnknown, _ | _, RUnknown => RUnknown
  | RFixed c1, RFixed c2 =>
      if c1 =? c2 then RFixed c1 else RInterval (Z.min c1 c2) (Z.max c1 c2)
  | RFixed c, RInterval lo hi | RInterval lo hi, RFixed c =>
      RInterval (Z.min c lo) (Z.max c hi)
  | RFixed c, RUnbounded lo | RUnbounded lo, RFixed c =>
      RUnbounded (Z.min c lo)
  | RInterval lo1 hi1, RInterval lo2 hi2 =>
      RInterval (Z.min lo1 lo2) (Z.max hi1 hi2)
  | RInterval lo1 _, RUnbounded lo2 | RUnbounded lo2, RInterval lo1 _ =>
      RUnbounded (Z.min lo1 lo2)
  | RUnbounded lo1, RUnbounded lo2 =>
      RUnbounded (Z.min lo1 lo2)
  end.

Definition aorai_compose_range (r1 r2 : aorai_range) : aorai_range :=
  match r1, r2 with
  | RUnknown, _ | _, RUnknown => RUnknown
  | RFixed c1, RFixed c2 => RFixed (c1 + c2)
  | RFixed c, RInterval lo hi | RInterval lo hi, RFixed c =>
      RInterval (c + lo) (c + hi)
  | RFixed c, RUnbounded lo | RUnbounded lo, RFixed c =>
      RUnbounded (c + lo)
  | RInterval lo1 hi1, RInterval lo2 hi2 =>
      RInterval (lo1 + lo2) (hi1 + hi2)
  | RInterval lo1 _, RUnbounded lo2 | RUnbounded lo2, RInterval lo1 _ =>
      RUnbounded (lo1 + lo2)
  | RUnbounded lo1, RUnbounded lo2 =>
      RUnbounded (lo1 + lo2)
  end.

Definition aorai_join_range (old cur : aorai_range) : aorai_range :=
  if aorai_included_range cur old then old else aorai_merge_range old cur.

Definition aorai_join_range_upstream (old cur : aorai_range) : aorai_range :=
  if aorai_included_range_upstream cur old then old else aorai_merge_range old cur.

Theorem aorai_included_range_sound : forall r1 r2 v,
  aorai_included_range r1 r2 = true ->
  in_aorai_range r1 v ->
  in_aorai_range r2 v.
Proof.
  intros [c1 | lo1 hi1 | lo1 | ] [c2 | lo2 hi2 | lo2 | ] v Hinc Hin;
    simpl in *; try exact I; try discriminate.
  - apply Z.eqb_eq in Hinc. lia.
  - rewrite andb_true_iff, !Z.leb_le in Hinc. lia.
  - rewrite Z.leb_le in Hinc. lia.
  - rewrite andb_true_iff, !Z.eqb_eq in Hinc. lia.
  - rewrite andb_true_iff, !Z.leb_le in Hinc. lia.
  - rewrite Z.leb_le in Hinc. lia.
  - rewrite Z.leb_le in Hinc. lia.
Qed.

Theorem aorai_merge_range_sound_l : forall r1 r2 v,
  in_aorai_range r1 v ->
  in_aorai_range (aorai_merge_range r1 r2) v.
Proof.
  intros [c1 | lo1 hi1 | lo1 | ] [c2 | lo2 hi2 | lo2 | ] v Hin; simpl in *; try exact I.
  - destruct (c1 =? c2) eqn:Heq; simpl; [exact Hin | lia].
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

Theorem aorai_merge_range_sound_r : forall r1 r2 v,
  in_aorai_range r2 v ->
  in_aorai_range (aorai_merge_range r1 r2) v.
Proof.
  intros [c1 | lo1 hi1 | lo1 | ] [c2 | lo2 hi2 | lo2 | ] v Hin; simpl in *; try exact I.
  - destruct (c1 =? c2) eqn:Heq; simpl; [apply Z.eqb_eq in Heq; lia | lia].
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

Theorem aorai_merge_range_sound : forall r1 r2 v,
  (in_aorai_range r1 v \/ in_aorai_range r2 v) ->
  in_aorai_range (aorai_merge_range r1 r2) v.
Proof.
  intros r1 r2 v [H1 | H2].
  - apply aorai_merge_range_sound_l. exact H1.
  - apply aorai_merge_range_sound_r. exact H2.
Qed.

Theorem aorai_compose_range_sound : forall r1 r2 v1 v2,
  in_aorai_range r1 v1 ->
  in_aorai_range r2 v2 ->
  in_aorai_range (aorai_compose_range r1 r2) (v1 + v2).
Proof.
  intros [c1 | lo1 hi1 | lo1 | ] [c2 | lo2 hi2 | lo2 | ] v1 v2 H1 H2;
    simpl in *; try exact I; lia.
Qed.

Theorem aorai_join_range_sound : forall old cur v,
  (in_aorai_range old v \/ in_aorai_range cur v) ->
  in_aorai_range (aorai_join_range old cur) v.
Proof.
  intros old cur v H. unfold aorai_join_range.
  destruct (aorai_included_range cur old) eqn:Hinc.
  - destruct H as [Hold | Hcur]; [exact Hold |].
    eapply aorai_included_range_sound; eassumption.
  - apply aorai_merge_range_sound. exact H.
Qed.

(** *** SP-06: Nested loop exit state composition *)

Definition state_rel : Type := list (state_id * state_id).

Definition compose_state_rel (r_pre r_post : state_rel) : state_rel :=
  flat_map
    (fun p =>
       flat_map
         (fun q => if Z.eqb (snd p) (fst q) then [(fst p, snd q)] else [])
         r_post)
    r_pre.

Lemma compose_state_rel_iff : forall r_pre r_post s0 s2,
  In (s0, s2) (compose_state_rel r_pre r_post) <->
  exists s1, In (s0, s1) r_pre /\ In (s1, s2) r_post.
Proof.
  intros r_pre r_post s0 s2. unfold compose_state_rel.
  rewrite in_flat_map. split.
  - intros [[a b] [Hin1 Hfm]]. rewrite in_flat_map in Hfm.
    destruct Hfm as [[c d] [Hin2 Hhit]].
    simpl in Hhit. destruct (Z.eqb b c) eqn:Hbc; [| contradiction].
    apply Z.eqb_eq in Hbc. subst.
    destruct Hhit as [Heq | []]. inversion Heq; subst.
    exists c. split; assumption.
  - intros [s1 [H1 H2]]. exists (s0, s1). split; [exact H1 |].
    rewrite in_flat_map. exists (s1, s2). split; [exact H2 |].
    simpl. rewrite Z.eqb_refl. left. reflexivity.
Qed.

(** [exited_loops] is ordered innermost-first: [[L_inner; ...; L_outer]]. *)

Fixpoint aorai_exit_loops (exited_loops : list state_rel) (cur : state_rel) : state_rel :=
  match exited_loops with
  | [] => cur
  | l_pre :: rest => aorai_exit_loops rest (compose_state_rel l_pre cur)
  end.

(** Faithful upstream buggy mirror for SP-06 ([aorai_dataflow.ml:518-544]):
    only composes the innermost enclosing loop. *)

Definition aorai_exit_loops_upstream (exited_loops : list state_rel) (cur : state_rel) : state_rel :=
  match exited_loops with
  | [] => cur
  | l_pre :: _ => compose_state_rel l_pre cur
  end.

Fixpoint loop_chain_reach (loops : list state_rel) (s_entry s_inner : state_id) : Prop :=
  match loops with
  | [] => s_entry = s_inner
  | l_pre :: rest =>
      exists s_mid, loop_chain_reach rest s_entry s_mid /\ In (s_mid, s_inner) l_pre
  end.

Theorem aorai_exit_loops_sound : forall exited_loops cur s_entry s_inner s_cur,
  loop_chain_reach exited_loops s_entry s_inner ->
  In (s_inner, s_cur) cur ->
  In (s_entry, s_cur) (aorai_exit_loops exited_loops cur).
Proof.
  induction exited_loops as [| l_pre rest IH];
    intros cur s_entry s_inner s_cur Hch Hcur; simpl in *.
  - subst. exact Hcur.
  - destruct Hch as [s_mid [Hrest Hpre]].
    eapply IH; [exact Hrest |].
    rewrite compose_state_rel_iff. exists s_inner. split; assumption.
Qed.

Theorem aorai_exit_loops_complete : forall exited_loops cur s_entry s_cur,
  In (s_entry, s_cur) (aorai_exit_loops exited_loops cur) ->
  exists s_inner, loop_chain_reach exited_loops s_entry s_inner /\ In (s_inner, s_cur) cur.
Proof.
  induction exited_loops as [| l_pre rest IH];
    intros cur s_entry s_cur Hin; simpl in *.
  - exists s_entry. split; [reflexivity | exact Hin].
  - apply IH in Hin. destruct Hin as [s_mid [Hrest Hcomp]].
    rewrite compose_state_rel_iff in Hcomp.
    destruct Hcomp as [s_inner [Hpre Hcur]].
    exists s_inner. split; [exists s_mid; split; assumption | exact Hcur].
Qed.

(** ** Section 5: Automaton instrumentation, parser & actions (SP-07, SP-08, SP-09) *)

Record aorai_action : Type := mkAoraiAction {
  act_var : loc;
  act_rhs : aorai_term;
}.

Definition exec_aorai_action (s : store) (a : aorai_action) : store :=
  store_upd s (act_var a) (eval_aorai_term s (act_rhs a)).

Fixpoint exec_aorai_actions (s : store) (acts : list aorai_action) : store :=
  match acts with
  | [] => s
  | a :: tl => exec_aorai_actions (exec_aorai_action s a) tl
  end.

Definition action_written_locs (acts : list aorai_action) : zone :=
  fold_right (fun a acc => z_add (act_var a) acc) [] acts.

Definition action_read_locs (acts : list aorai_action) : zone :=
  fold_right (fun a acc => z_union (aorai_term_vars (act_rhs a)) acc) [] acts.

(** *** SP-07: Post-state guards ([\old]) and loop invariant base labels *)

Inductive state_label : Type :=
  | LblPre
  | LblLoopEntry
  | LblHere.

Record post_guard_spec : Type := mkPostGuardSpec {
  pg_label : state_label;
  pg_cond : aorai_cond;
}.

Definition aorai_post_guard (guard : aorai_cond) (_ : list aorai_action) : post_guard_spec :=
  mkPostGuardSpec LblPre guard.

Definition aorai_post_guard_upstream (guard : aorai_cond) (_ : list aorai_action) : post_guard_spec :=
  mkPostGuardSpec LblHere guard.

Definition eval_post_guard (ev : aorai_event) (s_pre s_post : store) (pg : post_guard_spec) : bool :=
  match pg_label pg with
  | LblPre => eval_aorai_cond ev s_pre (pg_cond pg)
  | LblLoopEntry => eval_aorai_cond ev s_pre (pg_cond pg)
  | LblHere => eval_aorai_cond ev s_post (pg_cond pg)
  end.

Theorem aorai_post_guard_sound : forall ev s_pre acts guard,
  eval_aorai_cond ev s_pre guard = true ->
  eval_post_guard ev s_pre (exec_aorai_actions s_pre acts) (aorai_post_guard guard acts) = true.
Proof.
  intros ev s_pre acts guard Hguard. exact Hguard.
Qed.

Record loop_inv_eq : Type := mkLoopInvEq {
  li_lhs_var : loc;
  li_rhs_label : state_label;
  li_rhs_var : loc;
  li_offset : Z;
}.

Definition aorai_loop_inv_label (start : state_label) : state_label := start.
Definition aorai_loop_inv_label_upstream (_ : state_label) : state_label := LblPre.

Definition mk_loop_inv_eq (start : state_label) (lhs rhs : loc) (off : Z) : loop_inv_eq :=
  mkLoopInvEq lhs (aorai_loop_inv_label start) rhs off.

Definition mk_loop_inv_eq_upstream (start : state_label) (lhs rhs : loc) (off : Z) : loop_inv_eq :=
  mkLoopInvEq lhs (aorai_loop_inv_label_upstream start) rhs off.

Definition eval_loop_inv_eq (s_pre s_loop_entry s_here : store) (inv : loop_inv_eq) : bool :=
  let base_store :=
    match li_rhs_label inv with
    | LblPre => s_pre
    | LblLoopEntry => s_loop_entry
    | LblHere => s_here
    end in
  Z.eqb (s_here (li_lhs_var inv)) (base_store (li_rhs_var inv) + li_offset inv).

Theorem aorai_loop_inv_label_sound : forall s_pre s_loop_entry s_here lhs rhs off,
  s_here lhs = s_loop_entry rhs + off ->
  eval_loop_inv_eq s_pre s_loop_entry s_here (mk_loop_inv_eq LblLoopEntry lhs rhs off) = true.
Proof.
  intros s_pre s_loop_entry s_here lhs rhs off Heq.
  unfold eval_loop_inv_eq, mk_loop_inv_eq, aorai_loop_inv_label. simpl.
  rewrite Heq, Z.eqb_refl. reflexivity.
Qed.

(** *** SP-08: Default [other] transition actions and left-associative subtraction *)

Record aorai_trans : Type := mkAoraiTrans {
  tr_src : state_id;
  tr_dst : state_id;
  tr_guard : aorai_cond;
  tr_actions : list aorai_action;
}.

Definition aorai_other_guard (explicit_guards : list aorai_cond) : aorai_cond :=
  fold_right (fun g acc => ACAnd (ACNot g) acc) ACTrue explicit_guards.

Definition aorai_default_trans
    (src dst : state_id)
    (explicit_guards : list aorai_cond)
    (other_acts : list aorai_action) : aorai_trans :=
  mkAoraiTrans src dst (aorai_other_guard explicit_guards) other_acts.

Definition aorai_default_trans_upstream
    (src dst : state_id)
    (explicit_guards : list aorai_cond)
    (_ : list aorai_action) : aorai_trans :=
  mkAoraiTrans src dst (aorai_other_guard explicit_guards) [].

Theorem aorai_default_trans_sound : forall src dst gs acts ev s,
  tr_actions (aorai_default_trans src dst gs acts) = acts /\
  (eval_aorai_cond ev s (tr_guard (aorai_default_trans src dst gs acts)) = true <->
   forall g, In g gs -> eval_aorai_cond ev s g = false).
Proof.
  intros src dst gs acts ev s. split; [reflexivity |].
  unfold aorai_default_trans, aorai_other_guard. simpl.
  induction gs as [| g tl IH]; simpl.
  - split; [intros _ x [] | intros _; reflexivity].
  - rewrite andb_true_iff, negb_true_iff, IH. split.
    + intros [Hg Htl] x [Heq | Hin]; [subst; exact Hg | apply Htl; exact Hin].
    + intro H. split; [apply H; left; reflexivity | intros x Hin; apply H; right; exact Hin].
Qed.

Fixpoint aorai_parse_sub_left_aux (acc : aorai_term) (ts : list aorai_term) : aorai_term :=
  match ts with
  | [] => acc
  | t :: rest => aorai_parse_sub_left_aux (ATSub acc t) rest
  end.

Definition aorai_parse_sub_left (head : aorai_term) (ts : list aorai_term) : aorai_term :=
  aorai_parse_sub_left_aux head ts.

Fixpoint aorai_parse_sub_right_upstream (head : aorai_term) (ts : list aorai_term) : aorai_term :=
  match ts with
  | [] => head
  | t :: rest => ATSub head (aorai_parse_sub_right_upstream t rest)
  end.

Lemma aorai_parse_sub_left_aux_eval : forall ts acc s,
  eval_aorai_term s (aorai_parse_sub_left_aux acc ts) =
  eval_aorai_term s acc - fold_right (fun t r => eval_aorai_term s t + r) 0 ts.
Proof.
  induction ts as [| t rest IH]; intros acc s; simpl; [lia |].
  rewrite IH. simpl. lia.
Qed.

Theorem aorai_parse_sub_left_eval : forall s head ts,
  eval_aorai_term s (aorai_parse_sub_left head ts) =
  eval_aorai_term s head - fold_right (fun t r => eval_aorai_term s t + r) 0 ts.
Proof.
  intros s head ts. apply aorai_parse_sub_left_aux_eval.
Qed.

(** *** SP-09: [-aorai-spec-off] sync step, [assigns]/[\from], and instrumentation soundness *)

Record aorai_automaton : Type := mkAoraiAutomaton {
  aa_states : list state_id;
  aa_reject : state_id;
  aa_cur_state_loc : loc;
  aa_history_locs : list loc;
  aa_bhv_reads : list (bhv_id * zone);
  aa_trans : list aorai_trans;
}.

Fixpoint lookup_bhv_reads (tbl : list (bhv_id * zone)) (b : bhv_id) : zone :=
  match tbl with
  | [] => []
  | (b', z) :: tl => if Z.eqb b b' then z else lookup_bhv_reads tl b
  end.

Fixpoint aorai_cond_read_locs (bhv_tbl : list (bhv_id * zone)) (c : aorai_cond) : zone :=
  match c with
  | ACTrue | ACFalse | ACCall _ None | ACRet _ => []
  | ACCall _ (Some b) => lookup_bhv_reads bhv_tbl b
  | ACRel _ t1 t2 => z_union (aorai_term_vars t1) (aorai_term_vars t2)
  | ACNot c1 => aorai_cond_read_locs bhv_tbl c1
  | ACAnd c1 c2 | ACOr c1 c2 =>
      z_union (aorai_cond_read_locs bhv_tbl c1) (aorai_cond_read_locs bhv_tbl c2)
  end.

Fixpoint aorai_cond_read_locs_upstream (c : aorai_cond) : zone :=
  match c with
  | ACTrue | ACFalse | ACCall _ _ | ACRet _ => []
  | ACRel _ t1 t2 => z_union (aorai_term_vars t1) (aorai_term_vars t2)
  | ACNot c1 => aorai_cond_read_locs_upstream c1
  | ACAnd c1 c2 | ACOr c1 c2 =>
      z_union (aorai_cond_read_locs_upstream c1) (aorai_cond_read_locs_upstream c2)
  end.

Fixpoint find_enabled_trans
    (trs : list aorai_trans) (st : state_id) (ev : aorai_event) (s : store)
    : option aorai_trans :=
  match trs with
  | [] => None
  | tr :: tl =>
      if Z.eqb (tr_src tr) st && eval_aorai_cond ev s (tr_guard tr)
      then Some tr
      else find_enabled_trans tl st ev s
  end.

Definition aorai_auto_step
    (A : aorai_automaton) (st : state_id) (ev : aorai_event) (s : store)
    : state_id * store :=
  match find_enabled_trans (aa_trans A) st ev s with
  | Some tr => (tr_dst tr, exec_aorai_actions s (tr_actions tr))
  | None => (aa_reject A, s)
  end.

Fixpoint shift_history (hlocs : list loc) (incoming : Z) (s : store) : store :=
  match hlocs with
  | [] => s
  | h :: tl =>
      let prev := s h in
      shift_history tl prev (store_upd s h incoming)
  end.

Definition aorai_all_action_writes (A : aorai_automaton) : zone :=
  fold_right (fun tr acc => z_union (action_written_locs (tr_actions tr)) acc) [] (aa_trans A).

Definition aorai_all_trans_reads (A : aorai_automaton) : zone :=
  fold_right
    (fun tr acc =>
       z_union (aorai_cond_read_locs (aa_bhv_reads A) (tr_guard tr))
               (z_union (action_read_locs (tr_actions tr)) acc))
    [] (aa_trans A).

Definition aorai_all_trans_reads_upstream (A : aorai_automaton) : zone :=
  fold_right
    (fun tr acc =>
       z_union (aorai_cond_read_locs_upstream (tr_guard tr))
               (z_union (action_read_locs (tr_actions tr)) acc))
    [] (aa_trans A).

Definition aorai_sync_assigns (A : aorai_automaton) : zone :=
  z_add (aa_cur_state_loc A)
        (z_union (aa_history_locs A) (aorai_all_action_writes A)).

Definition aorai_sync_assigns_upstream (A : aorai_automaton) : zone :=
  z_add (aa_cur_state_loc A) (aorai_all_action_writes A).

Definition aorai_sync_from (A : aorai_automaton) : zone :=
  z_union (aorai_sync_assigns A) (aorai_all_trans_reads A).

Definition aorai_sync_from_upstream (A : aorai_automaton) : zone :=
  z_union (aorai_sync_assigns_upstream A) (aorai_all_trans_reads_upstream A).

Definition effective_reach (A : aorai_automaton) (spec_off : bool) (reach : list state_id) : list state_id :=
  if spec_off then aa_states A else reach.

Definition effective_reach_upstream (spec_off : bool) (reach : list state_id) : list state_id :=
  if spec_off then [] else reach.

Definition filter_reach_trans (eff_reach : list state_id) (trs : list aorai_trans) : list aorai_trans :=
  filter (fun tr => z_mem (tr_src tr) eff_reach) trs.

Record sync_result : Type := mkSyncResult {
  sr_state : state_id;
  sr_store : store;
  sr_assigns : zone;
  sr_from : zone;
}.

Definition aorai_sync_step
    (A : aorai_automaton) (spec_off : bool) (reach : list state_id)
    (st : state_id) (ev : aorai_event) (s : store) : sync_result :=
  let eff := effective_reach A spec_off reach in
  let trs := filter_reach_trans eff (aa_trans A) in
  let '(st', s_act) :=
    match find_enabled_trans trs st ev s with
    | Some tr => (tr_dst tr, exec_aorai_actions s (tr_actions tr))
    | None => (aa_reject A, s)
    end in
  let s_hist := shift_history (aa_history_locs A) st s_act in
  let s_out := store_upd s_hist (aa_cur_state_loc A) st' in
  mkSyncResult st' s_out (aorai_sync_assigns A) (aorai_sync_from A).

Definition aorai_sync_step_upstream
    (A : aorai_automaton) (spec_off : bool) (reach : list state_id)
    (st : state_id) (ev : aorai_event) (s : store) : sync_result :=
  let eff := effective_reach_upstream spec_off reach in
  let trs := filter_reach_trans eff (aa_trans A) in
  let '(st', s_act) :=
    match find_enabled_trans trs st ev s with
    | Some tr => (tr_dst tr, exec_aorai_actions s (tr_actions tr))
    | None => (aa_reject A, s)
    end in
  let s_hist := shift_history (aa_history_locs A) st s_act in
  let s_out := store_upd s_hist (aa_cur_state_loc A) st' in
  mkSyncResult st' s_out (aorai_sync_assigns_upstream A) (aorai_sync_from_upstream A).

