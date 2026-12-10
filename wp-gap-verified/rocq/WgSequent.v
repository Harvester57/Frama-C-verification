(** * WgSequent: Infinite-carrier FO sequents over Z, arrays, records, sequences

    Core first-order AST, infinite-carrier [Z] valuation, constructive
    classical validity ([~ (wseq_eval env hs /\ ~ wform_eval env g)]),
    capture-safe variable substitution, and subterm rewriting shared by
    [WgTacticalsA] and [WgTacticalsB].

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: First-order AST over infinite Z, arrays, records, sequences    *)
(* ========================================================================= *)

Unset Elimination Schemes.
Inductive iterm : Type :=
  | IVar : nat -> iterm
  | ICst : Z -> iterm
  | IAdd : iterm -> iterm -> iterm
  | ISub : iterm -> iterm -> iterm
  | ILand : iterm -> iterm -> iterm
  | ILor : iterm -> iterm -> iterm
  | ILxor : iterm -> iterm -> iterm
  | ILnot : iterm -> iterm
  | ILsl : iterm -> iterm -> iterm
  | ILsr : iterm -> iterm -> iterm
  | IAGet : aterm -> iterm -> iterm
  | IRGet : rterm -> nat -> iterm
  | IFun : nat -> list iterm -> iterm
with aterm : Type :=
  | AVar : nat -> aterm
  | ASet : aterm -> iterm -> iterm -> aterm
with rterm : Type :=
  | RVar : nat -> rterm
  | RDef : list (nat * iterm) -> rterm.

Inductive sterm : Type :=
  | SVar : nat -> sterm
  | SNil : sterm
  | SSingle : iterm -> sterm
  | SConcat : list sterm -> sterm
  | SRepeat : sterm -> iterm -> sterm.
Set Elimination Schemes.

Inductive wform : Type :=
  | WTrue : wform
  | WFalse : wform
  | WEq : iterm -> iterm -> wform
  | WNeq : iterm -> iterm -> wform
  | WLe : iterm -> iterm -> wform
  | WLt : iterm -> iterm -> wform
  | WAEq : aterm -> aterm -> wform
  | WANeq : aterm -> aterm -> wform
  | WREq : rterm -> rterm -> list nat -> wform
  | WRNeq : rterm -> rterm -> list nat -> wform
  | WSEq : sterm -> sterm -> wform
  | WPred : nat -> list iterm -> wform
  | WIsCint : Z -> Z -> iterm -> wform
  | WNot : wform -> wform
  | WAnd : wform -> wform -> wform
  | WOr : wform -> wform -> wform
  | WImp : wform -> wform -> wform
  | WXor : wform -> wform -> wform
  | WForall : nat -> wform -> wform
  | WExists : nat -> wform -> wform.

Unset Elimination Schemes.
Inductive wstep : Type :=
  | SHave : wform -> wstep
  | SBranch : wform -> list wstep -> list wstep -> wstep
  | SEither : list (list wstep) -> wstep.
Set Elimination Schemes.

Definition wseq := list wstep.
Definition wsequent := (wseq * wform)%type.
Definition wtactic := wsequent -> option (list wsequent).

(* ========================================================================= *)
(* Section 2: Infinite-carrier valuation and constructive classical validity *)
(* ========================================================================= *)

Record wenv : Type := mkwenv {
  env_i : nat -> Z;
  env_a : nat -> Z -> Z;
  env_r : nat -> nat -> Z;
  env_s : nat -> list Z;
  env_f : nat -> list Z -> Z;
  env_p : nat -> list Z -> Prop;
}.

Definition upd_i (e : wenv) (x : nat) (v : Z) : wenv :=
  mkwenv
    (fun y => if Nat.eqb x y then v else env_i e y)
    (env_a e) (env_r e) (env_s e) (env_f e) (env_p e).

Fixpoint list_repeat_z (l : list Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S k => l ++ list_repeat_z l k
  end.

Definition z_repeat_list (l : list Z) (n : Z) : list Z :=
  if Z.leb n 0 then [] else list_repeat_z l (Z.to_nat n).

Definition array_upd (m : Z -> Z) (i v : Z) : Z -> Z :=
  fun j => if Z.eqb j i then v else m j.

Fixpoint lookup_field (fvs : list (nat * iterm)) (f : nat) (ev : iterm -> Z) : Z :=
  match fvs with
  | [] => 0
  | (f0, v) :: rest => if Nat.eqb f f0 then ev v else lookup_field rest f ev
  end.

Fixpoint ieval (e : wenv) (t : iterm) : Z :=
  match t with
  | IVar x => env_i e x
  | ICst z => z
  | IAdd a b => ieval e a + ieval e b
  | ISub a b => ieval e a - ieval e b
  | ILand a b => Z.land (ieval e a) (ieval e b)
  | ILor a b => Z.lor (ieval e a) (ieval e b)
  | ILxor a b => Z.lxor (ieval e a) (ieval e b)
  | ILnot a => Z.lnot (ieval e a)
  | ILsl a b => Z.shiftl (ieval e a) (ieval e b)
  | ILsr a b => Z.shiftr (ieval e a) (ieval e b)
  | IAGet a idx => aeval e a (ieval e idx)
  | IRGet r f => reval e r f
  | IFun fn args =>
      env_f e fn ((fix go (l : list iterm) : list Z :=
        match l with [] => [] | u :: us => ieval e u :: go us end) args)
  end
with aeval (e : wenv) (a : aterm) : Z -> Z :=
  match a with
  | AVar x => env_a e x
  | ASet a0 i v => array_upd (aeval e a0) (ieval e i) (ieval e v)
  end
with reval (e : wenv) (r : rterm) : nat -> Z :=
  match r with
  | RVar x => env_r e x
  | RDef fvs => fun f =>
      (fix go (l : list (nat * iterm)) : Z :=
        match l with
        | [] => 0
        | (f0, v) :: rest => if Nat.eqb f f0 then ieval e v else go rest
        end) fvs
  end.

Fixpoint seval (e : wenv) (s : sterm) : list Z :=
  match s with
  | SVar x => env_s e x
  | SNil => []
  | SSingle t => [ieval e t]
  | SConcat xs =>
      (fix go (l : list sterm) : list Z :=
        match l with [] => [] | u :: us => seval e u ++ go us end) xs
  | SRepeat a n => z_repeat_list (seval e a) (ieval e n)
  end.

Definition arr_eq (m1 m2 : Z -> Z) : Prop := forall k : Z, m1 k = m2 k.

Definition rec_eq (r1 r2 : nat -> Z) (flds : list nat) : Prop :=
  forall f : nat, In f flds -> r1 f = r2 f.

Fixpoint wform_eval (e : wenv) (p : wform) : Prop :=
  match p with
  | WTrue => True
  | WFalse => False
  | WEq a b => ieval e a = ieval e b
  | WNeq a b => ieval e a <> ieval e b
  | WLe a b => ieval e a <= ieval e b
  | WLt a b => ieval e a < ieval e b
  | WAEq a b => arr_eq (aeval e a) (aeval e b)
  | WANeq a b => ~ arr_eq (aeval e a) (aeval e b)
  | WREq r1 r2 fs => rec_eq (reval e r1) (reval e r2) fs
  | WRNeq r1 r2 fs => ~ rec_eq (reval e r1) (reval e r2) fs
  | WSEq s1 s2 => seval e s1 = seval e s2
  | WPred pr args => env_p e pr (map (ieval e) args)
  | WIsCint lo hi a => lo <= ieval e a <= hi
  | WNot q => ~ wform_eval e q
  | WAnd p1 p2 => wform_eval e p1 /\ wform_eval e p2
  | WOr p1 p2 => wform_eval e p1 \/ wform_eval e p2
  | WImp p1 p2 => wform_eval e p1 -> wform_eval e p2
  | WXor p1 p2 => (wform_eval e p1 /\ ~ wform_eval e p2) \/ (~ wform_eval e p1 /\ wform_eval e p2)
  | WForall x q => forall v : Z, wform_eval (upd_i e x v) q
  | WExists x q => exists v : Z, wform_eval (upd_i e x v) q
  end.

Fixpoint wstep_eval (e : wenv) (st : wstep) : Prop :=
  let fix go_seq (sq : list wstep) : Prop :=
    match sq with
    | [] => True
    | s :: rest => wstep_eval e s /\ go_seq rest
    end in
  match st with
  | SHave p => wform_eval e p
  | SBranch c sq1 sq2 =>
      (wform_eval e c -> go_seq sq1) /\
      (~ wform_eval e c -> go_seq sq2)
  | SEither bs =>
      (fix go_bs (l : list (list wstep)) : Prop :=
        match l with
        | [] => False
        | b :: rest => go_seq b \/ go_bs rest
        end) bs
  end.

Fixpoint wseq_eval (e : wenv) (sq : wseq) : Prop :=
  match sq with
  | [] => True
  | st :: rest => wstep_eval e st /\ wseq_eval e rest
  end.

Definition wrefutes (e : wenv) (sq : wsequent) : Prop :=
  wseq_eval e (fst sq) /\ ~ wform_eval e (snd sq).

Definition wvalid (sq : wsequent) : Prop :=
  forall e : wenv, ~ wrefutes e sq.

Definition wall_valid (sqs : list wsequent) : Prop :=
  forall s, In s sqs -> wvalid s.

Definition wtactical_sound (t : wtactic) : Prop :=
  forall sq subs, t sq = Some subs -> wall_valid subs -> wvalid sq.

Lemma use_valid : forall subs s env,
  wall_valid subs -> In s subs -> wrefutes env s -> False.
Proof. intros subs s env Hv Hin Hr. exact (Hv s Hin env Hr). Qed.

Lemma wseq_eval_app : forall e s1 s2,
  wseq_eval e (s1 ++ s2) <-> wseq_eval e s1 /\ wseq_eval e s2.
Proof.
  intros e s1 s2. induction s1 as [|st s1 IH]; simpl; tauto.
Qed.

Lemma wstep_eval_either_single : forall e sq,
  wseq_eval e sq -> wstep_eval e (SEither [sq]).
Proof.
  intros e sq H. simpl. left. induction sq as [|s rest IH]; simpl in *; [exact I|].
  destruct H as [Hs Hr]. split; [exact Hs | exact (IH Hr)].
Qed.

Lemma wseq_eval_nth : forall e sq k st,
  nth_error sq k = Some st -> wseq_eval e sq -> wstep_eval e st.
Proof.
  intros e sq. induction sq as [|s rest IH]; intros [|k] st Hn He; simpl in *.
  - discriminate.
  - discriminate.
  - injection Hn as <-. exact (proj1 He).
  - exact (IH k st Hn (proj2 He)).
Qed.

Definition wconj (ps : list wform) : wform :=
  fold_right WAnd WTrue ps.

Definition wdisj (ps : list wform) : wform :=
  fold_right WOr WFalse ps.

Lemma wconj_eval : forall e ps,
  wform_eval e (wconj ps) <-> (forall p, In p ps -> wform_eval e p).
Proof.
  intros e ps. induction ps as [|p ps IH]; simpl.
  - split; [intros _ q [] | intros _; exact I].
  - split.
    + intros [Hp Hps] q [<- | Hin]; [exact Hp | apply IH; assumption].
    + intros H. split; [apply H; left; reflexivity | apply IH; intros q Hq; apply H; right; exact Hq].
Qed.

Lemma wdisj_eval : forall e ps,
  wform_eval e (wdisj ps) <-> (exists p, In p ps /\ wform_eval e p).
Proof.
  intros e ps. induction ps as [|p ps IH]; simpl.
  - split; [intros [] | intros [q [[] _]]].
  - split.
    + intros [Hp | Hps].
      * exists p. split; [left; reflexivity | exact Hp].
      * apply IH in Hps. destruct Hps as [q [Hq Hqv]]. exists q. split; [right; exact Hq | exact Hqv].
    + intros [q [[<- | Hq] Hqv]].
      * left. exact Hqv.
      * right. apply IH. exists q. split; assumption.
Qed.

(* ========================================================================= *)
(* Section 3: Decidable syntactic equality, freshness, and safe substitution *)
(* ========================================================================= *)

Fixpoint list_eqb {A : Type} (eqb : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => eqb x y && list_eqb eqb xs ys
  | _, _ => false
  end.

Lemma list_eqb_eq : forall {A : Type} (eqb : A -> A -> bool),
  (forall x y, eqb x y = true -> x = y) ->
  forall l1 l2, list_eqb eqb l1 l2 = true -> l1 = l2.
Proof.
  intros A eqb H l1. induction l1 as [|x xs IH]; intros [|y ys] He; simpl in *; try discriminate.
  - reflexivity.
  - apply andb_true_iff in He. destruct He as [Hxy Hxs].
    f_equal; [apply H; exact Hxy | apply IH; exact Hxs].
Qed.

Fixpoint iterm_eqb (t1 t2 : iterm) : bool :=
  match t1, t2 with
  | IVar x, IVar y => Nat.eqb x y
  | ICst a, ICst b => Z.eqb a b
  | IAdd a1 b1, IAdd a2 b2 => iterm_eqb a1 a2 && iterm_eqb b1 b2
  | ISub a1 b1, ISub a2 b2 => iterm_eqb a1 a2 && iterm_eqb b1 b2
  | ILand a1 b1, ILand a2 b2 => iterm_eqb a1 a2 && iterm_eqb b1 b2
  | ILor a1 b1, ILor a2 b2 => iterm_eqb a1 a2 && iterm_eqb b1 b2
  | ILxor a1 b1, ILxor a2 b2 => iterm_eqb a1 a2 && iterm_eqb b1 b2
  | ILnot a1, ILnot a2 => iterm_eqb a1 a2
  | ILsl a1 b1, ILsl a2 b2 => iterm_eqb a1 a2 && iterm_eqb b1 b2
  | ILsr a1 b1, ILsr a2 b2 => iterm_eqb a1 a2 && iterm_eqb b1 b2
  | IAGet a1 i1, IAGet a2 i2 => aterm_eqb a1 a2 && iterm_eqb i1 i2
  | IRGet r1 f1, IRGet r2 f2 => rterm_eqb r1 r2 && Nat.eqb f1 f2
  | IFun f1 l1, IFun f2 l2 =>
      Nat.eqb f1 f2 &&
      (fix go (xs ys : list iterm) : bool :=
        match xs, ys with
        | [], [] => true
        | x :: xr, y :: yr => iterm_eqb x y && go xr yr
        | _, _ => false
        end) l1 l2
  | _, _ => false
  end
with aterm_eqb (a1 a2 : aterm) : bool :=
  match a1, a2 with
  | AVar x, AVar y => Nat.eqb x y
  | ASet a1 i1 v1, ASet a2 i2 v2 => aterm_eqb a1 a2 && iterm_eqb i1 i2 && iterm_eqb v1 v2
  | _, _ => false
  end
with rterm_eqb (r1 r2 : rterm) : bool :=
  match r1, r2 with
  | RVar x, RVar y => Nat.eqb x y
  | RDef l1, RDef l2 =>
      (fix go (xs ys : list (nat * iterm)) : bool :=
        match xs, ys with
        | [], [] => true
        | (k1, v1) :: xr, (k2, v2) :: yr => Nat.eqb k1 k2 && iterm_eqb v1 v2 && go xr yr
        | _, _ => false
        end) l1 l2
  | _, _ => false
  end.

Fixpoint sterm_eqb (s1 s2 : sterm) : bool :=
  match s1, s2 with
  | SVar x, SVar y => Nat.eqb x y
  | SNil, SNil => true
  | SSingle a, SSingle b => iterm_eqb a b
  | SConcat l1, SConcat l2 =>
      (fix go (xs ys : list sterm) : bool :=
        match xs, ys with
        | [], [] => true
        | x :: xr, y :: yr => sterm_eqb x y && go xr yr
        | _, _ => false
        end) l1 l2
  | SRepeat a1 n1, SRepeat a2 n2 => sterm_eqb a1 a2 && iterm_eqb n1 n2
  | _, _ => false
  end.

Lemma iterm_eqb_eq : forall t1 t2, iterm_eqb t1 t2 = true -> t1 = t2
with aterm_eqb_eq : forall a1 a2, aterm_eqb a1 a2 = true -> a1 = a2
with rterm_eqb_eq : forall r1 r2, rterm_eqb r1 r2 = true -> r1 = r2.
Proof.
  - intros [x|a|a1 b1|a1 b1|a1 b1|a1 b1|a1 b1|a1|a1 b1|a1 b1|a1 i1|r1 f1|f1 l1]
           [y|b|a2 b2|a2 b2|a2 b2|a2 b2|a2 b2|a2|a2 b2|a2 b2|a2 i2|r2 f2|f2 l2] H;
      simpl in H; try discriminate.
    + f_equal; apply Nat.eqb_eq; exact H.
    + f_equal; apply Z.eqb_eq; exact H.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; auto.
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; [auto | apply Nat.eqb_eq; exact H2].
    + apply andb_true_iff in H; destruct H as [H1 H2]; f_equal; [apply Nat.eqb_eq; exact H1|].
      revert l2 H2. induction l1 as [|u us IH]; intros [|v vs] H2; simpl in H2; try discriminate; [reflexivity|].
      apply andb_true_iff in H2; destruct H2 as [Hu Hus]; f_equal; [auto | apply IH; exact Hus].
  - intros [x|a1 i1 v1] [y|a2 i2 v2] H; simpl in H; try discriminate.
    + f_equal; apply Nat.eqb_eq; exact H.
    + apply andb_true_iff in H; destruct H as [H12 H3]; apply andb_true_iff in H12; destruct H12 as [H1 H2];
        f_equal; auto.
  - intros [x|l1] [y|l2] H; simpl in H; try discriminate.
    + f_equal; apply Nat.eqb_eq; exact H.
    + f_equal. revert l2 H. induction l1 as [|[k1 v1] us IH]; intros [|[k2 v2] vs] H; simpl in H; try discriminate; [reflexivity|].
      apply andb_true_iff in H; destruct H as [Hkv Hus]; apply andb_true_iff in Hkv; destruct Hkv as [Hk Hv].
      f_equal; [f_equal; [apply Nat.eqb_eq; exact Hk | auto] | apply IH; exact Hus].
Qed.

Lemma sterm_eqb_eq : forall s1 s2, sterm_eqb s1 s2 = true -> s1 = s2.
Proof.
  fix IH 1. intros [x | | a | l1 | a1 n1] [y | | b | l2 | a2 n2] H; simpl in H; try discriminate.
  - f_equal. apply Nat.eqb_eq. exact H.
  - reflexivity.
  - f_equal. apply iterm_eqb_eq. exact H.
  - f_equal. revert l2 H. induction l1 as [|s1 rs1 IHl]; intros [|s2 rs2] H; simpl in H; try discriminate.
    + reflexivity.
    + apply andb_true_iff in H. destruct H as [H1 H2]. f_equal; [apply IH; exact H1 | apply IHl; exact H2].
  - apply andb_true_iff in H. destruct H as [H1 H2]. f_equal; [apply IH; exact H1 | apply iterm_eqb_eq; exact H2].
Qed.

(* Free integer variables of terms *)
Fixpoint ivar_in_iterm (x : nat) (t : iterm) : bool :=
  match t with
  | IVar y => Nat.eqb x y
  | ICst _ => false
  | IAdd a b | ISub a b | ILand a b | ILor a b | ILxor a b | ILsl a b | ILsr a b =>
      ivar_in_iterm x a || ivar_in_iterm x b
  | ILnot a => ivar_in_iterm x a
  | IAGet a i => ivar_in_aterm x a || ivar_in_iterm x i
  | IRGet r _ => ivar_in_rterm x r
  | IFun _ args =>
      (fix go (l : list iterm) : bool :=
        match l with [] => false | u :: us => ivar_in_iterm x u || go us end) args
  end
with ivar_in_aterm (x : nat) (a : aterm) : bool :=
  match a with
  | AVar _ => false
  | ASet a0 i v => ivar_in_aterm x a0 || ivar_in_iterm x i || ivar_in_iterm x v
  end
with ivar_in_rterm (x : nat) (r : rterm) : bool :=
  match r with
  | RVar _ => false
  | RDef fvs =>
      (fix go (l : list (nat * iterm)) : bool :=
        match l with [] => false | (_, u) :: us => ivar_in_iterm x u || go us end) fvs
  end.

Fixpoint ivar_in_sterm (x : nat) (s : sterm) : bool :=
  match s with
  | SVar _ | SNil => false
  | SSingle t => ivar_in_iterm x t
  | SConcat xs =>
      (fix go (l : list sterm) : bool :=
        match l with [] => false | u :: us => ivar_in_sterm x u || go us end) xs
  | SRepeat a n => ivar_in_sterm x a || ivar_in_iterm x n
  end.

Fixpoint ivar_free_wform (x : nat) (p : wform) : bool :=
  match p with
  | WTrue | WFalse => false
  | WEq a b | WNeq a b | WLe a b | WLt a b => ivar_in_iterm x a || ivar_in_iterm x b
  | WAEq a b | WANeq a b => ivar_in_aterm x a || ivar_in_aterm x b
  | WREq r1 r2 _ | WRNeq r1 r2 _ => ivar_in_rterm x r1 || ivar_in_rterm x r2
  | WSEq s1 s2 => ivar_in_sterm x s1 || ivar_in_sterm x s2
  | WPred _ args => existsb (ivar_in_iterm x) args
  | WIsCint _ _ a => ivar_in_iterm x a
  | WNot q => ivar_free_wform x q
  | WAnd p1 p2 | WOr p1 p2 | WImp p1 p2 | WXor p1 p2 =>
      ivar_free_wform x p1 || ivar_free_wform x p2
  | WForall y q | WExists y q => if Nat.eqb x y then false else ivar_free_wform x q
  end.

Lemma ieval_upd_unused : forall t e x v,
  ivar_in_iterm x t = false -> ieval (upd_i e x v) t = ieval e t
with aeval_upd_unused : forall a e x v,
  ivar_in_aterm x a = false -> forall k, aeval (upd_i e x v) a k = aeval e a k
with reval_upd_unused : forall r e x v,
  ivar_in_rterm x r = false -> forall f, reval (upd_i e x v) r f = reval e r f.
Proof.
  - intros [y|z|a b|a b|a b|a b|a b|a|a b|a b|a i|r f|fn args] e x v H; simpl in *; try reflexivity.
    + rewrite H. reflexivity.
    + apply orb_false_iff in H; destruct H; f_equal; auto.
    + apply orb_false_iff in H; destruct H; f_equal; auto.
    + apply orb_false_iff in H; destruct H; f_equal; auto.
    + apply orb_false_iff in H; destruct H; f_equal; auto.
    + apply orb_false_iff in H; destruct H; f_equal; auto.
    + f_equal; auto.
    + apply orb_false_iff in H; destruct H; f_equal; auto.
    + apply orb_false_iff in H; destruct H; f_equal; auto.
    + apply orb_false_iff in H; destruct H as [H1 H2].
      rewrite (aeval_upd_unused a e x v H1), (ieval_upd_unused i e x v H2). reflexivity.
    + apply reval_upd_unused; exact H.
    + f_equal. induction args as [|u us IH]; simpl in *; [reflexivity|].
      apply orb_false_iff in H; destruct H as [H1 H2]; f_equal; [auto | apply IH; exact H2].
  - intros [y|a0 i u] e x v H k; simpl in *; [reflexivity|].
    apply orb_false_iff in H; destruct H as [H12 H3]; apply orb_false_iff in H12; destruct H12 as [H1 H2].
    unfold array_upd. rewrite (ieval_upd_unused i e x v H2).
    destruct (Z.eqb k (ieval e i)); auto.
  - intros [y|fvs] e x v H f; simpl in *; [reflexivity|].
    induction fvs as [|[f0 u] rest IH]; simpl in *; [reflexivity|].
    apply orb_false_iff in H; destruct H as [H1 H2].
    destruct (Nat.eqb f f0); [auto | apply IH; exact H2].
Qed.

Lemma seval_upd_unused : forall s e x v,
  ivar_in_sterm x s = false -> seval (upd_i e x v) s = seval e s.
Proof.
  fix IH 1. intros [y | | t | xs | a n] e x v H; simpl in *; try reflexivity.
  - f_equal. apply ieval_upd_unused. exact H.
  - revert H. induction xs as [|u us IHu]; intros H; simpl in *; [reflexivity|].
    apply orb_false_iff in H. destruct H as [H1 H2]. f_equal; [apply IH; exact H1 | apply IHu; exact H2].
  - apply orb_false_iff in H. destruct H as [H1 H2].
    rewrite IH by exact H1. rewrite ieval_upd_unused by exact H2. reflexivity.
Qed.

(* Pointwise equivalence of two environments on integer variables *)
Definition env_agree (e1 e2 : wenv) : Prop :=
  (forall x, env_i e1 x = env_i e2 x) /\
  env_a e1 = env_a e2 /\
  env_r e1 = env_r e2 /\
  env_s e1 = env_s e2 /\
  env_f e1 = env_f e2 /\
  env_p e1 = env_p e2.

Lemma env_agree_upd : forall e1 e2 x v,
  env_agree e1 e2 -> env_agree (upd_i e1 x v) (upd_i e2 x v).
Proof.
  intros e1 e2 x v (Hi & Ha & Hr & Hs & Hf & Hp).
  repeat split; try assumption.
  intro y. simpl. destruct (Nat.eqb x y); [reflexivity | apply Hi].
Qed.

Lemma ieval_agree : forall t e1 e2, env_agree e1 e2 -> ieval e1 t = ieval e2 t
with aeval_agree : forall a e1 e2, env_agree e1 e2 -> forall k, aeval e1 a k = aeval e2 a k
with reval_agree : forall r e1 e2, env_agree e1 e2 -> forall f, reval e1 r f = reval e2 r f.
Proof.
  - intros [y|z|a b|a b|a b|a b|a b|a|a b|a b|a i|r f|fn args] e1 e2 H; simpl; try reflexivity.
    + apply H.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + rewrite (aeval_agree a e1 e2 H), (ieval_agree i e1 e2 H). reflexivity.
    + apply reval_agree; exact H.
    + destruct H as (Hi & Ha & Hr & Hs & Hf & Hp). rewrite Hf. f_equal.
      assert (He : env_agree e1 e2) by (repeat split; assumption).
      induction args as [|u us IH]; simpl; [reflexivity | f_equal; auto].
  - intros [y|a0 i u] e1 e2 H k; simpl.
    + destruct H as (_ & Ha & _). rewrite Ha. reflexivity.
    + unfold array_upd. rewrite (ieval_agree i e1 e2 H).
      destruct (Z.eqb k (ieval e2 i)); auto.
  - intros [y|fvs] e1 e2 H f; simpl.
    + destruct H as (_ & _ & Hr & _). rewrite Hr. reflexivity.
    + induction fvs as [|[f0 u] rest IH]; simpl; [reflexivity|].
      destruct (Nat.eqb f f0); [auto | exact IH].
Qed.

Lemma eval_agree_terms :
  (forall t e1 e2, env_agree e1 e2 -> ieval e1 t = ieval e2 t) /\
  (forall a e1 e2, env_agree e1 e2 -> forall k, aeval e1 a k = aeval e2 a k) /\
  (forall r e1 e2, env_agree e1 e2 -> forall f, reval e1 r f = reval e2 r f).
Proof. exact (conj ieval_agree (conj aeval_agree reval_agree)). Qed.

Lemma seval_agree : forall s e1 e2, env_agree e1 e2 -> seval e1 s = seval e2 s.
Proof.
  fix IH 1. intros [x | | t | xs | a n] e1 e2 H; simpl.
  - destruct H as (_ & _ & _ & Hs & _). rewrite Hs. reflexivity.
  - reflexivity.
  - f_equal. apply (proj1 eval_agree_terms). exact H.
  - induction xs as [|u us IHu]; [reflexivity|]. simpl. f_equal; [apply IH; exact H | exact IHu].
  - rewrite IH with (e2 := e2) by exact H.
    rewrite (proj1 eval_agree_terms) with (e2 := e2) by exact H. reflexivity.
Qed.

Lemma wform_eval_agree : forall p e1 e2,
  env_agree e1 e2 -> (wform_eval e1 p <-> wform_eval e2 p).
Proof.
  induction p; intros e1 e2 H; simpl; try tauto.
  - rewrite !(proj1 eval_agree_terms _ e1 e2 H). reflexivity.
  - rewrite !(proj1 eval_agree_terms _ e1 e2 H). reflexivity.
  - rewrite !(proj1 eval_agree_terms _ e1 e2 H). reflexivity.
  - rewrite !(proj1 eval_agree_terms _ e1 e2 H). reflexivity.
  - unfold arr_eq. split; intros Ha k;
      [rewrite <- (proj1 (proj2 eval_agree_terms) a e1 e2 H), <- (proj1 (proj2 eval_agree_terms) a0 e1 e2 H)
      |rewrite (proj1 (proj2 eval_agree_terms) a e1 e2 H), (proj1 (proj2 eval_agree_terms) a0 e1 e2 H)]; apply Ha.
  - unfold arr_eq. split; intros Hn Ha; apply Hn; intro k;
      [rewrite (proj1 (proj2 eval_agree_terms) a e1 e2 H), (proj1 (proj2 eval_agree_terms) a0 e1 e2 H)
      |rewrite <- (proj1 (proj2 eval_agree_terms) a e1 e2 H), <- (proj1 (proj2 eval_agree_terms) a0 e1 e2 H)]; apply Ha.
  - unfold rec_eq. split; intros Hr f Hf;
      [rewrite <- (proj2 (proj2 eval_agree_terms) r e1 e2 H), <- (proj2 (proj2 eval_agree_terms) r0 e1 e2 H)
      |rewrite (proj2 (proj2 eval_agree_terms) r e1 e2 H), (proj2 (proj2 eval_agree_terms) r0 e1 e2 H)]; apply Hr; exact Hf.
  - unfold rec_eq. split; intros Hn Hr; apply Hn; intros f Hf;
      [rewrite (proj2 (proj2 eval_agree_terms) r e1 e2 H), (proj2 (proj2 eval_agree_terms) r0 e1 e2 H)
      |rewrite <- (proj2 (proj2 eval_agree_terms) r e1 e2 H), <- (proj2 (proj2 eval_agree_terms) r0 e1 e2 H)]; apply Hr; exact Hf.
  - rewrite !(seval_agree _ e1 e2 H). reflexivity.
  - assert (Hm : map (ieval e1) l = map (ieval e2) l).
    { induction l as [|u us IHl]; [reflexivity|]. simpl. f_equal; [apply (proj1 eval_agree_terms); exact H | exact IHl]. }
    destruct H as (_ & _ & _ & _ & _ & Hp). rewrite Hp, Hm. reflexivity.
  - rewrite (proj1 eval_agree_terms _ e1 e2 H). reflexivity.
  - rewrite IHp with (e2 := e2) by exact H. reflexivity.
  - rewrite IHp1 with (e2 := e2) by exact H. rewrite IHp2 with (e2 := e2) by exact H. reflexivity.
  - rewrite IHp1 with (e2 := e2) by exact H. rewrite IHp2 with (e2 := e2) by exact H. reflexivity.
  - rewrite IHp1 with (e2 := e2) by exact H. rewrite IHp2 with (e2 := e2) by exact H. reflexivity.
  - rewrite IHp1 with (e2 := e2) by exact H. rewrite IHp2 with (e2 := e2) by exact H. reflexivity.
  - split; intros Hq v; apply (IHp (upd_i e1 n v) (upd_i e2 n v) (env_agree_upd _ _ _ _ H)); apply Hq.
  - split; intros [v Hv]; exists v; apply (IHp (upd_i e1 n v) (upd_i e2 n v) (env_agree_upd _ _ _ _ H)); exact Hv.
Qed.

(* Capture-safe variable substitution x := t *)
Fixpoint subst_iterm (x : nat) (t : iterm) (u : iterm) : iterm :=
  match u with
  | IVar y => if Nat.eqb x y then t else IVar y
  | ICst z => ICst z
  | IAdd a b => IAdd (subst_iterm x t a) (subst_iterm x t b)
  | ISub a b => ISub (subst_iterm x t a) (subst_iterm x t b)
  | ILand a b => ILand (subst_iterm x t a) (subst_iterm x t b)
  | ILor a b => ILor (subst_iterm x t a) (subst_iterm x t b)
  | ILxor a b => ILxor (subst_iterm x t a) (subst_iterm x t b)
  | ILnot a => ILnot (subst_iterm x t a)
  | ILsl a b => ILsl (subst_iterm x t a) (subst_iterm x t b)
  | ILsr a b => ILsr (subst_iterm x t a) (subst_iterm x t b)
  | IAGet a i => IAGet (subst_aterm x t a) (subst_iterm x t i)
  | IRGet r f => IRGet (subst_rterm x t r) f
  | IFun fn args =>
      IFun fn ((fix go (l : list iterm) : list iterm :=
        match l with [] => [] | w :: ws => subst_iterm x t w :: go ws end) args)
  end
with subst_aterm (x : nat) (t : iterm) (a : aterm) : aterm :=
  match a with
  | AVar y => AVar y
  | ASet a0 i v => ASet (subst_aterm x t a0) (subst_iterm x t i) (subst_iterm x t v)
  end
with subst_rterm (x : nat) (t : iterm) (r : rterm) : rterm :=
  match r with
  | RVar y => RVar y
  | RDef fvs =>
      RDef ((fix go (l : list (nat * iterm)) : list (nat * iterm) :=
        match l with [] => [] | (f0, v) :: rest => (f0, subst_iterm x t v) :: go rest end) fvs)
  end.

Fixpoint subst_sterm (x : nat) (t : iterm) (s : sterm) : sterm :=
  match s with
  | SVar y => SVar y
  | SNil => SNil
  | SSingle u => SSingle (subst_iterm x t u)
  | SConcat xs =>
      SConcat ((fix go (l : list sterm) : list sterm :=
        match l with [] => [] | w :: ws => subst_sterm x t w :: go ws end) xs)
  | SRepeat a n => SRepeat (subst_sterm x t a) (subst_iterm x t n)
  end.

Fixpoint subst_safe_wform (x : nat) (t : iterm) (p : wform) : bool :=
  match p with
  | WTrue | WFalse | WEq _ _ | WNeq _ _ | WLe _ _ | WLt _ _
  | WAEq _ _ | WANeq _ _ | WREq _ _ _ | WRNeq _ _ _ | WSEq _ _
  | WPred _ _ | WIsCint _ _ _ => true
  | WNot q => subst_safe_wform x t q
  | WAnd p1 p2 | WOr p1 p2 | WImp p1 p2 | WXor p1 p2 =>
      subst_safe_wform x t p1 && subst_safe_wform x t p2
  | WForall y q | WExists y q =>
      if Nat.eqb x y then true
      else negb (ivar_in_iterm y t) && subst_safe_wform x t q
  end.

Fixpoint subst_wform (x : nat) (t : iterm) (p : wform) : wform :=
  match p with
  | WTrue => WTrue
  | WFalse => WFalse
  | WEq a b => WEq (subst_iterm x t a) (subst_iterm x t b)
  | WNeq a b => WNeq (subst_iterm x t a) (subst_iterm x t b)
  | WLe a b => WLe (subst_iterm x t a) (subst_iterm x t b)
  | WLt a b => WLt (subst_iterm x t a) (subst_iterm x t b)
  | WAEq a b => WAEq (subst_aterm x t a) (subst_aterm x t b)
  | WANeq a b => WANeq (subst_aterm x t a) (subst_aterm x t b)
  | WREq r1 r2 fs => WREq (subst_rterm x t r1) (subst_rterm x t r2) fs
  | WRNeq r1 r2 fs => WRNeq (subst_rterm x t r1) (subst_rterm x t r2) fs
  | WSEq s1 s2 => WSEq (subst_sterm x t s1) (subst_sterm x t s2)
  | WPred pr args => WPred pr (map (subst_iterm x t) args)
  | WIsCint lo hi a => WIsCint lo hi (subst_iterm x t a)
  | WNot q => WNot (subst_wform x t q)
  | WAnd p1 p2 => WAnd (subst_wform x t p1) (subst_wform x t p2)
  | WOr p1 p2 => WOr (subst_wform x t p1) (subst_wform x t p2)
  | WImp p1 p2 => WImp (subst_wform x t p1) (subst_wform x t p2)
  | WXor p1 p2 => WXor (subst_wform x t p1) (subst_wform x t p2)
  | WForall y q => if Nat.eqb x y then WForall y q else WForall y (subst_wform x t q)
  | WExists y q => if Nat.eqb x y then WExists y q else WExists y (subst_wform x t q)
  end.

Lemma subst_eval_iterm : forall u e x t,
  ieval e (subst_iterm x t u) = ieval (upd_i e x (ieval e t)) u
with subst_eval_aterm : forall a e x t k,
  aeval e (subst_aterm x t a) k = aeval (upd_i e x (ieval e t)) a k
with subst_eval_rterm : forall r e x t f,
  reval e (subst_rterm x t r) f = reval (upd_i e x (ieval e t)) r f.
Proof.
  - intros [y|z|a b|a b|a b|a b|a b|a|a b|a b|a i|r f|fn args] e x t; simpl; try reflexivity.
    + destruct (Nat.eqb x y); reflexivity.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + f_equal; auto.
    + rewrite (subst_eval_aterm a e x t), (subst_eval_iterm i e x t). reflexivity.
    + apply subst_eval_rterm.
    + f_equal. induction args as [|w ws IH]; simpl; [reflexivity | f_equal; auto].
  - intros [y|a0 i v] e x t k; simpl; [reflexivity|].
    unfold array_upd. rewrite (subst_eval_iterm i e x t).
    destruct (Z.eqb k (ieval (upd_i e x (ieval e t)) i)); auto.
  - intros [y|fvs] e x t f; simpl; [reflexivity|].
    induction fvs as [|[f0 v] rest IH]; simpl; [reflexivity|].
    destruct (Nat.eqb f f0); [auto | exact IH].
Qed.

Lemma subst_eval_terms :
  (forall u e x t, ieval e (subst_iterm x t u) = ieval (upd_i e x (ieval e t)) u) /\
  (forall a e x t k, aeval e (subst_aterm x t a) k = aeval (upd_i e x (ieval e t)) a k) /\
  (forall r e x t f, reval e (subst_rterm x t r) f = reval (upd_i e x (ieval e t)) r f).
Proof. exact (conj subst_eval_iterm (conj subst_eval_aterm subst_eval_rterm)). Qed.

Lemma subst_eval_sterm : forall s e x t,
  seval e (subst_sterm x t s) = seval (upd_i e x (ieval e t)) s.
Proof.
  fix IH 1. intros [y | | u | xs | a n] e x t; simpl; try reflexivity.
  - f_equal. apply (proj1 subst_eval_terms).
  - induction xs as [|w ws IHw]; [reflexivity|]. simpl. f_equal; [apply IH | exact IHw].
  - rewrite IH. rewrite (proj1 subst_eval_terms). reflexivity.
Qed.

Theorem subst_wform_eval : forall p e x t,
  subst_safe_wform x t p = true ->
  (wform_eval e (subst_wform x t p) <-> wform_eval (upd_i e x (ieval e t)) p).
Proof.
  induction p; intros e x t Hs; simpl in *; try tauto.
  - rewrite !(proj1 subst_eval_terms). reflexivity.
  - rewrite !(proj1 subst_eval_terms). reflexivity.
  - rewrite !(proj1 subst_eval_terms). reflexivity.
  - rewrite !(proj1 subst_eval_terms). reflexivity.
  - unfold arr_eq. split; intros Ha k;
      [rewrite <- !(proj1 (proj2 subst_eval_terms)) | rewrite !(proj1 (proj2 subst_eval_terms))]; apply Ha.
  - unfold arr_eq. split; intros Hn Ha; apply Hn; intro k;
      [rewrite !(proj1 (proj2 subst_eval_terms)) | rewrite <- !(proj1 (proj2 subst_eval_terms))]; apply Ha.
  - unfold rec_eq. split; intros Hr f Hf;
      [rewrite <- !(proj2 (proj2 subst_eval_terms)) | rewrite !(proj2 (proj2 subst_eval_terms))]; apply Hr; exact Hf.
  - unfold rec_eq. split; intros Hn Hr; apply Hn; intros f Hf;
      [rewrite !(proj2 (proj2 subst_eval_terms)) | rewrite <- !(proj2 (proj2 subst_eval_terms))]; apply Hr; exact Hf.
  - rewrite !subst_eval_sterm. reflexivity.
  - assert (Hm : map (ieval e) (map (subst_iterm x t) l) = map (ieval (upd_i e x (ieval e t))) l).
    { induction l as [|u us IHl]; [reflexivity|]. simpl. f_equal; [apply (proj1 subst_eval_terms) | exact IHl]. }
    rewrite Hm. reflexivity.
  - rewrite (proj1 subst_eval_terms). reflexivity.
  - rewrite IHp by exact Hs. reflexivity.
  - apply andb_true_iff in Hs. destruct Hs as [H1 H2]. rewrite IHp1, IHp2 by assumption. reflexivity.
  - apply andb_true_iff in Hs. destruct Hs as [H1 H2]. rewrite IHp1, IHp2 by assumption. reflexivity.
  - apply andb_true_iff in Hs. destruct Hs as [H1 H2]. rewrite IHp1, IHp2 by assumption. reflexivity.
  - apply andb_true_iff in Hs. destruct Hs as [H1 H2]. rewrite IHp1, IHp2 by assumption. reflexivity.
  - destruct (Nat.eqb x n) eqn:Exn.
    + apply Nat.eqb_eq in Exn. subst n. simpl.
      split; intros Hq v; apply (wform_eval_agree p (upd_i e x v) (upd_i (upd_i e x (ieval e t)) x v));
        try (apply Hq); repeat split; intro y; simpl; destruct (Nat.eqb x y); reflexivity.
    + apply andb_true_iff in Hs. destruct Hs as [Hn Hs]. apply negb_true_iff in Hn.
      simpl. split; intros Hq v.
      * specialize (Hq v). apply IHp in Hq; [|exact Hs].
        rewrite ieval_upd_unused in Hq by exact Hn.
        apply (wform_eval_agree p (upd_i (upd_i e n v) x (ieval e t)) (upd_i (upd_i e x (ieval e t)) n v));
          [|exact Hq].
        repeat split; intro y; simpl;
          destruct (Nat.eqb x y) eqn:Exy, (Nat.eqb n y) eqn:Eny; try reflexivity.
        apply Nat.eqb_eq in Exy; apply Nat.eqb_eq in Eny; subst; rewrite Nat.eqb_refl in Exn; discriminate.
      * apply IHp; [exact Hs|]. rewrite ieval_upd_unused by exact Hn.
        apply (wform_eval_agree p (upd_i (upd_i e x (ieval e t)) n v) (upd_i (upd_i e n v) x (ieval e t)));
          [|apply Hq].
        repeat split; intro y; simpl;
          destruct (Nat.eqb x y) eqn:Exy, (Nat.eqb n y) eqn:Eny; try reflexivity.
        apply Nat.eqb_eq in Exy; apply Nat.eqb_eq in Eny; subst; rewrite Nat.eqb_refl in Exn; discriminate.
  - destruct (Nat.eqb x n) eqn:Exn.
    + apply Nat.eqb_eq in Exn. subst n. simpl.
      split; intros [v Hv]; exists v; apply (wform_eval_agree p (upd_i e x v) (upd_i (upd_i e x (ieval e t)) x v));
        try exact Hv; repeat split; intro y; simpl; destruct (Nat.eqb x y); reflexivity.
    + apply andb_true_iff in Hs. destruct Hs as [Hn Hs]. apply negb_true_iff in Hn.
      simpl. split; intros [v Hv]; exists v.
      * apply IHp in Hv; [|exact Hs]. rewrite ieval_upd_unused in Hv by exact Hn.
        apply (wform_eval_agree p (upd_i (upd_i e n v) x (ieval e t)) (upd_i (upd_i e x (ieval e t)) n v));
          [|exact Hv].
        repeat split; intro y; simpl;
          destruct (Nat.eqb x y) eqn:Exy, (Nat.eqb n y) eqn:Eny; try reflexivity.
        apply Nat.eqb_eq in Exy; apply Nat.eqb_eq in Eny; subst; rewrite Nat.eqb_refl in Exn; discriminate.
      * apply IHp; [exact Hs|]. rewrite ieval_upd_unused by exact Hn.
        apply (wform_eval_agree p (upd_i (upd_i e x (ieval e t)) n v) (upd_i (upd_i e n v) x (ieval e t)));
          [|exact Hv].
        repeat split; intro y; simpl;
          destruct (Nat.eqb x y) eqn:Exy, (Nat.eqb n y) eqn:Eny; try reflexivity.
        apply Nat.eqb_eq in Exy; apply Nat.eqb_eq in Eny; subst; rewrite Nat.eqb_refl in Exn; discriminate.
Qed.

(* ========================================================================= *)
(* Section 4: Subterm replacement (for Tactical.rewrite)                     *)
(* ========================================================================= *)

Fixpoint rw_iterm (src dst t : iterm) : iterm :=
  if iterm_eqb t src then dst
  else match t with
  | IVar _ | ICst _ => t
  | IAdd a b => IAdd (rw_iterm src dst a) (rw_iterm src dst b)
  | ISub a b => ISub (rw_iterm src dst a) (rw_iterm src dst b)
  | ILand a b => ILand (rw_iterm src dst a) (rw_iterm src dst b)
  | ILor a b => ILor (rw_iterm src dst a) (rw_iterm src dst b)
  | ILxor a b => ILxor (rw_iterm src dst a) (rw_iterm src dst b)
  | ILnot a => ILnot (rw_iterm src dst a)
  | ILsl a b => ILsl (rw_iterm src dst a) (rw_iterm src dst b)
  | ILsr a b => ILsr (rw_iterm src dst a) (rw_iterm src dst b)
  | IAGet a i => IAGet (rw_aterm src dst a) (rw_iterm src dst i)
  | IRGet r f => IRGet (rw_rterm src dst r) f
  | IFun fn args =>
      IFun fn ((fix go (l : list iterm) : list iterm :=
        match l with [] => [] | w :: ws => rw_iterm src dst w :: go ws end) args)
  end
with rw_aterm (src dst : iterm) (a : aterm) : aterm :=
  match a with
  | AVar y => AVar y
  | ASet a0 i v => ASet (rw_aterm src dst a0) (rw_iterm src dst i) (rw_iterm src dst v)
  end
with rw_rterm (src dst : iterm) (r : rterm) : rterm :=
  match r with
  | RVar y => RVar y
  | RDef fvs =>
      RDef ((fix go (l : list (nat * iterm)) : list (nat * iterm) :=
        match l with [] => [] | (f0, v) :: rest => (f0, rw_iterm src dst v) :: go rest end) fvs)
  end.

Fixpoint rw_sterm (src dst : iterm) (s : sterm) : sterm :=
  match s with
  | SVar y => SVar y
  | SNil => SNil
  | SSingle u => SSingle (rw_iterm src dst u)
  | SConcat xs =>
      SConcat ((fix go (l : list sterm) : list sterm :=
        match l with [] => [] | w :: ws => rw_sterm src dst w :: go ws end) xs)
  | SRepeat a n => SRepeat (rw_sterm src dst a) (rw_iterm src dst n)
  end.

Fixpoint rw_wform (src dst : iterm) (p : wform) : wform :=
  match p with
  | WTrue => WTrue
  | WFalse => WFalse
  | WEq a b => WEq (rw_iterm src dst a) (rw_iterm src dst b)
  | WNeq a b => WNeq (rw_iterm src dst a) (rw_iterm src dst b)
  | WLe a b => WLe (rw_iterm src dst a) (rw_iterm src dst b)
  | WLt a b => WLt (rw_iterm src dst a) (rw_iterm src dst b)
  | WAEq a b => WAEq (rw_aterm src dst a) (rw_aterm src dst b)
  | WANeq a b => WANeq (rw_aterm src dst a) (rw_aterm src dst b)
  | WREq r1 r2 fs => WREq (rw_rterm src dst r1) (rw_rterm src dst r2) fs
  | WRNeq r1 r2 fs => WRNeq (rw_rterm src dst r1) (rw_rterm src dst r2) fs
  | WSEq s1 s2 => WSEq (rw_sterm src dst s1) (rw_sterm src dst s2)
  | WPred pr args => WPred pr (map (rw_iterm src dst) args)
  | WIsCint lo hi a => WIsCint lo hi (rw_iterm src dst a)
  | WNot q => WNot (rw_wform src dst q)
  | WAnd p1 p2 => WAnd (rw_wform src dst p1) (rw_wform src dst p2)
  | WOr p1 p2 => WOr (rw_wform src dst p1) (rw_wform src dst p2)
  | WImp p1 p2 => WImp (rw_wform src dst p1) (rw_wform src dst p2)
  | WXor p1 p2 => WXor (rw_wform src dst p1) (rw_wform src dst p2)
  | WForall x q =>
      if ivar_in_iterm x src || ivar_in_iterm x dst then WForall x q
      else WForall x (rw_wform src dst q)
  | WExists x q =>
      if ivar_in_iterm x src || ivar_in_iterm x dst then WExists x q
      else WExists x (rw_wform src dst q)
  end.

Lemma rw_iterm_unfold : forall src dst t,
  rw_iterm src dst t =
  if iterm_eqb t src then dst
  else match t with
  | IVar _ | ICst _ => t
  | IAdd a b => IAdd (rw_iterm src dst a) (rw_iterm src dst b)
  | ISub a b => ISub (rw_iterm src dst a) (rw_iterm src dst b)
  | ILand a b => ILand (rw_iterm src dst a) (rw_iterm src dst b)
  | ILor a b => ILor (rw_iterm src dst a) (rw_iterm src dst b)
  | ILxor a b => ILxor (rw_iterm src dst a) (rw_iterm src dst b)
  | ILnot a => ILnot (rw_iterm src dst a)
  | ILsl a b => ILsl (rw_iterm src dst a) (rw_iterm src dst b)
  | ILsr a b => ILsr (rw_iterm src dst a) (rw_iterm src dst b)
  | IAGet a i => IAGet (rw_aterm src dst a) (rw_iterm src dst i)
  | IRGet r f => IRGet (rw_rterm src dst r) f
  | IFun fn args =>
      IFun fn ((fix go (l : list iterm) : list iterm :=
        match l with [] => [] | w :: ws => rw_iterm src dst w :: go ws end) args)
  end.
Proof. destruct t; reflexivity. Qed.

Lemma rw_eval_iterm : forall t e src dst,
  ieval e src = ieval e dst -> ieval e (rw_iterm src dst t) = ieval e t
with rw_eval_aterm : forall a e src dst k,
  ieval e src = ieval e dst -> aeval e (rw_aterm src dst a) k = aeval e a k
with rw_eval_rterm : forall r e src dst f,
  ieval e src = ieval e dst -> reval e (rw_rterm src dst r) f = reval e r f.
Proof.
  - intros t e src dst Heq.
    rewrite rw_iterm_unfold.
    destruct (iterm_eqb t src) eqn:Es.
    + apply iterm_eqb_eq in Es. subst t. symmetry. exact Heq.
    + clear Es.
      destruct t as [y|z|a b|a b|a b|a b|a b|a|a b|a b|a i|r f|fn args]; cbn [ieval]; try reflexivity.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * f_equal; apply rw_eval_iterm; exact Heq.
      * rewrite (rw_eval_aterm a e src dst _ Heq), (rw_eval_iterm i e src dst Heq). reflexivity.
      * apply rw_eval_rterm; exact Heq.
      * f_equal. induction args as [|u us IH]; [reflexivity | rewrite (rw_eval_iterm u e src dst Heq); f_equal; exact IH].
  - intros [y|a0 i v] e src dst k Heq; cbn [rw_aterm aeval]; [reflexivity|].
    unfold array_upd. rewrite (rw_eval_iterm i e src dst Heq).
    destruct (Z.eqb k (ieval e i)); [apply rw_eval_iterm | apply rw_eval_aterm]; exact Heq.
  - intros [y|fvs] e src dst f Heq; cbn [rw_rterm reval]; [reflexivity|].
    induction fvs as [|[f0 v] rest IH]; [reflexivity|].
    destruct (Nat.eqb f f0); [apply rw_eval_iterm; exact Heq | exact IH].
Qed.

Lemma rw_eval_terms :
  (forall t e src dst, ieval e src = ieval e dst -> ieval e (rw_iterm src dst t) = ieval e t) /\
  (forall a e src dst k, ieval e src = ieval e dst -> aeval e (rw_aterm src dst a) k = aeval e a k) /\
  (forall r e src dst f, ieval e src = ieval e dst -> reval e (rw_rterm src dst r) f = reval e r f).
Proof. exact (conj rw_eval_iterm (conj rw_eval_aterm rw_eval_rterm)). Qed.

Lemma rw_eval_sterm : forall s e src dst,
  ieval e src = ieval e dst -> seval e (rw_sterm src dst s) = seval e s.
Proof.
  fix IH 1. intros [y | | u | xs | a n] e src dst Heq; simpl; try reflexivity.
  - f_equal. apply (proj1 rw_eval_terms). exact Heq.
  - induction xs as [|w ws IHw]; [reflexivity|]. simpl. f_equal; [apply IH; exact Heq | exact IHw].
  - rewrite IH by exact Heq. rewrite (proj1 rw_eval_terms) by exact Heq. reflexivity.
Qed.

Theorem rw_wform_eval : forall p e src dst,
  ieval e src = ieval e dst ->
  (wform_eval e (rw_wform src dst p) <-> wform_eval e p).
Proof.
  induction p; intros e src dst Heq; simpl; try tauto.
  - rewrite !(proj1 rw_eval_terms _ e src dst Heq). reflexivity.
  - rewrite !(proj1 rw_eval_terms _ e src dst Heq). reflexivity.
  - rewrite !(proj1 rw_eval_terms _ e src dst Heq). reflexivity.
  - rewrite !(proj1 rw_eval_terms _ e src dst Heq). reflexivity.
  - unfold arr_eq. split; intros Ha k;
      [rewrite <- (rw_eval_aterm a e src dst k Heq), <- (rw_eval_aterm a0 e src dst k Heq)
      |rewrite (rw_eval_aterm a e src dst k Heq), (rw_eval_aterm a0 e src dst k Heq)]; apply Ha.
  - unfold arr_eq. split; intros Hn Ha; apply Hn; intro k;
      [rewrite (rw_eval_aterm a e src dst k Heq), (rw_eval_aterm a0 e src dst k Heq)
      |rewrite <- (rw_eval_aterm a e src dst k Heq), <- (rw_eval_aterm a0 e src dst k Heq)]; apply Ha.
  - unfold rec_eq. split; intros Hr f Hf;
      [rewrite <- (rw_eval_rterm r e src dst f Heq), <- (rw_eval_rterm r0 e src dst f Heq)
      |rewrite (rw_eval_rterm r e src dst f Heq), (rw_eval_rterm r0 e src dst f Heq)]; apply Hr; exact Hf.
  - unfold rec_eq. split; intros Hn Hr; apply Hn; intros f Hf;
      [rewrite (rw_eval_rterm r e src dst f Heq), (rw_eval_rterm r0 e src dst f Heq)
      |rewrite <- (rw_eval_rterm r e src dst f Heq), <- (rw_eval_rterm r0 e src dst f Heq)]; apply Hr; exact Hf.
  - rewrite !rw_eval_sterm by exact Heq. reflexivity.
  - assert (Hm : map (ieval e) (map (rw_iterm src dst) l) = map (ieval e) l).
    { induction l as [|u us IHl]; [reflexivity|]. simpl. f_equal; [apply (proj1 rw_eval_terms); exact Heq | exact IHl]. }
    rewrite Hm. reflexivity.
  - rewrite (proj1 rw_eval_terms _ e src dst Heq). reflexivity.
  - rewrite IHp by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - destruct (ivar_in_iterm n src || ivar_in_iterm n dst) eqn:Eb; [reflexivity|].
    apply orb_false_iff in Eb. destruct Eb as [Hs Hd]. simpl.
    split; intros Hq v;
      [apply (proj1 (IHp (upd_i e n v) src dst ltac:(rewrite !ieval_upd_unused by assumption; exact Heq)))
      |apply (proj2 (IHp (upd_i e n v) src dst ltac:(rewrite !ieval_upd_unused by assumption; exact Heq)))];
      apply Hq.
  - destruct (ivar_in_iterm n src || ivar_in_iterm n dst) eqn:Eb; [reflexivity|].
    apply orb_false_iff in Eb. destruct Eb as [Hs Hd]. simpl.
    split; intros [v Hv]; exists v;
      [apply (proj1 (IHp (upd_i e n v) src dst ltac:(rewrite !ieval_upd_unused by assumption; exact Heq)))
      |apply (proj2 (IHp (upd_i e n v) src dst ltac:(rewrite !ieval_upd_unused by assumption; exact Heq)))];
      exact Hv.
Qed.

(* Replace top-level step k in a sequence *)
Fixpoint replace_top (sq : wseq) (k : nat) (st : wstep) : wseq :=
  match sq, k with
  | [], _ => []
  | _ :: rest, O => st :: rest
  | s :: rest, S k' => s :: replace_top rest k' st
  end.

Lemma replace_top_eval : forall e sq k st,
  wstep_eval e st -> wseq_eval e sq -> wseq_eval e (replace_top sq k st).
Proof.
  intros e sq. induction sq as [|s rest IH]; intros [|k] st Hst Hsq; simpl in *; auto.
  - exact (conj Hst (proj2 Hsq)).
  - exact (conj (proj1 Hsq) (IH k st Hst (proj2 Hsq))).
Qed.

