(** * CtScoped: scoped objects of the cabs2cil lowering

    Three constructions of [cabs2cil.ml] that introduce a hidden object
    at a point of the statement list:
    - a variable-length array declaration [T a[n]] stores its size in a
      temporary ([__lengthof_a]) when the declaration is executed, and
      later accesses use that temporary, not [n];
    - a compound literal [(T){v}] is a local initialized where the
      literal appears, so it is re-initialized each time control reaches
      it (C99 6.5.2.5p16), in particular at every loop iteration;
    - a GNU statement expression [({ items; e })] assigned to [x] is
      lowered to [items] followed by [x = e].

    [ow t c s]: every write of [s] to [t] stores the constant [c] at
    offset 0 ([inv_exec] then keeps [t = c] through any execution of
    [s], including loops and [goto]). The theorems are
    [vla_size_captured], [compound_literal_reinit] and
    [stmt_expr_sound].

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang.
Import ListNotations.
Open Scope Z_scope.

Definition zoff : pexpr := PConst 0 KInt.

Section SCOPED.
Variable tenv : ident -> ikind.
Variable oracle : ident -> nat -> list Z -> Z.
Variables (t : ident) (c : Z).

Definition set_ok (x : ident) (off e : pexpr) : bool :=
  negb (Z.eqb x t) ||
  match off, e with
  | PConst Z0 _, PConst v k1 => Z.eqb (conv (tenv t) (conv k1 v)) c
  | _, _ => false
  end.

Fixpoint ow (s : stmt) : bool :=
  match s with
  | SSet x off e => set_ok x off e
  | SCall (Some x) _ _ => negb (Z.eqb x t)
  | SIf _ s1 s2 => ow s1 && ow s2
  | SLoop b | SBlock b =>
      (fix go (l : list item) : bool :=
         match l with [] => true | (_, s) :: r => ow s && go r end) b
  | _ => true
  end.

Definition ow_items (l : list item) : bool := forallb (fun i => ow (snd i)) l.

Lemma ow_block : forall b,
  (fix go (l : list item) : bool := match l with [] => true | (_, s) :: r => ow s && go r end) b = ow_items b.
Proof. induction b as [|[ls s] r IH]; simpl; auto. rewrite IH; reflexivity. Qed.

Definition inv (st : state) : Prop := st_mem st t 0 = c.

Definition labs_ok (all : list item) : Prop := forall l r, find_label l all = Some r -> ow_items r = true.

Lemma find_label_ow : forall l all r, find_label l all = Some r -> ow_items all = true -> ow_items r = true.
Proof.
  intros l all; induction all as [|[ls s] u IH]; simpl; intros r H F; [discriminate|].
  destruct (existsb (Z.eqb l) ls); [inversion H; subst; exact F|].
  apply andb_prop in F; destruct F as [_ F]; eauto.
Qed.

Lemma labs_ok_of : forall all, ow_items all = true -> labs_ok all.
Proof. intros all F l r H; eapply find_label_ow; eauto. Qed.

Lemma inv_both : forall n,
  (forall s st o st', exec tenv oracle n s st = Some (o, st') -> ow s = true -> inv st -> inv st') /\
  (forall all rest st o st', exec_items tenv oracle n all rest st = Some (o, st') ->
     labs_ok all -> ow_items rest = true -> inv st -> inv st').
Proof.
  induction n as [|n IH]; [split; intros; discriminate|].
  destruct IH as [IHs IHi]. split.
  - intros s st o st' H O I.
    destruct s as [|x off e|dst f args|cnd s1 s2|b|b| | |l|[e|]]; simpl in H, O.
    + inversion H; subst; exact I.
    + destruct (peval tenv (st_mem st) off) as [[vo ko]|] eqn:Eo; [|discriminate].
      destruct (peval tenv (st_mem st) e) as [[v k]|] eqn:Ee; [|discriminate].
      inversion H; subst; clear H. unfold inv; simpl.
      unfold set_ok in O. destruct (Z.eqb_spec x t) as [Ex|Ex].
      * subst x.  simpl in O.
        destruct off as [z0 k0| | | |]; try discriminate.
        destruct z0; try discriminate.
        destruct e as [v1 k1| | | |]; try discriminate.
        simpl in Eo, Ee. inversion Eo; inversion Ee; subst.
        rewrite conv_zero, upd_same. apply Z.eqb_eq; exact O.
      * rewrite upd_other; [exact I|]. left; intro E; apply Ex; symmetry; exact E.
    + destruct (peval_list tenv (st_mem st) args) as [vs|]; [|discriminate].
      destruct dst as [x|]; inversion H; subst; unfold inv; simpl; [|exact I].
      rewrite upd_other; [exact I|]. left; intro E; subst x.
      rewrite Z.eqb_refl in O; discriminate.
    + destruct (peval tenv (st_mem st) cnd) as [[v k]|]; [|discriminate].
      apply andb_prop in O; destruct O as [O1 O2].
      destruct (Z.eqb v 0); eapply IHs; eauto.
    + rewrite ow_block in O.
      destruct (exec_items tenv oracle n b b st) as [[o1 st1]|] eqn:E; [|discriminate].
      assert (I1 : inv st1) by (eapply IHi; eauto; apply labs_ok_of; exact O).
      assert (OL : ow (SLoop b) = true) by (simpl; rewrite ow_block; exact O).
      destruct o1; try (inversion H; subst; exact I1); eapply IHs; eauto.
    + rewrite ow_block in O. eapply IHi; eauto. apply labs_ok_of; exact O.
    + inversion H; subst; exact I.
    + inversion H; subst; exact I.
    + inversion H; subst; exact I.
    + destruct (peval tenv (st_mem st) e) as [[v k]|]; [|discriminate].
      inversion H; subst; exact I.
    + inversion H; subst; exact I.
  - intros all rest st o st' H L O I.
    destruct rest as [|[ls s] r]; simpl in H; [inversion H; subst; exact I|].
    unfold ow_items in O; simpl in O; apply andb_prop in O; destruct O as [O1 O2].
    destruct (exec tenv oracle n s st) as [[o1 st1]|] eqn:E; [|discriminate].
    assert (I1 : inv st1) by (eapply IHs; eauto).
    destruct o1; try (inversion H; subst; exact I1).
    + eapply IHi; eauto.
    + destruct (find_label l all) as [r'|] eqn:F; [|inversion H; subst; exact I1].
      eapply IHi; eauto.
Qed.

Lemma inv_exec : forall n s st o st', exec tenv oracle n s st = Some (o, st') -> ow s = true -> inv st -> inv st'.
Proof. intros n; exact (proj1 (inv_both n)). Qed.

Lemma inv_items : forall n all rest st o st', exec_items tenv oracle n all rest st = Some (o, st') ->
  labs_ok all -> ow_items rest = true -> inv st -> inv st'.
Proof. intros n; exact (proj2 (inv_both n)). Qed.

End SCOPED.

Lemma ei_cons_normal : forall tenv oracle m all ls s r st st1 res,
  exec_items tenv oracle (S m) all ((ls, s) :: r) st = Some res ->
  exec tenv oracle m s st = Some (ONormal, st1) -> exec_items tenv oracle m all r st1 = Some res.
Proof. intros tenv oracle m all ls s r st st1 res H E; simpl in H; rewrite E in H; exact H. Qed.

(** ** Variable-length arrays: the size is captured at the declaration *)

Definition vla_decl (tsz n : ident) (body : stmt) : stmt :=
  SBlock [([], SSet tsz zoff (PVar n)); ([], body)].

(** The size temporary keeps the value of [n] at the declaration, even
    when [body] assigns [n] (it only must not write the temporary). *)
Theorem vla_size_captured : forall tenv oracle tsz n body fuel st o st',
  ow tenv tsz (conv (tenv tsz) (st_mem st n 0)) body = true ->
  exec tenv oracle fuel (vla_decl tsz n body) st = Some (o, st') ->
  st_mem st' tsz 0 = conv (tenv tsz) (st_mem st n 0).
Proof.
  intros tenv oracle tsz n body fuel st o st' O H.
  unfold vla_decl, zoff, PVar in H.
  destruct fuel as [|f]; [discriminate|]. simpl in H.
  destruct f as [|f]; [discriminate|].
  destruct f as [|f]; [simpl in H; discriminate|].
  assert (E1 : exec tenv oracle (S f) (SSet tsz (PConst 0 KInt) (PLv n (PConst 0 KInt))) st =
               Some (ONormal, mkState (upd (st_mem st) tsz 0 (conv (tenv tsz) (st_mem st n 0))) (st_trace st)))
    by reflexivity.
  pose proof (ei_cons_normal _ _ _ _ _ _ _ _ _ _ H E1) as H2.
  eapply (inv_items tenv oracle tsz _ _ _ _ _ _ _ H2).
  - intros l r F; simpl in F; discriminate.
  - unfold ow_items; simpl; rewrite O; reflexivity.
  - unfold inv; simpl; apply upd_same.
Qed.

(** ** Compound literals in loops: re-initialized at every iteration *)

Definition cl_loop (t : ident) (ls : list label) (v : Z) (k : ikind) (rest : list item) : stmt :=
  SLoop ((ls, SSet t zoff (PConst v k)) :: rest).

(** Whatever the exit ([break], [return], [goto] out of the loop), the
    literal holds its initializer, also when [rest] jumps back with
    [goto] or [continue] (the literal's item may carry labels). *)
Theorem compound_literal_reinit : forall tenv oracle t ls v k rest fuel st o st',
  ow_items tenv t (conv (tenv t) (conv k v)) rest = true ->
  exec tenv oracle fuel (cl_loop t ls v k rest) st = Some (o, st') ->
  st_mem st' t 0 = conv (tenv t) (conv k v).
Proof.
  intros tenv oracle t ls v k rest fuel st o st' O H.
  set (c := conv (tenv t) (conv k v)) in *.
  set (body := (ls, SSet t zoff (PConst v k)) :: rest).
  assert (Ob : ow_items tenv t c body = true).
  { unfold body, ow_items; simpl. unfold set_ok; rewrite Z.eqb_refl; simpl.
    fold c; rewrite Z.eqb_refl; simpl. exact O. }
  assert (OL : ow tenv t c (SLoop body) = true) by (simpl; rewrite ow_block; exact Ob).
  unfold cl_loop in H; fold body in H.
  destruct fuel as [|f]; [discriminate|]. simpl in H.
  destruct (exec_items tenv oracle f body body st) as [[o1 st1]|] eqn:E; [|discriminate].
  assert (I1 : inv t c st1).
  { destruct f as [|f]; [discriminate|].
    destruct f as [|f]; [unfold body in E; simpl in E; discriminate|].
    assert (E1 : exec tenv oracle (S f) (SSet t zoff (PConst v k)) st =
                 Some (ONormal, mkState (upd (st_mem st) t 0 c) (st_trace st))) by reflexivity.
    pose proof (ei_cons_normal _ _ _ _ _ _ _ _ _ _ E E1) as E2.
    eapply (inv_items tenv oracle t c _ _ _ _ _ _ E2).
    - apply labs_ok_of; exact Ob.
    - exact O.
    - unfold inv; simpl; apply upd_same. }
  destruct o1; try (inversion H; subst; exact I1); eapply inv_exec; eauto.
Qed.

(** ** Statement expressions *)

(** GNU [x = ({ items; e })]: run [items], then store the value of [e]. *)
Definition stmt_expr_src (tenv : ident -> ikind) (oracle : ident -> nat -> list Z -> Z) (fuel : nat)
  (items : list item) (e : pexpr) (x : ident) (st : state) : option state :=
  match exec_items tenv oracle fuel items items st with
  | Some (ONormal, st1) =>
      match peval tenv (st_mem st1) e with
      | Some (v, _) => Some (mkState (upd (st_mem st1) x 0 (conv (tenv x) v)) (st_trace st1))
      | None => None
      end
  | _ => None
  end.

Definition stmt_expr_lower (items : list item) (e : pexpr) (x : ident) : stmt :=
  SBlock (items ++ [([], SSet x zoff e)]).

Lemma find_label_app : forall l all tail r, find_label l all = Some r -> find_label l (all ++ tail) = Some (r ++ tail).
Proof.
  intros l all; induction all as [|[ls s] u IH]; simpl; intros tail r H; [discriminate|].
  destruct (existsb (Z.eqb l) ls); [inversion H; subst; reflexivity|auto].
Qed.

Lemma items_app_normal : forall tenv oracle n all rest st st1,
  exec_items tenv oracle n all rest st = Some (ONormal, st1) ->
  forall tail m res, exec_items tenv oracle m (all ++ tail) tail st1 = Some res ->
  exists k, exec_items tenv oracle k (all ++ tail) (rest ++ tail) st = Some res.
Proof.
  intros tenv oracle n; induction n as [|n IH]; intros all rest st st1 H tail m res H2; [discriminate|].
  destruct rest as [|[ls s] r]; simpl in H.
  - inversion H; subst. exists m. exact H2.
  - destruct (exec tenv oracle n s st) as [[o1 s1]|] eqn:E; [|discriminate].
    destruct o1; simpl in H; try discriminate.
    + destruct (IH _ _ _ _ H tail m res H2) as [k Hk]. exists (S (n + k)). simpl.
      rewrite (exec_mono tenv oracle n s st _ E (n + k)) by lia.
      apply (exec_items_mono tenv oracle k _ _ _ _ Hk). lia.
    + destruct (find_label l all) as [r'|] eqn:F; [|discriminate].
      destruct (IH _ _ _ _ H tail m res H2) as [k Hk]. exists (S (n + k)). simpl.
      rewrite (exec_mono tenv oracle n s st _ E (n + k)) by lia.
      rewrite (find_label_app _ _ tail _ F).
      apply (exec_items_mono tenv oracle k _ _ _ _ Hk). lia.
Qed.

(** The lowered block computes the statement expression, including
    [goto] between the items of the expression. *)
Theorem stmt_expr_sound : forall tenv oracle fuel items e x st st',
  stmt_expr_src tenv oracle fuel items e x st = Some st' ->
  exists n, exec tenv oracle n (stmt_expr_lower items e x) st = Some (ONormal, st').
Proof.
  intros tenv oracle fuel items e x st st' H. unfold stmt_expr_src in H.
  destruct (exec_items tenv oracle fuel items items st) as [[o st1]|] eqn:E; [|discriminate].
  destruct o; try discriminate.
  destruct (peval tenv (st_mem st1) e) as [[v k]|] eqn:Ev; [|discriminate].
  inversion H; subst; clear H.
  set (tail := [([] : list label, SSet x zoff e)]).
  assert (T : exec_items tenv oracle 2 (items ++ tail) tail st1 =
              Some (ONormal, mkState (upd (st_mem st1) x 0 (conv (tenv x) v)) (st_trace st1))).
  { unfold tail, zoff; simpl. rewrite Ev. reflexivity. }
  destruct (items_app_normal tenv oracle fuel items items st st1 E tail 2 _ T) as [kk Hk].
  exists (S kk). unfold stmt_expr_lower. simpl. exact Hk.
Qed.
