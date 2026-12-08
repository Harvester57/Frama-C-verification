(** * CtLower: verified lowering of assignments ([cabs2cil.ml])

    Model of the [cabs2cil.ml] lowering of an assignment [x = r] whose
    right-hand side [r] combines pure expressions, conditionals
    [c ? r2 : r3], calls [f(args)] and short-circuit [&&] / [||]
    (C99 6.5.13-6.5.16), and of compound assignments [x op= e] and
    postfix [y = x++] (6.5.2.4, 6.5.16.2).

    The source semantics [reval] follows the C99 abstract machine: a
    conditional converts the value of the evaluated branch to the
    common type of both branches (6.5.15p5), [&&] / [||] evaluate their
    right operand only when needed and yield [0] / [1], the result of a
    call is the returned value of the callee's type, and the assignment
    converts the value to the type of [x] (6.5.16.1p2).

    The lowering threads a chain of pending conversions ([cop]) into
    the branches, exactly as [cabs2cil.ml] forwards its [ASet] target
    into the branches of [?:] (lines 7342-7365) and into calls
    ([Call(Some lv)], lines 7105-7113):
    - [low] (verified) adds the conversion to the conditional's type
      [tresult] in every branch, and stores a call result directly into
      [x] only when the conversion is the identity ([collapse_ok]);
    - [low_up] (upstream) forwards [ASet] into the branches without the
      conversion to [tresult] ([cond_assign_tresult], #243) and
      collapses calls by signedness and storage size only, which treats
      [_Bool] as [unsigned char] ([allow_return_collapse],
      lines 3366-3378, [bool_call_collapse], #244).

    Theorem [low_sound]: every defined source evaluation is matched by
    the lowered statement, with the same trace, the converted value in
    [x], and the same values in every other user variable (temporaries
    [tmp k] of kind [k] are the only other writes).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang.
Import ListNotations.
Open Scope Z_scope.

(** ** Pending conversion chains *)

Inductive cop : Type := CCv (k : ikind) | CNe0.

Definition app_op (o : cop) (e : pexpr) : pexpr :=
  match o with CCv k => PCast k e | CNe0 => PNot (PNot e) end.

Fixpoint app_ops (os : list cop) (e : pexpr) : pexpr :=
  match os with [] => e | o :: r => app_ops r (app_op o e) end.

Definition opz (o : cop) (v : Z) : Z :=
  match o with CCv k => conv k v | CNe0 => b2z (negb (Z.eqb v 0)) end.

Fixpoint opsz (os : list cop) (v : Z) : Z :=
  match os with [] => v | o :: r => opsz r (opz o v) end.

Lemma peval_app_ops : forall tenv m os e v k, peval tenv m e = Some (v, k) ->
  exists k', peval tenv m (app_ops os e) = Some (opsz os v, k').
Proof.
  intros tenv m os; induction os as [|o os IH]; intros e v k H; simpl; [eauto|].
  destruct o as [k0|]; simpl.
  - apply (IH (PCast k0 e) (conv k0 v) k0); simpl; rewrite H; reflexivity.
  - apply (IH (PNot (PNot e)) (b2z (negb (Z.eqb v 0))) KInt); simpl; rewrite H.
    destruct (Z.eqb_spec v 0); reflexivity.
Qed.

(** ** Static types and collapse rules *)

Fixpoint ptype (tenv : ident -> ikind) (e : pexpr) : ikind :=
  match e with
  | PConst _ k => k
  | PLv x _ => tenv x
  | PBin o a b => res_kind o (ptype tenv a) (ptype tenv b)
  | PNot _ => KInt
  | PCast k _ => k
  end.

(** Storage size in bits ([Cil.bitsSizeOf]; [_Bool] occupies a byte,
    a bit-field its width, [bitsSizeOfBitfield]). *)
Definition ik_size (k : ikind) : Z := match k with KBool => 8 | k => ik_bits k end.

Definition is_bool (k : ikind) : bool := match k with KBool => true | _ => false end.

(** [allow_return_collapse] (cabs2cil.ml:3366-3378) on integer kinds. *)
Definition collapse_up (lv f : ikind) : bool :=
  Bool.eqb (ik_signed lv) (ik_signed f) && Z.eqb (ik_size lv) (ik_size f).

Definition collapse_ok (lv f : ikind) : bool :=
  collapse_up lv f && Bool.eqb (is_bool lv) (is_bool f).

Theorem collapse_ok_sound : forall lv f v, collapse_ok lv f = true -> in_range f v = true -> conv lv v = v.
Proof.
  intros lv f v H R; unfold collapse_ok, collapse_up in H.
  apply andb_prop in H; destruct H as [H B]; apply andb_prop in H; destruct H as [S Z1].
  apply Bool.eqb_prop in S, B; apply Z.eqb_eq in Z1.
  destruct (ikind_eq_dec lv KBool) as [->|N].
  - destruct f; simpl in B; try discriminate.
    unfold in_range in R; simpl in R; apply andb_prop in R; destruct R as [R1 R2];
      rewrite Z.leb_le in R1, R2; simpl.
    destruct (Z.eqb_spec v 0); lia.
  - assert (Nf : f <> KBool) by (intro E; subst f; destruct lv; simpl in B; congruence).
    apply conv_id.
    assert (Bits : ik_bits lv = ik_bits f).
    { destruct lv; destruct f; simpl in *; congruence. }
    unfold in_range in *; rewrite min_nb, max_nb in * by assumption.
    rewrite S, Bits; exact R.
Qed.

(** ** Right-hand sides and their C99 semantics *)

Inductive rhs : Type :=
  | RPure (e : pexpr)
  | RCond (c : pexpr) (r2 r3 : rhs)
  | RCall (f : ident) (args : list pexpr) (rk : ikind)
  | RAnd (a : pexpr) (r : rhs)
  | ROr (a : pexpr) (r : rhs).

Section SEM.

Variable tenv : ident -> ikind.
Variable oracle : ident -> nat -> list Z -> Z.

(** C99 6.5.15p5 on integer operands: usual arithmetic conversions. *)
Fixpoint rkind (r : rhs) : ikind :=
  match r with
  | RPure e => ptype tenv e
  | RCond _ r2 r3 => uac (rkind r2) (rkind r3)
  | RCall _ _ rk => rk
  | RAnd _ _ | ROr _ _ => KInt
  end.

Fixpoint reval (r : rhs) (st : state) : option (Z * state) :=
  match r with
  | RPure e =>
      match peval tenv (st_mem st) e with Some (v, _) => Some (v, st) | None => None end
  | RCond c r2 r3 =>
      match peval tenv (st_mem st) c with
      | Some (vc, _) =>
          match reval (if Z.eqb vc 0 then r3 else r2) st with
          | Some (v, st') => Some (conv (uac (rkind r2) (rkind r3)) v, st')
          | None => None
          end
      | None => None
      end
  | RCall f args _ =>
      match peval_list tenv (st_mem st) args with
      | Some vs => Some (oracle f (length (st_trace st)) vs,
                         mkState (st_mem st) (st_trace st ++ [(f, vs)]))
      | None => None
      end
  | RAnd a r1 =>
      match peval tenv (st_mem st) a with
      | Some (va, _) =>
          if Z.eqb va 0 then Some (0, st)
          else match reval r1 st with
               | Some (v, st') => Some (b2z (negb (Z.eqb v 0)), st')
               | None => None
               end
      | None => None
      end
  | ROr a r1 =>
      match peval tenv (st_mem st) a with
      | Some (va, _) =>
          if Z.eqb va 0 then
            match reval r1 st with
            | Some (v, st') => Some (b2z (negb (Z.eqb v 0)), st')
            | None => None
            end
          else Some (1, st)
      | None => None
      end
  end.

(** [x = r] (6.5.16.1p2). *)
Definition asg_src (x : ident) (r : rhs) (st : state) : option state :=
  match reval r st with
  | Some (v, st') => Some (mkState (upd (st_mem st') x 0 (conv (tenv x) v)) (st_trace st'))
  | None => None
  end.

(** ** Lowerings *)

Variable tmp : ikind -> ident.

Definition zero_off : pexpr := PConst 0 KInt.

Fixpoint low (x : ident) (os : list cop) (r : rhs) : stmt :=
  match r with
  | RPure e => SSet x zero_off (app_ops os e)
  | RCond c r2 r3 =>
      let k := uac (rkind r2) (rkind r3) in
      SIf c (low x (CCv k :: os) r2) (low x (CCv k :: os) r3)
  | RCall f args rk =>
      match os with
      | [] => if collapse_ok (tenv x) rk then SCall (Some x) f args
              else SBlock [([], SCall (Some (tmp rk)) f args); ([], SSet x zero_off (PVar (tmp rk)))]
      | _ => SBlock [([], SCall (Some (tmp rk)) f args); ([], SSet x zero_off (app_ops os (PVar (tmp rk))))]
      end
  | RAnd a r1 => SIf a (low x (CNe0 :: os) r1) (SSet x zero_off (app_ops os (PConst 0 KInt)))
  | ROr a r1 => SIf a (SSet x zero_off (app_ops os (PConst 1 KInt))) (low x (CNe0 :: os) r1)
  end.

(** Upstream: [ASet] is forwarded into the branches of [?:] with no
    conversion to [tresult]; calls are collapsed by [collapse_up]. *)
Fixpoint low_up (x : ident) (os : list cop) (r : rhs) : stmt :=
  match r with
  | RPure e => SSet x zero_off (app_ops os e)
  | RCond c r2 r3 =>
      match os with
      | [] => SIf c (low_up x [] r2) (low_up x [] r3)
      | _ => let k := uac (rkind r2) (rkind r3) in
             SIf c (low_up x (CCv k :: os) r2) (low_up x (CCv k :: os) r3)
      end
  | RCall f args rk =>
      match os with
      | [] => if collapse_up (tenv x) rk then SCall (Some x) f args
              else SBlock [([], SCall (Some (tmp rk)) f args); ([], SSet x zero_off (PVar (tmp rk)))]
      | _ => SBlock [([], SCall (Some (tmp rk)) f args); ([], SSet x zero_off (app_ops os (PVar (tmp rk))))]
      end
  | RAnd a r1 => SIf a (low_up x (CNe0 :: os) r1) (SSet x zero_off (app_ops os (PConst 0 KInt)))
  | ROr a r1 => SIf a (SSet x zero_off (app_ops os (PConst 1 KInt))) (low_up x (CNe0 :: os) r1)
  end.

(** ** Soundness of [low] *)

Definition is_tmp (y : ident) : Prop := exists k, y = tmp k.

(** Well-formedness: temporaries have their kind, calls return values
    of their declared kind. *)
Definition tmp_ok : Prop := forall k, tenv (tmp k) = k.

Fixpoint calls_wt (r : rhs) : Prop :=
  match r with
  | RPure _ => True
  | RCond _ r2 r3 => calls_wt r2 /\ calls_wt r3
  | RCall f _ rk => tenv (tmp rk) = rk /\ forall n vs, in_range rk (oracle f n vs) = true
  | RAnd _ r1 | ROr _ r1 => calls_wt r1
  end.

Lemma reval_mem : forall r st v st', reval r st = Some (v, st') -> st_mem st' = st_mem st.
Proof.
  induction r as [e|c r2 IH2 r3 IH3|f args rk|a r IH|a r IH]; intros st v st' H; simpl in H.
  - destruct (peval tenv (st_mem st) e) as [[v0 k]|]; inversion H; auto.
  - destruct (peval tenv (st_mem st) c) as [[vc k]|]; [|discriminate].
    destruct (reval (if Z.eqb vc 0 then r3 else r2) st) as [[v0 s0]|] eqn:E; [|discriminate].
    inversion H; subst. destruct (Z.eqb vc 0); eauto.
  - destruct (peval_list tenv (st_mem st) args); inversion H; auto.
  - destruct (peval tenv (st_mem st) a) as [[va k]|]; [|discriminate].
    destruct (Z.eqb va 0); [inversion H; auto|].
    destruct (reval r st) as [[v0 s0]|] eqn:E; inversion H; subst; eauto.
  - destruct (peval tenv (st_mem st) a) as [[va k]|]; [|discriminate].
    destruct (Z.eqb va 0); [|inversion H; auto].
    destruct (reval r st) as [[v0 s0]|] eqn:E; inversion H; subst; eauto.
Qed.

Definition low_post (x : ident) (os : list cop) (v : Z) (st' st'' : state) : Prop :=
  st_trace st'' = st_trace st' /\
  st_mem st'' x 0 = conv (tenv x) (opsz os v) /\
  (forall y o, ~ is_tmp y -> (y <> x \/ o <> 0) -> st_mem st'' y o = st_mem st' y o).

Lemma set_post : forall x os e v k st n,
  peval tenv (st_mem st) (app_ops os e) = Some (opsz os v, k) ->
  exec tenv oracle (S n) (SSet x zero_off (app_ops os e)) st =
  Some (ONormal, mkState (upd (st_mem st) x 0 (conv (tenv x) (opsz os v))) (st_trace st)).
Proof. intros x os e v k st n H; simpl; rewrite H; reflexivity. Qed.

Lemma set_post_ok : forall x os v st,
  low_post x os v st (mkState (upd (st_mem st) x 0 (conv (tenv x) (opsz os v))) (st_trace st)).
Proof.
  intros x os v st; repeat split; simpl; [apply upd_same|].
  intros y o _ D; apply upd_other; destruct D; auto.
Qed.

Theorem low_sound : forall r x os st v st',
  ~ is_tmp x -> calls_wt r ->
  reval r st = Some (v, st') ->
  exists n st'', exec tenv oracle n (low x os r) st = Some (ONormal, st'') /\ low_post x os v st' st''.
Proof.
  intros r x; induction r as [e|c r2 IH2 r3 IH3|f args rk|a r1 IH|a r1 IH];
    intros os st v st' Tx Wt H; simpl in H.
  - destruct (peval tenv (st_mem st) e) as [[v0 k]|] eqn:E; inversion H; subst; clear H.
    destruct (peval_app_ops tenv (st_mem st') os e v k E) as [k' E'].
    exists 1%nat; eexists; split; [simpl; rewrite E'; reflexivity|apply set_post_ok].
  - destruct (peval tenv (st_mem st) c) as [[vc kc]|] eqn:Ec; [|discriminate].
    destruct Wt as [W2 W3].
    destruct (reval (if Z.eqb vc 0 then r3 else r2) st) as [[v0 s0]|] eqn:E; [|discriminate].
    inversion H; subst; clear H.
    destruct (Z.eqb vc 0) eqn:Z0.
    + destruct (IH3 (CCv (uac (rkind r2) (rkind r3)) :: os) st v0 st' Tx W3 E) as (n & s2 & X & P).
      exists (S n), s2; split; [simpl; rewrite Ec, Z0; exact X|exact P].
    + destruct (IH2 (CCv (uac (rkind r2) (rkind r3)) :: os) st v0 st' Tx W2 E) as (n & s2 & X & P).
      exists (S n), s2; split; [simpl; rewrite Ec, Z0; exact X|exact P].
  - destruct (peval_list tenv (st_mem st) args) as [vs|] eqn:Ea; [|discriminate].
    inversion H; subst; clear H.
    set (rv := oracle f (length (st_trace st)) vs).
    destruct Wt as [Tk Wt].
    assert (Rr : in_range rk rv = true) by apply Wt.
    set (tr := st_trace st ++ [(f, vs)]).
    assert (Gen : forall os', os' = os -> exists n st'',
      exec tenv oracle n (SBlock [([], SCall (Some (tmp rk)) f args);
                                  ([], SSet x zero_off (app_ops os' (PVar (tmp rk))))]) st = Some (ONormal, st'') /\
      low_post x os rv (mkState (st_mem st) tr) st'').
    { intros os' ->.
      set (m1 := upd (st_mem st) (tmp rk) 0 rv).
      assert (Ev : peval tenv m1 (PVar (tmp rk)) = Some (rv, rk)).
      { simpl. unfold m1; rewrite upd_same, Tk; reflexivity. }
      destruct (peval_app_ops tenv m1 os (PVar (tmp rk)) rv rk Ev) as [k' E'].
      exists 4%nat, (mkState (upd m1 x 0 (conv (tenv x) (opsz os rv))) tr); split.
      - simpl. rewrite Ea. fold rv tr m1. simpl. rewrite E'. reflexivity.
      - repeat split; simpl; [apply upd_same|].
        intros y o Ny D. rewrite upd_other by (destruct D; auto).
        unfold m1; apply upd_other; left; intro Ey; apply Ny; exists rk; exact Ey. }
    destruct os as [|o os0].
    + simpl. destruct (collapse_ok (tenv x) rk) eqn:C.
      * exists 1%nat, (mkState (upd (st_mem st) x 0 rv) tr); split; [simpl; rewrite Ea; reflexivity|].
        repeat split; simpl; [rewrite upd_same; symmetry; exact (collapse_ok_sound _ _ _ C Rr)|].
        intros y o _ D; apply upd_other; destruct D; auto.
      * exact (Gen [] eq_refl).
    + exact (Gen (o :: os0) eq_refl).
  - destruct (peval tenv (st_mem st) a) as [[va ka]|] eqn:Ea; [|discriminate].
    destruct (Z.eqb va 0) eqn:Z0.
    + inversion H; subst; clear H.
      destruct (peval_app_ops tenv (st_mem st') os (PConst 0 KInt) 0 KInt eq_refl) as [k' E'].
      exists 2%nat; eexists; split; [simpl; rewrite Ea, Z0; simpl in E'; rewrite E'; reflexivity|apply set_post_ok].
    + destruct (reval r1 st) as [[v0 s0]|] eqn:E; [|discriminate].
      inversion H; subst; clear H.
      destruct (IH (CNe0 :: os) st v0 st' Tx Wt E) as (n & s2 & X & P).
      exists (S n), s2; split; [simpl; rewrite Ea, Z0; exact X|exact P].
  - destruct (peval tenv (st_mem st) a) as [[va ka]|] eqn:Ea; [|discriminate].
    destruct (Z.eqb va 0) eqn:Z0.
    + destruct (reval r1 st) as [[v0 s0]|] eqn:E; [|discriminate].
      inversion H; subst; clear H.
      destruct (IH (CNe0 :: os) st v0 st' Tx Wt E) as (n & s2 & X & P).
      exists (S n), s2; split; [simpl; rewrite Ea, Z0; exact X|exact P].
    + inversion H; subst; clear H.
      destruct (peval_app_ops tenv (st_mem st') os (PConst 1 KInt) 1 KInt eq_refl) as [k' E'].
      exists 2%nat; eexists; split; [simpl; rewrite Ea, Z0; simpl in E'; rewrite E'; reflexivity|apply set_post_ok].
Qed.

(** The assignment [x = r] as a whole. *)
Theorem asg_sound : forall r x st st',
  ~ is_tmp x -> calls_wt r ->
  asg_src x r st = Some st' ->
  exists n st'', exec tenv oracle n (low x [] r) st = Some (ONormal, st'') /\
    st_trace st'' = st_trace st' /\ (forall y o, ~ is_tmp y -> st_mem st'' y o = st_mem st' y o).
Proof.
  intros r x st st' Tx Wt H; unfold asg_src in H.
  destruct (reval r st) as [[v s1]|] eqn:E; [|discriminate]; inversion H; subst; clear H.
  destruct (low_sound r x [] st v s1 Tx Wt E) as (n & s2 & X & T & Vx & Oth).
  exists n, s2; repeat split; auto.
  intros y o Ny; simpl.
  destruct (Z.eqb_spec y x) as [->|Dy]; [destruct (Z.eqb_spec o 0) as [->|Do]|].
  - rewrite upd_same; exact Vx.
  - rewrite upd_other by auto; apply Oth; auto.
  - rewrite upd_other by auto; apply Oth; auto.
Qed.

(** ** Compound assignment and postfix increment (6.5.16.2, 6.5.2.4) *)

Definition asgop_src (o : binop) (x : ident) (e : pexpr) (st : state) : option state :=
  match peval tenv (st_mem st) e with
  | Some (v, k) =>
      match binop_eval o (tenv x) (st_mem st x 0) k v with
      | Some (r, _) => Some (mkState (upd (st_mem st) x 0 (conv (tenv x) r)) (st_trace st))
      | None => None
      end
  | None => None
  end.

Definition low_asgop (o : binop) (x : ident) (e : pexpr) : stmt := SSet x zero_off (PBin o (PVar x) e).

Theorem asgop_sound : forall o x e st st', asgop_src o x e st = Some st' ->
  exec tenv oracle 1 (low_asgop o x e) st = Some (ONormal, st').
Proof.
  intros o x e st st' H; unfold asgop_src in H; simpl.
  destruct (peval tenv (st_mem st) e) as [[v k]|]; [|discriminate].
  destruct (binop_eval o (tenv x) (st_mem st x 0) k v) as [[r rk]|]; inversion H; reflexivity.
Qed.

(** [y = x++] (or [x--] with [d = -1]); the result is the old value. *)
Definition postinc_src (y x : ident) (d : Z) (st : state) : option state :=
  let old := st_mem st x 0 in
  match binop_eval OAdd (tenv x) old KInt d with
  | Some (r, _) =>
      let m1 := upd (st_mem st) x 0 (conv (tenv x) r) in
      Some (mkState (upd m1 y 0 (conv (tenv y) old)) (st_trace st))
  | None => None
  end.

(** [cabs2cil.ml:6105-6137]: [tmp = x; x = x + d; y = tmp]. *)
Definition low_postinc (y x : ident) (d : Z) : stmt :=
  SBlock [([], SSet (tmp (tenv x)) zero_off (PVar x));
          ([], SSet x zero_off (PBin OAdd (PVar x) (PConst d KInt)));
          ([], SSet y zero_off (PVar (tmp (tenv x))))].

Theorem postinc_sound : forall y x d st st',
  tenv (tmp (tenv x)) = tenv x -> ~ is_tmp x -> ~ is_tmp y -> y <> x -> in_range KInt d = true ->
  in_range (tenv x) (st_mem st x 0) = true ->
  postinc_src y x d st = Some st' ->
  exists st'', exec tenv oracle 5 (low_postinc y x d) st = Some (ONormal, st'') /\
    st_trace st'' = st_trace st' /\ (forall z o, ~ is_tmp z -> st_mem st'' z o = st_mem st' z o).
Proof.
  intros y x d st st' Tk Nx Ny D Rd Wx H; unfold postinc_src in H.
  destruct (binop_eval OAdd (tenv x) (st_mem st x 0) KInt d) as [[r rk]|] eqn:E; [|discriminate].
  inversion H; subst; clear H.
  set (t := tmp (tenv x)).
  assert (Tx : t <> x) by (intro Q; apply Nx; exists (tenv x); symmetry; exact Q).
  assert (Ty : t <> y) by (intro Q; apply Ny; exists (tenv x); symmetry; exact Q).
  assert (Cd : conv KInt d = d) by (apply conv_id; exact Rd).
  set (m1 := upd (st_mem st) t 0 (conv (tenv t) (st_mem st x 0))).
  assert (Ox : m1 x 0 = st_mem st x 0) by (unfold m1; apply upd_other; auto).
  set (m2 := upd m1 x 0 (conv (tenv x) r)).
  assert (Ot : m2 t 0 = st_mem st x 0).
  { unfold m2, m1, t; rewrite upd_other by auto; rewrite upd_same, Tk.
    apply conv_id; exact Wx. }
  exists (mkState (upd m2 y 0 (conv (tenv y) (m2 t 0))) (st_trace st)); split.
  - simpl. fold t. fold m1. rewrite Ox, E. fold m2. simpl. rewrite Ot. reflexivity.
  - split; [reflexivity|].
    intros z o Nz; cbn [st_mem].
    assert (Zt : z <> t) by (intro Q; apply Nz; exists (tenv x); exact Q).
    rewrite Ot. unfold m2, m1, upd.
    destruct (Z.eqb z y && Z.eqb o 0); auto.
    destruct (Z.eqb z x && Z.eqb o 0); auto.
    destruct (Z.eqb_spec z t); [contradiction|]. reflexivity.
Qed.

End SEM.
