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
Fixpoint calls_wt (r : rhs) : Prop :=
  match r with
  | RPure _ => True
  | RCond _ r2 r3 => calls_wt r2 /\ calls_wt r3
  | RCall f _ rk => tenv (tmp rk) = rk /\ forall n vs, in_range rk (oracle f n vs) = true
  | RAnd _ r1 | ROr _ r1 => calls_wt r1
  end.

Definition low_post (x : ident) (os : list cop) (v : Z) (st' st'' : state) : Prop :=
  st_trace st'' = st_trace st' /\
  st_mem st'' x 0 = conv (tenv x) (opsz os v) /\
  (forall y o, ~ is_tmp y -> (y <> x \/ o <> 0) -> st_mem st'' y o = st_mem st' y o).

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
    exists 1%nat; eexists; split; [simpl; change (wrap_s 32 0) with 0; rewrite E'; reflexivity|apply set_post_ok].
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
      { simpl. change (wrap_s 32 0) with 0. unfold m1; rewrite upd_same, Tk; reflexivity. }
      destruct (peval_app_ops tenv m1 os (PVar (tmp rk)) rv rk Ev) as [k' E'].
      exists 4%nat, (mkState (upd m1 x 0 (conv (tenv x) (opsz os rv))) tr); split.
      - simpl. rewrite Ea. fold rv tr m1. simpl. change (wrap_s 32 0) with 0. rewrite E'. reflexivity.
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
      exists 2%nat; eexists; split; [simpl; rewrite Ea, Z0; simpl in *; change (wrap_s 32 0) with 0 in *; rewrite E'; reflexivity|apply set_post_ok].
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
      exists 2%nat; eexists; split; [simpl; rewrite Ea, Z0; simpl in *; change (wrap_s 32 0) with 0 in *; rewrite E'; reflexivity|apply set_post_ok].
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
  change (wrap_s 32 0) with 0.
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
  - simpl. change (wrap_s 32 0) with 0. fold t. fold m1. rewrite Ox.
    change (wrap_s 32 d) with (conv KInt d). rewrite Cd, E. fold m2. simpl.
    change (wrap_s 32 0) with 0. rewrite Ot. reflexivity.
  - split; [reflexivity|].
    intros z o Nz; cbn [st_mem].
    assert (Zt : z <> t) by (intro Q; apply Nz; exists (tenv x); exact Q).
    rewrite Ot. unfold m2, m1, upd.
    destruct (Z.eqb z y && Z.eqb o 0); auto.
    destruct (Z.eqb z x && Z.eqb o 0); auto.
    destruct (Z.eqb_spec z t); [contradiction|]. reflexivity.
Qed.

(** Indexed compound assignment [a[idx] op= e] (C99 6.5.16.2p3):
    [idx] is evaluated once into a temporary before reading and writing [a]. *)
Fixpoint reads_tmp_p (e : pexpr) : Prop :=
  match e with
  | PConst _ _ => False
  | PLv x off => is_tmp x \/ reads_tmp_p off
  | PBin _ a b => reads_tmp_p a \/ reads_tmp_p b
  | PNot a | PCast _ a => reads_tmp_p a
  end.

Lemma peval_upd_tmp : forall m t0 v0 e,
  is_tmp t0 -> ~ reads_tmp_p e -> peval tenv (upd m t0 0 v0) e = peval tenv m e.
Proof.
  intros m t0 v0 e Ht.
  induction e as [z k|x off IH|o a IHa b IHb|a IH|k a IH]; intros Nr; simpl in *; auto.
  - rewrite IH by tauto. destruct (peval tenv m off) as [[vo ko]|]; auto.
    rewrite upd_other; [reflexivity|left; intro E; subst; apply Nr; left; exact Ht].
  - rewrite IHa, IHb by tauto; reflexivity.
  - rewrite IH by tauto; reflexivity.
  - rewrite IH by tauto; reflexivity.
Qed.

Definition asgop_idx_src (o : binop) (a : ident) (idx e : pexpr) (st : state) : option state :=
  match peval tenv (st_mem st) idx, peval tenv (st_mem st) e with
  | Some (oi, ki), Some (v, ke) =>
      match binop_eval o (tenv a) (st_mem st a (conv ki oi)) ke v with
      | Some (r, _) => Some (mkState (upd (st_mem st) a (conv ki oi) (conv (tenv a) r)) (st_trace st))
      | None => None
      end
  | _, _ => None
  end.

Definition low_asgop_idx (o : binop) (a : ident) (idx e : pexpr) (ki : ikind) : stmt :=
  let t := tmp ki in
  SBlock [([], SSet t zero_off idx);
          ([], SSet a (PVar t) (PBin o (PLv a (PVar t)) e))].

Theorem asgop_idx_sound : forall o a idx e ki st st',
  tenv (tmp ki) = ki -> ~ is_tmp a -> ~ reads_tmp_p e ->
  (forall oi ki', peval tenv (st_mem st) idx = Some (oi, ki') -> ki' = ki) ->
  asgop_idx_src o a idx e st = Some st' ->
  exists st'', exec tenv oracle 4 (low_asgop_idx o a idx e ki) st = Some (ONormal, st'') /\
    st_trace st'' = st_trace st' /\ (forall z p, ~ is_tmp z -> st_mem st'' z p = st_mem st' z p).
Proof.
  intros o a idx e ki st st' Tk Na Ne Hki H; unfold asgop_idx_src in H.
  destruct (peval tenv (st_mem st) idx) as [[oi ki']|] eqn:Ei; [|discriminate].
  pose proof (Hki _ _ eq_refl) as Eki; subst ki'.
  destruct (peval tenv (st_mem st) e) as [[v ke]|] eqn:Ee; [|discriminate].
  destruct (binop_eval o (tenv a) (st_mem st a (conv ki oi)) ke v) as [[r rk]|] eqn:Eb; [|discriminate].
  inversion H; subst; clear H.
  set (t := tmp ki).
  assert (Tt : tenv t = ki) by exact Tk.
  assert (Ht : is_tmp t) by (exists ki; reflexivity).
  set (m1 := upd (st_mem st) t 0 (conv ki oi)).
  assert (Ea1 : m1 a (conv ki oi) = st_mem st a (conv ki oi)).
  { unfold m1; apply upd_other; left; intro Q; subst a; apply Na; exact Ht. }
  assert (Ee1 : peval tenv m1 e = Some (v, ke)).
  { unfold m1; rewrite peval_upd_tmp by assumption; exact Ee. }
  assert (Mt : m1 t 0 = conv ki oi) by (unfold m1; apply upd_same).
  exists (mkState (upd m1 a (conv ki oi) (conv (tenv a) r)) (st_trace st)); split.
  - unfold low_asgop_idx; simpl; change (wrap_s 32 0) with 0; rewrite Ei; fold t; rewrite Tt; fold m1; simpl.
    change (wrap_s 32 0) with 0; rewrite !Mt, Ea1, Ee1, Eb; reflexivity.
  - split; [reflexivity|].
    intros z p Nz; cbn [st_mem].
    unfold m1, upd.
    destruct (Z.eqb z a && Z.eqb p (conv ki oi)); auto.
    destruct (Z.eqb_spec z t); [subst z; contradiction|reflexivity].
Qed.

(** ** [for] and [do]-[while] [continue]-label lowering (cabs2cil.ml:3603-3609) *)

Fixpoint rw_cont (lc : label) (s : stmt) : stmt :=
  match s with
  | SContinue => SGoto lc
  | SIf c s1 s2 => SIf c (rw_cont lc s1) (rw_cont lc s2)
  | SBlock b => SBlock ((fix go (l : list item) : list item :=
                           match l with [] => [] | (ls, s) :: r => (ls, rw_cont lc s) :: go r end) b)
  | SLoop b => SLoop b
  | s => s
  end.

Fixpoint rw_cont_items (lc : label) (l : list item) : list item :=
  match l with [] => [] | (ls, s) :: r => (ls, rw_cont lc s) :: rw_cont_items lc r end.

Lemma rw_cont_block : forall lc b, rw_cont lc (SBlock b) = SBlock (rw_cont_items lc b).
Proof. intros lc b; simpl; f_equal; induction b as [|[ls s] r IH]; simpl; congruence. Qed.

Fixpoint no_label_s (l : label) (s : stmt) : bool :=
  match s with
  | SIf _ s1 s2 => no_label_s l s1 && no_label_s l s2
  | SBlock b => (fix go (xs : list item) : bool :=
                   match xs with [] => true | (ls, s) :: r => negb (existsb (Z.eqb l) ls) && no_label_s l s && go r end) b
  | SGoto l' => negb (Z.eqb l' l)
  | _ => true
  end.

Fixpoint no_label_items (l : label) (xs : list item) : bool :=
  match xs with [] => true | (ls, s) :: r => negb (existsb (Z.eqb l) ls) && no_label_s l s && no_label_items l r end.

Lemma no_label_block : forall l b, no_label_s l (SBlock b) = no_label_items l b.
Proof. intros l b; simpl; induction b as [|[ls s] r IH]; simpl; congruence. Qed.

Lemma find_label_rw_cont : forall lc l all, find_label l (rw_cont_items lc all) = option_map (rw_cont_items lc) (find_label l all).
Proof.
  intros lc l all; induction all as [|[ls s] r IH]; simpl; auto.
  destruct (existsb (Z.eqb l) ls); simpl; auto.
Qed.

Lemma find_label_absent_lc : forall lc all, no_label_items lc all = true -> find_label lc all = None.
Proof.
  intros lc all; induction all as [|[ls s] r IH]; simpl; intros H; auto.
  apply andb_prop in H; destruct H as [H Hr]; apply andb_prop in H; destruct H as [Hl _].
  apply negb_true_iff in Hl; rewrite Hl; auto.
Qed.

Lemma find_label_no_label_suffix : forall lc l all t, find_label l all = Some t ->
  no_label_items lc all = true -> no_label_items lc t = true.
Proof.
  intros lc l all; induction all as [|[ls s] r IH]; simpl; intros t H F; [discriminate|].
  destruct (existsb (Z.eqb l) ls); [inversion H; subst; exact F|].
  apply andb_prop in F; destruct F as [_ F]; eauto.
Qed.

Definition cont_out (lc : label) (o : outcome) : outcome :=
  match o with OContinue => OGoto lc | o => o end.

Lemma exec_loop_not_continue : forall n b st o st',
  exec tenv oracle n (SLoop b) st = Some (o, st') -> o <> OContinue.
Proof.
  induction n as [|n IH]; intros b st o st' H; [discriminate|].
  simpl in H; destruct (exec_items tenv oracle n b b st) as [[o1 s1]|]; [|discriminate].
  destruct o1; try (eapply IH; eauto; fail); inversion H; discriminate.
Qed.

Lemma rw_cont_sim : forall lc n,
  (forall s st o st', exec tenv oracle n s st = Some (o, st') -> no_label_s lc s = true ->
     exists n', exec tenv oracle n' (rw_cont lc s) st = Some (cont_out lc o, st')) /\
  (forall all rest st o st', exec_items tenv oracle n all rest st = Some (o, st') ->
     no_label_items lc all = true -> no_label_items lc rest = true ->
     exists n', exec_items tenv oracle n' (rw_cont_items lc all) (rw_cont_items lc rest) st = Some (cont_out lc o, st')).
Proof.
  intros lc n; induction n as [|n [IHs IHi]]; [split; intros; discriminate|].
  split.
  - intros s st o st' H F.
    destruct s as [|x off e|dst f args|c s1 s2|b|b| | |l|e]; simpl in H.
    + inversion H; subst; exists 1%nat; reflexivity.
    + destruct (peval tenv (st_mem st) off) as [[vo ko]|] eqn:Eo; [|discriminate].
      destruct (peval tenv (st_mem st) e) as [[v k]|] eqn:Ee; [|discriminate].
      inversion H; subst; exists 1%nat; simpl; rewrite Eo, Ee; reflexivity.
    + destruct (peval_list tenv (st_mem st) args) as [vs|] eqn:Ea; [|discriminate].
      destruct dst; inversion H; subst; exists 1%nat; simpl; rewrite Ea; reflexivity.
    + simpl in F; apply andb_prop in F; destruct F as [F1 F2].
      destruct (peval tenv (st_mem st) c) as [[vc kc]|] eqn:Ec; [|discriminate].
      destruct (IHs _ _ _ _ H ltac:(destruct (Z.eqb vc 0); assumption)) as [n' H'].
      exists (S n'); simpl; rewrite Ec; destruct (Z.eqb vc 0); exact H'.
    + assert (H0 : exec tenv oracle (S n) (SLoop b) st = Some (o, st')) by exact H.
      pose proof (exec_loop_not_continue _ _ _ _ _ H0) as Nc.
      exists (S n); simpl in *; destruct o; try congruence; exact H.
    + rewrite no_label_block in F; rewrite rw_cont_block.
      destruct (IHi _ _ _ _ _ H F F) as [n' H'].
      exists (S n'); simpl; exact H'.
    + inversion H; subst; exists 1%nat; reflexivity.
    + inversion H; subst; exists 1%nat; reflexivity.
    + inversion H; subst; exists 1%nat; reflexivity.
    + destruct e as [e|]; [destruct (peval tenv (st_mem st) e) as [[v k]|] eqn:Ee; [|discriminate]|];
        inversion H; subst; exists 1%nat; simpl; [rewrite Ee|]; reflexivity.
  - intros all rest st o st' H Fa Fr.
    destruct rest as [|[ls s] r]; simpl in H; [inversion H; subst; exists 1%nat; reflexivity|].
    simpl in Fr; apply andb_prop in Fr; destruct Fr as [Fr1 Fr2]; apply andb_prop in Fr1; destruct Fr1 as [Fl Fs].
    destruct (exec tenv oracle n s st) as [[o1 s1]|] eqn:E; [|discriminate].
    destruct (IHs _ _ _ _ E Fs) as [n1 H1].
    destruct o1; simpl in H1.
    + destruct (IHi _ _ _ _ _ H Fa Fr2) as [n2 H2].
      exists (S (n1 + n2)); simpl.
      rewrite (exec_mono tenv oracle _ _ _ _ H1 (n1 + n2) (Nat.le_add_r n1 n2)).
      exact (exec_items_mono tenv oracle _ _ _ _ _ H2 (n1 + n2) (Nat.le_add_l n2 n1)).
    + inversion H; subst; exists (S n1); simpl; rewrite H1; reflexivity.
    + inversion H; subst.
      assert (NL : find_label lc (rw_cont_items lc all) = None) by (rewrite find_label_rw_cont, find_label_absent_lc; auto).
      exists (S n1); simpl; rewrite H1, NL; reflexivity.
    + destruct (find_label l all) as [t|] eqn:FL.
      * destruct (IHi _ _ _ _ _ H Fa (find_label_no_label_suffix _ _ _ _ FL Fa)) as [n2 H2].
        exists (S (n1 + n2)); simpl.
        rewrite (exec_mono tenv oracle _ _ _ _ H1 (n1 + n2) (Nat.le_add_r n1 n2)), find_label_rw_cont, FL; simpl.
        exact (exec_items_mono tenv oracle _ _ _ _ _ H2 (n1 + n2) (Nat.le_add_l n2 n1)).
      * inversion H; subst; exists (S n1); simpl; rewrite H1, find_label_rw_cont, FL; reflexivity.
    + inversion H; subst; exists (S n1); simpl; rewrite H1; reflexivity.
Qed.

(** Direct source semantics of [for (; cond; step) body] (where [step]
    is an expression, so it completes normally) and [do body while (cond)]. *)
Fixpoint exec_for (fuel : nat) (cond : pexpr) (step body : stmt) (st : state) : option (outcome * state) :=
  match fuel with
  | O => None
  | S n =>
      match peval tenv (st_mem st) cond with
      | Some (vc, _) =>
          if Z.eqb vc 0 then Some (ONormal, st)
          else match exec tenv oracle n body st with
               | Some (ONormal, s1) | Some (OContinue, s1) =>
                   match exec tenv oracle n step s1 with
                   | Some (ONormal, s2) => exec_for n cond step body s2
                   | _ => None
                   end
               | Some (OBreak, s1) => Some (ONormal, s1)
               | res => res
               end
      | None => None
      end
  end.

Definition lower_for (lc : label) (cond : pexpr) (step body : stmt) : stmt :=
  SLoop [([], SIf cond SSkip SBreak); ([], rw_cont lc body); ([lc], step)].

Fixpoint exec_dowhile (fuel : nat) (body : stmt) (cond : pexpr) (st : state) : option (outcome * state) :=
  match fuel with
  | O => None
  | S n =>
      match exec tenv oracle n body st with
      | Some (ONormal, s1) | Some (OContinue, s1) =>
          match peval tenv (st_mem s1) cond with
          | Some (vc, _) => if Z.eqb vc 0 then Some (ONormal, s1) else exec_dowhile n body cond s1
          | None => None
          end
      | Some (OBreak, s1) => Some (ONormal, s1)
      | res => res
      end
  end.

Definition lower_dowhile (lc : label) (body : stmt) (cond : pexpr) : stmt :=
  SLoop [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)].

Lemma no_goto_lc_exec : forall lc n,
  (forall s st o st', exec tenv oracle n s st = Some (o, st') -> ~ In lc (gotos_of s) -> o <> OGoto lc) /\
  (forall all rest st o st', exec_items tenv oracle n all rest st = Some (o, st') ->
     (forall ls s, In (ls, s) all -> ~ In lc (gotos_of s)) ->
     (forall ls s, In (ls, s) rest -> ~ In lc (gotos_of s)) -> o <> OGoto lc).
Proof.
  intros lc n; induction n as [|n [IHs IHi]]; [split; intros; discriminate|].
  split.
  - intros s st o st' H Ng; destruct s as [|x off e|dst f args|c s1 s2|b|b| | |l|e]; simpl in H, Ng;
      try (inversion H; discriminate).
    + destruct (peval tenv (st_mem st) off) as [[vo ko]|]; [|discriminate].
      destruct (peval tenv (st_mem st) e) as [[v k]|]; inversion H; discriminate.
    + destruct (peval_list tenv (st_mem st) args); [|discriminate].
      destruct dst; inversion H; discriminate.
    + rewrite in_app_iff in Ng.
      destruct (peval tenv (st_mem st) c) as [[vc kc]|]; [|discriminate].
      destruct (Z.eqb vc 0); eapply IHs; eauto; tauto.
    + assert (Hb : forall ls s, In (ls, s) b -> ~ In lc (gotos_of s)).
      { clear H. induction b as [|[ls1 s1] r IHr]; intros ls s I; [contradiction|].
        simpl in Ng; rewrite in_app_iff in Ng; destruct I as [E|I]; [inversion E; subst; tauto|apply (IHr ltac:(tauto) ls s I)]. }
      destruct (exec_items tenv oracle n b b st) as [[o1 s1]|] eqn:E; [|discriminate].
      destruct o1; try (inversion H; subst; eapply IHi; eauto; fail); try (inversion H; discriminate);
        eapply IHs; eauto.
    + assert (Hb : forall ls s, In (ls, s) b -> ~ In lc (gotos_of s)).
      { clear H. induction b as [|[ls1 s1] r IHr]; intros ls s I; [contradiction|].
        simpl in Ng; rewrite in_app_iff in Ng; destruct I as [E|I]; [inversion E; subst; tauto|apply (IHr ltac:(tauto) ls s I)]. }
      eapply IHi; eauto.
    + inversion H; subst; intro Q; inversion Q; subst; apply Ng; left; reflexivity.
    + destruct e; [destruct (peval tenv (st_mem st) p) as [[v k]|]|]; inversion H; discriminate.
  - intros all rest st o st' H Ha Hr; destruct rest as [|[ls s] r]; simpl in H; [inversion H; discriminate|].
    destruct (exec tenv oracle n s st) as [[o1 s1]|] eqn:E; [|discriminate].
    assert (Hs : ~ In lc (gotos_of s)) by (apply Hr with ls; left; reflexivity).
    assert (Hr' : forall ls0 s0, In (ls0, s0) r -> ~ In lc (gotos_of s0)) by (intros ls0 s0 I; apply Hr with ls0; right; exact I).
    destruct o1; try (inversion H; discriminate).
    + eapply IHi; eauto.
    + destruct (find_label l all) as [t|] eqn:FL.
      * assert (Ht : forall ls0 s0, In (ls0, s0) t -> ~ In lc (gotos_of s0)).
        { clear - FL Ha. induction all as [|[ls1 s1] u IHu]; simpl in FL; [discriminate|].
          destruct (existsb (Z.eqb l) ls1); [inversion FL; subst; exact Ha|].
          apply IHu; [exact FL|intros ls0 s0 I; apply Ha with ls0; right; exact I]. }
        eapply IHi; eauto.
      * inversion H; subst; eapply IHs; [exact E|exact Hs].
Qed.

Lemma ei_cons_ok : forall k all ls s r st st1,
  exec tenv oracle k s st = Some (ONormal, st1) ->
  exec_items tenv oracle (S k) all ((ls, s) :: r) st = exec_items tenv oracle k all r st1.
Proof. intros k all ls s r st st1 H; simpl; rewrite H; reflexivity. Qed.

Lemma ei_cons_goto : forall k all ls s r st st1 l r',
  exec tenv oracle k s st = Some (OGoto l, st1) -> find_label l all = Some r' ->
  exec_items tenv oracle (S k) all ((ls, s) :: r) st = exec_items tenv oracle k all r' st1.
Proof. intros k all ls s r st st1 l r' H F; simpl; rewrite H, F; reflexivity. Qed.

Lemma ei_cons_stop : forall k all ls s r st o st1,
  exec tenv oracle k s st = Some (o, st1) ->
  (o = OBreak \/ o = OContinue \/ (exists v, o = OReturn v) \/ (exists l, o = OGoto l /\ find_label l all = None)) ->
  exec_items tenv oracle (S k) all ((ls, s) :: r) st = Some (o, st1).
Proof.
  intros k all ls s r st o st1 H [->|[->|[[v ->]|[l [-> F]]]]]; simpl; rewrite H; try reflexivity; rewrite F; reflexivity.
Qed.

Lemma exec_for_head : forall lc k cond step body st vc kc,
  peval tenv (st_mem st) cond = Some (vc, kc) -> Z.eqb vc 0 = false ->
  exec tenv oracle (S (S (S (S k)))) (lower_for lc cond step body) st =
  match exec_items tenv oracle (S (S k)) [([], SIf cond SSkip SBreak); ([], rw_cont lc body); ([lc], step)]
                                         [([], rw_cont lc body); ([lc], step)] st with
  | Some (ONormal, st') | Some (OContinue, st') => exec tenv oracle (S (S (S k))) (lower_for lc cond step body) st'
  | Some (OBreak, st') => Some (ONormal, st')
  | r => r
  end.
Proof.
  intros lc k cond step body st vc kc Ec Z0.
  set (L := lower_for lc cond step body).
  set (B := [([], SIf cond SSkip SBreak); ([], rw_cont lc body); ([lc], step)]).
  replace (exec tenv oracle (S (S (S (S k)))) L st) with
    (match exec_items tenv oracle (S (S (S k))) B B st with
     | Some (ONormal, st') | Some (OContinue, st') => exec tenv oracle (S (S (S k))) L st'
     | Some (OBreak, st') => Some (ONormal, st')
     | r => r
     end) by (subst L B; reflexivity).
  replace (exec_items tenv oracle (S (S (S k))) B B st) with
    (exec_items tenv oracle (S (S k)) B [([], rw_cont lc body); ([lc], step)] st); [reflexivity|].
  symmetry; unfold B at 2; apply ei_cons_ok; simpl; rewrite Ec, Z0; reflexivity.
Qed.

Theorem lower_for_sound : forall lc fuel cond step body st o st',
  no_label_s lc body = true -> ~ In lc (gotos_of body) ->
  exec_for fuel cond step body st = Some (o, st') ->
  exists n, exec tenv oracle n (lower_for lc cond step body) st = Some (o, st').
Proof.
  intros lc fuel; induction fuel as [|f IH]; intros cond step body st o st' Fl Ng H; [discriminate|].
  simpl in H. destruct (peval tenv (st_mem st) cond) as [[vc kc]|] eqn:Ec; [|discriminate].
  destruct (Z.eqb vc 0) eqn:Z0.
  - inversion H; subst; clear H.
    exists 4%nat; unfold lower_for; simpl; rewrite Ec, Z0; reflexivity.
  - destruct (exec tenv oracle f body st) as [[ob s1]|] eqn:Eb; [|discriminate].
    destruct (proj1 (rw_cont_sim lc f) _ _ _ _ Eb Fl) as [nb Hb].
    assert (StepCase : forall s1' o' st'',
      exec tenv oracle f step s1' = Some (ONormal, st'') ->
      exec_for f cond step body st'' = Some (o', st') ->
      forall nb' ob', exec tenv oracle nb' (rw_cont lc body) st = Some (ob', s1') ->
      (ob' = ONormal \/ ob' = OGoto lc) ->
      exists n, exec tenv oracle n (lower_for lc cond step body) st = Some (o', st')).
    { intros s1' o' st'' Es Ef nb' ob' Hb' Hob.
      destruct (IH cond step body st'' o' st' Fl Ng Ef) as [nl Hl].
      set (m := (nb' + f + nl + 6)%nat).
      exists (S (S (S (S (S (S m)))))).
      rewrite (exec_for_head lc (S (S m)) cond step body st vc kc Ec Z0).
      destruct Hob as [->| ->].
      - rewrite (ei_cons_ok (S (S (S m))) _ _ _ _ _ _ (exec_mono tenv oracle _ _ _ _ Hb' (S (S (S m))) ltac:(lia))).
        rewrite (ei_cons_ok (S (S m)) _ _ _ _ _ _ (exec_mono tenv oracle _ _ _ _ Es (S (S m)) ltac:(lia))).
        replace (exec_items tenv oracle (S (S m)) [([], SIf cond SSkip SBreak); ([], rw_cont lc body); ([lc], step)] [] st'')
          with (Some (ONormal, st'')) by reflexivity.
        exact (exec_mono tenv oracle _ _ _ _ Hl (S (S (S (S (S m))))) ltac:(lia)).
      - assert (FL : find_label lc [([], SIf cond SSkip SBreak); ([], rw_cont lc body); ([lc], step)] = Some [([lc], step)])
          by (simpl; rewrite Z.eqb_refl; reflexivity).
        rewrite (ei_cons_goto (S (S (S m))) _ _ _ _ _ _ _ _ (exec_mono tenv oracle _ _ _ _ Hb' (S (S (S m))) ltac:(lia)) FL).
        rewrite (ei_cons_ok (S (S m)) _ _ _ _ _ _ (exec_mono tenv oracle _ _ _ _ Es (S (S m)) ltac:(lia))).
        replace (exec_items tenv oracle (S (S m)) [([], SIf cond SSkip SBreak); ([], rw_cont lc body); ([lc], step)] [] st'')
          with (Some (ONormal, st'')) by reflexivity.
        exact (exec_mono tenv oracle _ _ _ _ Hl (S (S (S (S (S m))))) ltac:(lia)). }
    destruct ob; simpl in Hb.
    + destruct (exec tenv oracle f step s1) as [[os s2]|] eqn:Es; [|discriminate].
      destruct os; try discriminate. eapply StepCase; eauto.
    + inversion H; subst; exists (S (S (S (S nb)))).
      rewrite (exec_for_head lc nb cond step body st vc kc Ec Z0).
      rewrite (ei_cons_stop (S nb) _ _ _ _ _ _ _ (exec_mono tenv oracle _ _ _ _ Hb (S nb) ltac:(lia))); auto.
    + destruct (exec tenv oracle f step s1) as [[os s2]|] eqn:Es; [|discriminate].
      destruct os; try discriminate. eapply StepCase; eauto.
    + inversion H; subst.
      pose proof (proj1 (no_goto_lc_exec lc f) _ _ _ _ Eb Ng) as Nl.
      assert (Ne : Z.eqb l lc = false) by (apply Z.eqb_neq; congruence).
      assert (FL : find_label l [([], SIf cond SSkip SBreak); ([], rw_cont lc body); ([lc], step)] = None)
        by (simpl; rewrite Ne; reflexivity).
      exists (S (S (S (S nb)))).
      rewrite (exec_for_head lc nb cond step body st vc kc Ec Z0).
      rewrite (ei_cons_stop (S nb) _ _ _ _ _ _ _ (exec_mono tenv oracle _ _ _ _ Hb (S nb) ltac:(lia))); [reflexivity|].
      right; right; right; exists l; auto.
    + inversion H; subst; exists (S (S (S (S nb)))).
      rewrite (exec_for_head lc nb cond step body st vc kc Ec Z0).
      rewrite (ei_cons_stop (S nb) _ _ _ _ _ _ _ (exec_mono tenv oracle _ _ _ _ Hb (S nb) ltac:(lia))); [reflexivity|].
      right; right; left; exists v; reflexivity.
Qed.

Theorem lower_dowhile_sound : forall lc fuel body cond st o st',
  no_label_s lc body = true -> ~ In lc (gotos_of body) ->
  exec_dowhile fuel body cond st = Some (o, st') ->
  exists n, exec tenv oracle n (lower_dowhile lc body cond) st = Some (o, st').
Proof.
  intros lc fuel; induction fuel as [|f IH]; intros body cond st o st' Fl Ng H; [discriminate|].
  simpl in H. destruct (exec tenv oracle f body st) as [[ob s1]|] eqn:Eb; [|discriminate].
  destruct (proj1 (rw_cont_sim lc f) _ _ _ _ Eb Fl) as [nb Hb].
  assert (CondCase : forall s1' o' nb' ob',
    (match peval tenv (st_mem s1') cond with
     | Some (vc, _) => if Z.eqb vc 0 then Some (ONormal, s1') else exec_dowhile f body cond s1'
     | None => None
     end) = Some (o', st') ->
    exec tenv oracle nb' (rw_cont lc body) st = Some (ob', s1') ->
    (ob' = ONormal \/ ob' = OGoto lc) ->
    exists n, exec tenv oracle n (lower_dowhile lc body cond) st = Some (o', st')).
  { intros s1' o' nb' ob' Hc Hb' Hob.
    destruct (peval tenv (st_mem s1') cond) as [[vc kc]|] eqn:Ec; [|discriminate].
    assert (Ebody : forall k, (nb' <= k)%nat ->
      exec_items tenv oracle (S k) [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)]
                                   [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)] st =
      exec_items tenv oracle k [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)]
                               [([lc], SIf cond SSkip SBreak)] s1').
    { intros k Hk.
      destruct Hob as [->| ->].
      - apply ei_cons_ok; exact (exec_mono tenv oracle _ _ _ _ Hb' k Hk).
      - assert (FL : find_label lc [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)] = Some [([lc], SIf cond SSkip SBreak)])
          by (simpl; rewrite Z.eqb_refl; reflexivity).
        eapply ei_cons_goto; [exact (exec_mono tenv oracle _ _ _ _ Hb' k Hk)|exact FL]. }
    destruct (Z.eqb vc 0) eqn:Z0.
    - inversion Hc; subst.
      set (m := (nb' + 4)%nat).
      exists (S (S (S (S (S m))))).
      set (L := lower_dowhile lc body cond).
      set (B := [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)]).
      replace (exec tenv oracle (S (S (S (S (S m))))) L st) with
        (match exec_items tenv oracle (S (S (S (S m)))) B B st with
         | Some (ONormal, s0) | Some (OContinue, s0) => exec tenv oracle (S (S (S (S m)))) L s0
         | Some (OBreak, s0) => Some (ONormal, s0)
         | r => r
         end) by (subst L B; reflexivity).
      unfold B; rewrite (Ebody (S (S (S m))) ltac:(lia)).
      assert (Eif : exec tenv oracle (S (S m)) (SIf cond SSkip SBreak) st' = Some (OBreak, st'))
        by (simpl; rewrite Ec, Z0; reflexivity).
      rewrite (ei_cons_stop (S (S m)) _ _ _ _ _ _ _ Eif); auto.
    - destruct (IH body cond s1' o' st' Fl Ng Hc) as [nl Hl].
      set (m := (nb' + nl + 4)%nat).
      exists (S (S (S (S (S m))))).
      set (L := lower_dowhile lc body cond).
      set (B := [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)]).
      replace (exec tenv oracle (S (S (S (S (S m))))) L st) with
        (match exec_items tenv oracle (S (S (S (S m)))) B B st with
         | Some (ONormal, s0) | Some (OContinue, s0) => exec tenv oracle (S (S (S (S m)))) L s0
         | Some (OBreak, s0) => Some (ONormal, s0)
         | r => r
         end) by (subst L B; reflexivity).
      unfold B; rewrite (Ebody (S (S (S m))) ltac:(lia)).
      assert (Eif : exec tenv oracle (S (S m)) (SIf cond SSkip SBreak) s1' = Some (ONormal, s1'))
        by (simpl; rewrite Ec, Z0; reflexivity).
      rewrite (ei_cons_ok (S (S m)) _ _ _ _ _ _ Eif).
      replace (exec_items tenv oracle (S (S m)) [([], rw_cont lc body); ([lc], SIf cond SSkip SBreak)] [] s1')
        with (Some (ONormal, s1')) by reflexivity.
      exact (exec_mono tenv oracle _ _ _ _ Hl (S (S (S (S m)))) ltac:(lia)). }
  destruct ob; simpl in Hb.
  - eapply CondCase; eauto.
  - inversion H; subst; exists (S (S nb)); unfold lower_dowhile; simpl; rewrite Hb; reflexivity.
  - eapply CondCase; eauto.
  - inversion H; subst.
    pose proof (proj1 (no_goto_lc_exec lc f) _ _ _ _ Eb Ng) as Nl.
    assert (Ne : Z.eqb l lc = false) by (apply Z.eqb_neq; congruence).
    exists (S (S nb)); unfold lower_dowhile; simpl; rewrite Hb; simpl; rewrite Ne; reflexivity.
  - inversion H; subst; exists (S (S nb)); unfold lower_dowhile; simpl; rewrite Hb; reflexivity.
Qed.

End SEM.
