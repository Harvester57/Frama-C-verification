(** * CtApi: flat extractable operations of CilTransform_core

    Every [api_*] value is extracted to
    [extracted/cil_transform_core_rocq.ml]; [api_*_upstream] values are
    the faithful models of Frama-C 35.0~~dev used by the differential
    harness ([../diff/]), the others are the verified models.
    Environments are association lists (temporaries allocated by
    [api_tmp] always decode directly to their own [ikind]; unknown user
    variables default to [int] and value [0]); external calls return the
    [n]-th value of an oracle list.

    Wrapper soundness theorems ([api_tmp_inj], [tenv_of_api_tmp],
    [api_lower_sound], [api_lower_postinc_sound], [api_labelled_spec])
    connect the extracted API directly to the verified passes.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes CtLang CtLower CtUnroll CtUnrollAnnot CtSwitch CtInline
  CtSpecialFloat CtOneret CtMerge.
Import ListNotations.
Open Scope Z_scope.

Definition kind_code (k : ikind) : Z :=
  match k with
  | KBool => 0 | KChar => 1 | KUChar => 2 | KShort => 3 | KUShort => 4
  | KInt => 5 | KUInt => 6 | KLong => 7 | KULong => 8
  | KBits sg w =>
      if 0 <=? w then 100 + 4 * w + (if sg then 1 else 0)
      else 100 + 4 * (- w) + 2 + (if sg then 1 else 0)
  end.

Definition decode_kind_code (c : Z) : option ikind :=
  if c =? 0 then Some KBool
  else if c =? 1 then Some KChar
  else if c =? 2 then Some KUChar
  else if c =? 3 then Some KShort
  else if c =? 4 then Some KUShort
  else if c =? 5 then Some KInt
  else if c =? 6 then Some KUInt
  else if c =? 7 then Some KLong
  else if c =? 8 then Some KULong
  else if 100 <=? c then
    let d := c - 100 in
    let q := d / 4 in
    let r := d mod 4 in
    if r =? 0 then Some (KBits false q)
    else if r =? 1 then Some (KBits true q)
    else if r =? 2 then Some (KBits false (- q))
    else Some (KBits true (- q))
  else None.

(** Temporaries of kind [k] ([__tmp] of [cabs2cil.ml]). *)
Definition api_tmp (k : ikind) : ident := 1000000 + kind_code k.

Definition decode_tmp (y : ident) : option ikind :=
  if 1000000 <=? y then decode_kind_code (y - 1000000) else None.

Definition tenv_of (l : list (ident * ikind)) (y : ident) : ikind :=
  match decode_tmp y with
  | Some k => k
  | None => match find (fun p => Z.eqb (fst p) y) l with Some (_, k) => k | None => KInt end
  end.

Definition mem_of (l : list (ident * Z)) : ident -> Z -> Z :=
  fun y o => if Z.eqb o 0 then match find (fun p => Z.eqb (fst p) y) l with Some (_, v) => v | None => 0 end else 0.

Definition oracle_of (orc : list Z) : ident -> nat -> list Z -> Z := fun _ n _ => nth n orc 0.

Definition observe (st : state) (obs : list ident) : list Z := map (fun y => st_mem st y 0) obs.

(** ** CtTypes *)
Definition api_conv (k : ikind) (z : Z) : Z := conv k z.
Definition api_uac (k1 k2 : ikind) : ikind := uac k1 k2.
Definition api_binop_eval (o : binop) (k1 : ikind) (a : Z) (k2 : ikind) (b : Z) : option (Z * ikind) :=
  binop_eval o k1 a k2 b.

(** ** CtLang *)
Definition api_run (tenvl : list (ident * ikind)) (orc : list Z) (fuel : nat) (s : stmt)
  (init : list (ident * Z)) (obs : list ident) : option (outcome * list Z * list (ident * list Z)) :=
  match exec (tenv_of tenvl) (oracle_of orc) fuel s (mkState (mem_of init) []) with
  | Some (o, st) => Some (o, observe st obs, st_trace st)
  | None => None
  end.

(** ** CtLower *)
Definition api_asg_src (tenvl : list (ident * ikind)) (orc : list Z) (x : ident) (r : rhs)
  (init : list (ident * Z)) (obs : list ident) : option (list Z * list (ident * list Z)) :=
  match asg_src (tenv_of tenvl) (oracle_of orc) x r (mkState (mem_of init) []) with
  | Some st => Some (observe st obs, st_trace st)
  | None => None
  end.

Definition api_lower (tenvl : list (ident * ikind)) (x : ident) (r : rhs) : stmt :=
  low (tenv_of tenvl) api_tmp x [] r.
Definition api_lower_upstream (tenvl : list (ident * ikind)) (x : ident) (r : rhs) : stmt :=
  low_up (tenv_of tenvl) api_tmp x [] r.
Definition api_collapse (lv f : ikind) : bool := collapse_ok lv f.
Definition api_collapse_upstream (lv f : ikind) : bool := collapse_up lv f.

Definition api_asgop_src (tenvl : list (ident * ikind)) (o : binop) (x : ident) (e : pexpr)
  (init : list (ident * Z)) (obs : list ident) : option (list Z) :=
  match asgop_src (tenv_of tenvl) o x e (mkState (mem_of init) []) with
  | Some st => Some (observe st obs)
  | None => None
  end.
Definition api_lower_asgop (o : binop) (x : ident) (e : pexpr) : stmt := low_asgop o x e.

Definition api_postinc_src (tenvl : list (ident * ikind)) (y x : ident) (d : Z)
  (init : list (ident * Z)) (obs : list ident) : option (list Z) :=
  match postinc_src (tenv_of tenvl) y x d (mkState (mem_of init) []) with
  | Some st => Some (observe st obs)
  | None => None
  end.
Definition api_lower_postinc (tenvl : list (ident * ikind)) (y x : ident) (d : Z) : stmt :=
  low_postinc (tenv_of tenvl) api_tmp y x d.

(** ** CtUnroll / CtUnrollAnnot *)
Definition api_unroll (k : nat) (lb lc : label) (body : list item) : stmt := unroll k lb lc body.

Definition api_entry (trace : nat -> Z) (n k : nat) : Z := entry_fixed trace n k.
Definition api_entry_upstream (trace : nat -> Z) (n k : nat) : Z := entry_upstream trace n k.
Definition api_inv_obligations (i : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  inv_obligations_fixed i trace n len.
Definition api_inv_obligations_upstream (i : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  inv_obligations_upstream i trace n len.
Definition api_copy_name (scope : list name) (base k : Z) : name := copy_name_fixed scope base k.
Definition api_copy_name_upstream (scope : list name) (base k : Z) : name := copy_name_upstream scope base k.

Definition api_retarget (s : lab_state) (lid bid : Z) (copies : list Z) : lab_state :=
  retarget_fixed s lid bid copies.
Definition api_retarget_upstream (s : lab_state) (lid bid : Z) (copies : list Z) : lab_state :=
  retarget_upstream s lid bid copies.
Definition api_labelled (s : lab_state) : bool :=
  forallb (fun t => match labels_of_id s t with [] => false | _ => true end) (ls_gotos s).

(** ** CtSwitch *)
Definition api_dispatch (items : list (list slabel)) (v : Z) : option nat := dispatch_fixed items v.
Definition api_dispatch_upstream (items : list (list slabel)) (v : Z) : option nat := dispatch_upstream items v.

(** ** CtInline *)
Definition api_eval_pred (e : lenv) (p : apred) : bool := eval_p e p.
Definition api_inline_pred (l : Z) (p : apred) : apred := inline_fixed l p.
Definition api_inline_pred_upstream (l : Z) (p : apred) : apred := inline_upstream l p.
Definition api_inline_requires (l : Z) (reqs : list apred) : list apred := inline_req_fixed l reqs.
Definition api_inline_requires_upstream (l : Z) (reqs : list apred) : list apred := inline_req_upstream l reqs.

(** ** CtSpecialFloat *)
Definition api_sf (c : ctr) : ctr := sf_fixed c.
Definition api_sf_upstream (c : ctr) : ctr := sf_upstream c.
Definition api_sf_pre (c : ctr) (x : Z) : bool := pre c x.
Definition api_sf_allowed (c : ctr) (x : Z) (y : ident) : bool := allowed c x y.
Definition api_sf_no_special (c : ctr) (x : Z) : bool := no_special c x.

(** ** CtOneret *)
Definition api_oneret (r lret : Z) (s : stmt) : stmt := oneret_body r lret s.

(** ** CtMerge *)
Definition api_resolve_sep (p : list tu) (i : nat) (x : Z) : option Z := resolve_sep p i x.
Definition api_merge (p : list tu) : list (mname * option Z) := merge p.
Definition api_rename_ref (p : list tu) (i : nat) (x : Z) : mname := rename_ref p i x.
Definition api_lookup (m : list (mname * option Z)) (n : mname) : option Z := lookup m n.
Definition api_keep_closure (fuel : nat) (g : graph) (roots : list Z) : option (list Z) := keep_closure fuel g roots.

(** ** Wrapper soundness theorems *)

Lemma kind_code_nonneg : forall k, 0 <= kind_code k.
Proof.
  destruct k as [| | | | | | | | |sg w]; unfold kind_code; try lia.
  destruct (Z.leb_spec 0 w); destruct sg; lia.
Qed.

Lemma decode_kind_code_ok : forall k, decode_kind_code (kind_code k) = Some k.
Proof.
  destruct k as [| | | | | | | | |sg w]; try reflexivity.
  unfold kind_code, decode_kind_code.
  destruct (Z.leb_spec 0 w) as [Hw|Hw]; destruct sg;
  match goal with |- context [if ?c =? 0 then _ else _] =>
    assert (Hc : 100 <= c) by lia;
    replace (c =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 1) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 2) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 3) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 4) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 5) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 6) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 7) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (c =? 8) with false by (symmetry; apply Z.eqb_neq; lia);
    replace (100 <=? c) with true by (symmetry; apply Z.leb_le; lia)
  end.
  - replace (100 + 4 * w + 1 - 100) with (1 + w * 4) by lia.
    rewrite Z.div_add, Z.mod_add by lia; reflexivity.
  - replace (100 + 4 * w + 0 - 100) with (0 + w * 4) by lia.
    rewrite Z.div_add, Z.mod_add by lia; reflexivity.
  - replace (100 + 4 * - w + 2 + 1 - 100) with (3 + (- w) * 4) by lia.
    rewrite Z.div_add, Z.mod_add by lia; simpl; f_equal; f_equal; lia.
  - replace (100 + 4 * - w + 2 + 0 - 100) with (2 + (- w) * 4) by lia.
    rewrite Z.div_add, Z.mod_add by lia; simpl; f_equal; f_equal; lia.
Qed.

Lemma decode_api_tmp : forall k, decode_tmp (api_tmp k) = Some k.
Proof.
  intro k; unfold decode_tmp, api_tmp.
  pose proof (kind_code_nonneg k) as H.
  destruct (Z.leb_spec 1000000 (1000000 + kind_code k)); [|lia].
  replace (1000000 + kind_code k - 1000000) with (kind_code k) by lia.
  apply decode_kind_code_ok.
Qed.

Theorem api_tmp_inj : forall k1 k2, api_tmp k1 = api_tmp k2 -> k1 = k2.
Proof.
  intros k1 k2 E; pose proof (f_equal decode_tmp E) as H; rewrite !decode_api_tmp in H; congruence.
Qed.

Theorem tenv_of_api_tmp : forall l k, tenv_of l (api_tmp k) = k.
Proof. intros l k; unfold tenv_of; rewrite decode_api_tmp; reflexivity. Qed.

Lemma user_id_not_tmp : forall y, y < 1000000 -> ~ is_tmp api_tmp y.
Proof. intros y Hy [k E]; unfold api_tmp in E; pose proof (kind_code_nonneg k); lia. Qed.

Theorem api_lower_sound : forall tenvl orc x r init obs vals tr,
  x < 1000000 -> (forall y, In y obs -> y < 1000000) ->
  calls_wt (tenv_of tenvl) (oracle_of orc) api_tmp r ->
  api_asg_src tenvl orc x r init obs = Some (vals, tr) ->
  exists n, api_run tenvl orc n (api_lower tenvl x r) init obs = Some (ONormal, vals, tr).
Proof.
  intros tenvl orc x r init obs vals tr Hx Hobs Hwt Hsrc.
  unfold api_asg_src in Hsrc.
  destruct (asg_src (tenv_of tenvl) (oracle_of orc) x r (mkState (mem_of init) [])) as [st'|] eqn:Ea; [|discriminate].
  inversion Hsrc; subst; clear Hsrc.
  destruct (asg_sound (tenv_of tenvl) (oracle_of orc) api_tmp r x _ st' (user_id_not_tmp x Hx) Hwt Ea)
    as (n & st'' & Hexec & Htr & Hmem).
  exists n; unfold api_run, api_lower; rewrite Hexec, Htr.
  f_equal; f_equal; f_equal.
  unfold observe; apply map_ext_in; intros y Iy; apply Hmem, user_id_not_tmp, Hobs, Iy.
Qed.

Theorem api_lower_postinc_sound : forall tenvl orc y x d init obs vals,
  x < 1000000 -> y < 1000000 -> y <> x -> (forall z, In z obs -> z < 1000000) ->
  in_range KInt d = true -> in_range (tenv_of tenvl x) (mem_of init x 0) = true ->
  api_postinc_src tenvl y x d init obs = Some vals ->
  api_run tenvl orc 5 (api_lower_postinc tenvl y x d) init obs = Some (ONormal, vals, []).
Proof.
  intros tenvl orc y x d init obs vals Hx Hy D Hobs Rd Rx Hsrc.
  unfold api_postinc_src in Hsrc.
  destruct (postinc_src (tenv_of tenvl) y x d (mkState (mem_of init) [])) as [st'|] eqn:Ep; [|discriminate].
  inversion Hsrc; subst; clear Hsrc.
  destruct (postinc_sound (tenv_of tenvl) (oracle_of orc) api_tmp y x d (mkState (mem_of init) []) st'
              (tenv_of_api_tmp tenvl (tenv_of tenvl x)) (user_id_not_tmp x Hx) (user_id_not_tmp y Hy) D Rd Rx Ep)
    as (st'' & Hexec & Htr & Hmem).
  unfold api_run, api_lower_postinc; rewrite Hexec, Htr.
  assert (Htr0 : st_trace st' = []).
  { unfold postinc_src in Ep; simpl in Ep; destruct (binop_eval OAdd (tenv_of tenvl x) (mem_of init x 0) KInt d) as [[r rk]|];
      inversion Ep; reflexivity. }
  rewrite Htr0; f_equal; f_equal; f_equal.
  unfold observe; apply map_ext_in; intros z Iz; apply Hmem, user_id_not_tmp, Hobs, Iz.
Qed.

Theorem api_labelled_spec : forall s, api_labelled s = true <-> labelled s.
Proof.
  intro s; unfold api_labelled, labelled; rewrite forallb_forall; split; intros H t I;
    specialize (H t I); destruct (labels_of_id s t); congruence || auto.
Qed.
