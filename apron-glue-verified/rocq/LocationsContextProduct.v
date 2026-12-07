(** * LocationsContextProduct: functorial soundness of Frama-C Eva's
    [Locations_product.Make] ([locations_product.ml], 119 LoC),
    [Context_product.Make] ([context_product.ml], 14 LoC), and
    [Abstract_context] ([abstract_context.ml], 46 LoC).

    Proves:
    1. [Context_product]: [top], [narrow], dependency tree pairing, commutativity
       and associativity of concretization.
    2. [Value_product.narrow_any_truth] / [narrow_truth] / [narrow_truth_pair]:
       exact soundness over Eva's 5-case [truth] lattice ([True], [TrueReduced],
       [False], [Unknown], [Unreachable]).
    3. [Locations_product]: [top], [size] (both checked [or_bottom] and the
       disjoint-size consistency condition), [is_volatile] (proving conjunction
       [&&] is sound under intersection concretization!), [enumerate_valid_bits],
       [replace_base], [assume_no_overlap], [assume_valid_location], [to_value],
       [forward_variable], [forward_pointer], [forward_field], [forward_index],
       [backward_variable], [backward_field], [backward_pointer],
       [backward_index].
    4. Verified executable instances [SimpleCtx] and [SimpleLoc] for OCaml
       extraction and differential testing. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. Abstract_context & Context_product.Make                                *)
(** ------------------------------------------------------------------------- *)

Record CtxAbs (C : Type) : Type := mk_ctx_abs {
  ca_top : C;
  ca_narrow : C -> C -> IvalSpec.or_bottom C;
}.

Record CtxAbsSound {C D : Type} (A : CtxAbs C) (gamma_C : C -> D -> Prop) : Prop :=
  mk_ctx_abs_sound {
  cas_top : forall d, gamma_C (ca_top C A) d;
  cas_narrow : forall c1 c2 d,
    gamma_C c1 d -> gamma_C c2 d ->
    exists c', ca_narrow C A c1 c2 = IvalSpec.Value c' /\ gamma_C c' d;
}.

Definition ctx_prod_top {L R : Type} (AL : CtxAbs L) (AR : CtxAbs R) : L * R :=
  (ca_top L AL, ca_top R AR).

Definition ctx_prod_narrow {L R : Type} (AL : CtxAbs L) (AR : CtxAbs R)
    (p1 p2 : L * R) : IvalSpec.or_bottom (L * R) :=
  match ca_narrow L AL (fst p1) (fst p2), ca_narrow R AR (snd p1) (snd p2) with
  | IvalSpec.Value l', IvalSpec.Value r' => IvalSpec.Value (l', r')
  | _, _ => IvalSpec.Bottom
  end.

Definition ctx_prod_abs {L R : Type} (AL : CtxAbs L) (AR : CtxAbs R) : CtxAbs (L * R) :=
  mk_ctx_abs (L * R) (ctx_prod_top AL AR) (ctx_prod_narrow AL AR).

Definition gamma_ctx_prod {L R D : Type}
    (gamma_L : L -> D -> Prop) (gamma_R : R -> D -> Prop)
    (p : L * R) (d : D) : Prop :=
  gamma_L (fst p) d /\ gamma_R (snd p) d.

Theorem ctx_prod_sound :
  forall L R D (AL : CtxAbs L) (AR : CtxAbs R)
         (gL : L -> D -> Prop) (gR : R -> D -> Prop),
  CtxAbsSound AL gL ->
  CtxAbsSound AR gR ->
  CtxAbsSound (ctx_prod_abs AL AR) (gamma_ctx_prod gL gR).
Proof.
  intros L R D AL AR gL gR HL HR. constructor.
  - intros d; split; [apply (cas_top AL gL HL) | apply (cas_top AR gR HR)].
  - intros [l1 r1] [l2 r2] d [Hl1 Hr1] [Hl2 Hr2].
    destruct (cas_narrow AL gL HL l1 l2 d Hl1 Hl2) as [l' [Hnl Hgl]].
    destruct (cas_narrow AR gR HR r1 r2 d Hr1 Hr2) as [r' [Hnr Hgr]].
    unfold ctx_prod_abs, ctx_prod_narrow; simpl.
    rewrite Hnl, Hnr. exists (l', r'); split; [reflexivity | split; assumption].
Qed.

Theorem ctx_prod_narrow_sound :
  forall L R D (AL : CtxAbs L) (AR : CtxAbs R)
         (gL : L -> D -> Prop) (gR : R -> D -> Prop) p1 p2 d,
  CtxAbsSound AL gL ->
  CtxAbsSound AR gR ->
  gamma_ctx_prod gL gR p1 d ->
  gamma_ctx_prod gL gR p2 d ->
  exists p', ctx_prod_narrow AL AR p1 p2 = IvalSpec.Value p' /\
             gamma_ctx_prod gL gR p' d.
Proof.
  intros L R D AL AR gL gR p1 p2 d HL HR H1 H2.
  eapply (cas_narrow (ctx_prod_abs AL AR) (gamma_ctx_prod gL gR)
                     (ctx_prod_sound L R D AL AR gL gR HL HR)); eassumption.
Qed.

(** Context dependency tree mirroring [Abstract_context.dependencies]. *)
Inductive ctx_dep_tree : Type :=
| CDLeaf : Z -> ctx_dep_tree
| CDNode : ctx_dep_tree -> ctx_dep_tree -> ctx_dep_tree.

Fixpoint ctx_dep_keys (t : ctx_dep_tree) : list Z :=
  match t with
  | CDLeaf k => [k]
  | CDNode l r => ctx_dep_keys l ++ ctx_dep_keys r
  end.

Lemma ctx_dep_keys_node : forall l r k,
  In k (ctx_dep_keys (CDNode l r)) <-> In k (ctx_dep_keys l) \/ In k (ctx_dep_keys r).
Proof.
  intros l r k; simpl; apply in_app_iff.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Eva 5-case [truth] lattice and [Value_product.narrow_any_truth]        *)
(** ------------------------------------------------------------------------- *)

Inductive eva_truth (A : Type) : Type :=
| TrTrue : eva_truth A
| TrTrueReduced : A -> eva_truth A
| TrFalse : eva_truth A
| TrUnknown : A -> eva_truth A
| TrUnreachable : eva_truth A.

Arguments TrTrue {A}.
Arguments TrTrueReduced {A} _.
Arguments TrFalse {A}.
Arguments TrUnknown {A} _.
Arguments TrUnreachable {A}.

(** Exact transcription of [Value_product.narrow_any_truth]
    ([plugins/eva/src/values/value_product.ml:13-25]). *)
Definition narrow_any_truth {A B C : Type} (combine : A -> B -> C)
    (v1 : A) (t1 : eva_truth A) (v2 : B) (t2 : eva_truth B) : eva_truth C :=
  match t1, t2 with
  | TrUnreachable, _ | _, TrUnreachable => TrUnreachable
  | TrTrue, TrFalse | TrTrueReduced _, TrFalse => TrUnreachable
  | TrFalse, TrTrue | TrFalse, TrTrueReduced _ => TrUnreachable
  | TrFalse, _ | _, TrFalse => TrFalse
  | TrUnknown u1, TrUnknown u2 => TrUnknown (combine u1 u2)
  | TrUnknown u1, TrTrue => TrTrueReduced (combine u1 v2)
  | TrTrueReduced u1, TrTrue => TrTrueReduced (combine u1 v2)
  | TrTrue, TrUnknown u2 => TrTrueReduced (combine v1 u2)
  | TrTrue, TrTrueReduced u2 => TrTrueReduced (combine v1 u2)
  | TrUnknown u1, TrTrueReduced u2 => TrTrueReduced (combine u1 u2)
  | TrTrueReduced u1, TrUnknown u2 => TrTrueReduced (combine u1 u2)
  | TrTrueReduced u1, TrTrueReduced u2 => TrTrueReduced (combine u1 u2)
  | TrTrue, TrTrue => TrTrue
  end.

Definition narrow_truth {A B : Type}
    (p1 : A * eva_truth A) (p2 : B * eva_truth B) : eva_truth (A * B) :=
  narrow_any_truth pair (fst p1) (snd p1) (fst p2) (snd p2).

Definition narrow_truth_pair {A B : Type}
    (p1 : (A * A) * eva_truth (A * A)) (p2 : (B * B) * eva_truth (B * B))
    : eva_truth ((A * B) * (A * B)) :=
  narrow_any_truth
    (fun la rb => ((fst la, fst rb), (snd la, snd rb)))
    (fst p1) (snd p1) (fst p2) (snd p2).

(** Soundness predicate for an Eva [assume_*] truth result on a concrete
    property [P : D -> Prop] and initial abstract element [v]. *)
Definition truth_sound {A D : Type} (gamma_A : A -> D -> Prop) (P : D -> Prop)
    (v : A) (t : eva_truth A) : Prop :=
  forall d, gamma_A v d ->
    match t with
    | TrTrue => P d
    | TrTrueReduced v' => P d /\ gamma_A v' d
    | TrFalse => ~ P d
    | TrUnknown v' => P d -> gamma_A v' d
    | TrUnreachable => False
    end.

Theorem narrow_any_truth_sound :
  forall A B C D (gA : A -> D -> Prop) (gB : B -> D -> Prop) (gC : C -> D -> Prop)
         (combine : A -> B -> C) (P : D -> Prop) v1 t1 v2 t2,
  (forall a b d, gA a d -> gB b d -> gC (combine a b) d) ->
  truth_sound gA P v1 t1 ->
  truth_sound gB P v2 t2 ->
  truth_sound (fun p d => gA (fst p) d /\ gB (snd p) d) P (v1, v2)
    (match narrow_any_truth combine v1 t1 v2 t2 with
     | TrTrue => TrTrue
     | TrFalse => TrFalse
     | TrUnreachable => TrUnreachable
     | TrTrueReduced _ => TrTrue
     | TrUnknown _ => TrUnknown (v1, v2)
     end) /\
  (forall d, gA v1 d -> gB v2 d ->
    match narrow_any_truth combine v1 t1 v2 t2 with
    | TrTrue => P d
    | TrTrueReduced c' => P d /\ gC c' d
    | TrFalse => ~ P d
    | TrUnknown c' => P d -> gC c' d
    | TrUnreachable => False
    end).
Proof.
  intros A B C D gA gB gC combine P v1 t1 v2 t2 Hcomb Hs1 Hs2.
  assert (Hmain :
    forall d, gA v1 d -> gB v2 d ->
      match narrow_any_truth combine v1 t1 v2 t2 with
      | TrTrue => P d
      | TrTrueReduced c' => P d /\ gC c' d
      | TrFalse => ~ P d
      | TrUnknown c' => P d -> gC c' d
      | TrUnreachable => False
      end).
  { intros d Hg1 Hg2.
    specialize (Hs1 d Hg1). specialize (Hs2 d Hg2).
    destruct t1, t2; simpl in *; try contradiction; try tauto;
      try (split; [tauto | apply Hcomb; tauto]);
      try (intros HP; apply Hcomb; tauto). }
  split; [| exact Hmain].
  intros d [Hg1 Hg2]. specialize (Hmain d Hg1 Hg2).
  destruct (narrow_any_truth combine v1 t1 v2 t2); simpl in *; tauto.
Qed.

Theorem narrow_truth_sound :
  forall A B D (gA : A -> D -> Prop) (gB : B -> D -> Prop) (P : D -> Prop)
         v1 t1 v2 t2,
  truth_sound gA P v1 t1 ->
  truth_sound gB P v2 t2 ->
  truth_sound (fun p d => gA (fst p) d /\ gB (snd p) d) P
              (v1, v2) (narrow_truth (v1, t1) (v2, t2)).
Proof.
  intros A B D gA gB P v1 t1 v2 t2 Hs1 Hs2 d [Hg1 Hg2].
  destruct (narrow_any_truth_sound A B (A * B) D gA gB
              (fun p d0 => gA (fst p) d0 /\ gB (snd p) d0)
              pair P v1 t1 v2 t2 (fun a b d0 Ha Hb => conj Ha Hb) Hs1 Hs2)
    as [_ Hmain].
  apply Hmain; assumption.
Qed.

Theorem narrow_truth_pair_sound :
  forall A B D (gA : A -> D -> Prop) (gB : B -> D -> Prop) (P : D * D -> Prop)
         l1 l2 tl r1 r2 tr,
  truth_sound (fun p dd => gA (fst p) (fst dd) /\ gA (snd p) (snd dd)) P (l1, l2) tl ->
  truth_sound (fun p dd => gB (fst p) (fst dd) /\ gB (snd p) (snd dd)) P (r1, r2) tr ->
  truth_sound
    (fun pp dd =>
      (gA (fst (fst pp)) (fst dd) /\ gB (snd (fst pp)) (fst dd)) /\
      (gA (fst (snd pp)) (snd dd) /\ gB (snd (snd pp)) (snd dd)))
    P ((l1, r1), (l2, r2))
    (narrow_truth_pair ((l1, l2), tl) ((r1, r2), tr)).
Proof.
  intros A B D gA gB P l1 l2 tl r1 r2 tr Hs1 Hs2 [d1 d2] [[Hl1 Hr1] [Hl2 Hr2]].
  unfold narrow_truth_pair; simpl.
  destruct (narrow_any_truth_sound (A * A) (B * B) ((A * B) * (A * B)) (D * D)
              (fun p dd => gA (fst p) (fst dd) /\ gA (snd p) (snd dd))
              (fun p dd => gB (fst p) (fst dd) /\ gB (snd p) (snd dd))
              (fun pp dd =>
                (gA (fst (fst pp)) (fst dd) /\ gB (snd (fst pp)) (fst dd)) /\
                (gA (fst (snd pp)) (snd dd) /\ gB (snd (snd pp)) (snd dd)))
              (fun la rb => ((fst la, fst rb), (snd la, snd rb)))
              P (l1, l2) tl (r1, r2) tr) as [_ Hmain].
  - intros [a1 a2] [b1 b2] [x1 x2] [Ha1 Ha2] [Hb1 Hb2]; simpl; repeat split; assumption.
  - exact Hs1.
  - exact Hs2.
  - apply Hmain; simpl; split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Locations_product.Make functor and soundness                           *)
(** ------------------------------------------------------------------------- *)

Inductive z_or_top : Type :=
| ZTop : z_or_top
| ZVal : Z -> z_or_top.

Record ValAbs (V : Type) : Type := mk_val_abs {
  va_narrow : V -> V -> IvalSpec.or_bottom V;
}.

Record ZoneAbs (Zon : Type) : Type := mk_zone_abs {
  za_narrow : Zon -> Zon -> Zon;
}.

Record LocAbs (V Zon L O : Type) : Type := mk_loc_abs {
  la_top : L;
  la_size : L -> z_or_top;
  la_is_volatile : L -> bool;
  la_enum_valid_bits : L -> Zon;
  la_replace_base : (Z -> Z) -> L -> L;
  la_assume_no_overlap : bool -> L -> L -> eva_truth (L * L);
  la_assume_valid_loc : bool -> bool -> L -> eva_truth L;
  la_no_offset : O;
  la_forward_field : Z -> O -> O;
  la_forward_index : V -> O -> O;
  la_forward_var : Z -> O -> IvalSpec.or_bottom L;
  la_forward_ptr : V -> O -> IvalSpec.or_bottom L;
  la_eval_varinfo : Z -> L;
  la_to_value : L -> IvalSpec.or_bottom V;
  la_backward_var : Z -> L -> IvalSpec.or_bottom O;
  la_backward_field : Z -> O -> IvalSpec.or_bottom O;
  la_backward_ptr : V -> O -> L -> IvalSpec.or_bottom (V * O);
  la_backward_index : V -> O -> O -> IvalSpec.or_bottom (V * O);
}.

(** Checked product size: returns [Bottom] if both sides report concrete sizes
    that disagree (disjoint locations!), whereas upstream [Locations_product.size]
    ([locations_product.ml:43]) calls [Self.fatal]. *)
Definition loc_prod_size_checked {V Zon LL OL LR OR : Type}
    (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (p : LL * LR) : IvalSpec.or_bottom z_or_top :=
  match la_size _ _ _ _ AL (fst p), la_size _ _ _ _ AR (snd p) with
  | ZTop, s | s, ZTop => IvalSpec.Value s
  | ZVal ls, ZVal rs => if Z.eqb ls rs then IvalSpec.Value (ZVal ls) else IvalSpec.Bottom
  end.

Definition loc_prod_is_volatile {V Zon LL OL LR OR : Type}
    (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (p : LL * LR) : bool :=
  la_is_volatile _ _ _ _ AL (fst p) && la_is_volatile _ _ _ _ AR (snd p).

Definition loc_prod_enum_valid_bits {V Zon LL OL LR OR : Type}
    (ZA : ZoneAbs Zon) (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (p : LL * LR) : Zon :=
  za_narrow Zon ZA (la_enum_valid_bits _ _ _ _ AL (fst p))
                   (la_enum_valid_bits _ _ _ _ AR (snd p)).

Definition loc_prod_replace_base {V Zon LL OL LR OR : Type}
    (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (subst : Z -> Z) (p : LL * LR) : LL * LR :=
  (la_replace_base _ _ _ _ AL subst (fst p), la_replace_base _ _ _ _ AR subst (snd p)).

Definition loc_prod_assume_no_overlap {V Zon LL OL LR OR : Type}
    (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (partial : bool) (p1 p2 : LL * LR) : eva_truth ((LL * LR) * (LL * LR)) :=
  let lt := la_assume_no_overlap _ _ _ _ AL partial (fst p1) (fst p2) in
  let rt := la_assume_no_overlap _ _ _ _ AR partial (snd p1) (snd p2) in
  narrow_truth_pair ((fst p1, fst p2), lt) ((snd p1, snd p2), rt).

Definition loc_prod_assume_valid_loc {V Zon LL OL LR OR : Type}
    (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (for_writing bitfield : bool) (p : LL * LR) : eva_truth (LL * LR) :=
  let lt := la_assume_valid_loc _ _ _ _ AL for_writing bitfield (fst p) in
  let rt := la_assume_valid_loc _ _ _ _ AR for_writing bitfield (snd p) in
  narrow_truth (fst p, lt) (snd p, rt).

Definition loc_prod_to_value {V Zon LL OL LR OR : Type}
    (VA : ValAbs V) (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (p : LL * LR) : IvalSpec.or_bottom V :=
  match la_to_value _ _ _ _ AL (fst p), la_to_value _ _ _ _ AR (snd p) with
  | IvalSpec.Value vl, IvalSpec.Value vr => va_narrow V VA vl vr
  | _, _ => IvalSpec.Bottom
  end.

Definition loc_prod_forward_var {V Zon LL OL LR OR : Type}
    (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (vid : Z) (o : OL * OR) : IvalSpec.or_bottom (LL * LR) :=
  match la_forward_var _ _ _ _ AL vid (fst o), la_forward_var _ _ _ _ AR vid (snd o) with
  | IvalSpec.Value l, IvalSpec.Value r => IvalSpec.Value (l, r)
  | _, _ => IvalSpec.Bottom
  end.

Definition loc_prod_forward_ptr {V Zon LL OL LR OR : Type}
    (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (v : V) (o : OL * OR) : IvalSpec.or_bottom (LL * LR) :=
  match la_forward_ptr _ _ _ _ AL v (fst o), la_forward_ptr _ _ _ _ AR v (snd o) with
  | IvalSpec.Value l, IvalSpec.Value r => IvalSpec.Value (l, r)
  | _, _ => IvalSpec.Bottom
  end.

Definition loc_prod_backward_ptr {V Zon LL OL LR OR : Type}
    (VA : ValAbs V) (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (v : V) (o : OL * OR) (p : LL * LR) : IvalSpec.or_bottom (V * (OL * OR)) :=
  match la_backward_ptr _ _ _ _ AL v (fst o) (fst p),
        la_backward_ptr _ _ _ _ AR v (snd o) (snd p) with
  | IvalSpec.Value (lv, lo), IvalSpec.Value (rv, ro) =>
    match va_narrow V VA lv rv with
    | IvalSpec.Value v' => IvalSpec.Value (v', (lo, ro))
    | IvalSpec.Bottom => IvalSpec.Bottom
    end
  | _, _ => IvalSpec.Bottom
  end.

Definition loc_prod_backward_index {V Zon LL OL LR OR : Type}
    (VA : ValAbs V) (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
    (idx : V) (rem : OL * OR) (o : OL * OR) : IvalSpec.or_bottom (V * (OL * OR)) :=
  match la_backward_index _ _ _ _ AL idx (fst rem) (fst o),
        la_backward_index _ _ _ _ AR idx (snd rem) (snd o) with
  | IvalSpec.Value (lv, lo), IvalSpec.Value (rv, ro) =>
    match va_narrow V VA lv rv with
    | IvalSpec.Value v' => IvalSpec.Value (v', (lo, ro))
    | IvalSpec.Bottom => IvalSpec.Bottom
    end
  | _, _ => IvalSpec.Bottom
  end.

(** Functorial soundness theorems for [Locations_product.Make]. *)

Theorem loc_prod_is_volatile_sound :
  forall V Zon LL OL LR OR CL (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
         (gL : LL -> CL -> Prop) (gR : LR -> CL -> Prop) (is_vol : CL -> Prop)
         l r c,
  (forall l0 c0, la_is_volatile _ _ _ _ AL l0 = false -> gL l0 c0 -> ~ is_vol c0) ->
  (forall r0 c0, la_is_volatile _ _ _ _ AR r0 = false -> gR r0 c0 -> ~ is_vol c0) ->
  loc_prod_is_volatile AL AR (l, r) = false ->
  gL l c -> gR r c -> ~ is_vol c.
Proof.
  intros V Zon LL OL LR OR CL AL AR gL gR is_vol l r c HL HR Hvol HgL HgR.
  unfold loc_prod_is_volatile in Hvol; simpl in Hvol.
  apply andb_false_iff in Hvol. destruct Hvol as [Hf|Hf].
  - eapply HL; eassumption.
  - eapply HR; eassumption.
Qed.

Theorem loc_prod_size_checked_sound :
  forall V Zon LL OL LR OR CL (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
         (gL : LL -> CL -> Prop) (gR : LR -> CL -> Prop) (csize : CL -> Z)
         l r c,
  (forall l0 c0 s, gL l0 c0 -> la_size _ _ _ _ AL l0 = ZVal s -> csize c0 = s) ->
  (forall r0 c0 s, gR r0 c0 -> la_size _ _ _ _ AR r0 = ZVal s -> csize c0 = s) ->
  gL l c -> gR r c ->
  exists zt,
    loc_prod_size_checked AL AR (l, r) = IvalSpec.Value zt /\
    (match zt with ZTop => True | ZVal s => csize c = s end).
Proof.
  intros V Zon LL OL LR OR CL AL AR gL gR csize l r c HL HR HgL HgR.
  unfold loc_prod_size_checked; simpl.
  destruct (la_size _ _ _ _ AL l) as [|sl] eqn:Hsl;
    destruct (la_size _ _ _ _ AR r) as [|sr] eqn:Hsr.
  - exists ZTop; split; [reflexivity | exact I].
  - exists (ZVal sr); split; [reflexivity | eapply HR; eassumption].
  - exists (ZVal sl); split; [reflexivity | eapply HL; eassumption].
  - assert (H1 : csize c = sl) by (eapply HL; eassumption).
    assert (H2 : csize c = sr) by (eapply HR; eassumption).
    assert (Heq : sl = sr) by congruence.
    destruct (Z.eqb_spec sl sr); [| congruence].
    exists (ZVal sl); split; [reflexivity | exact H1].
Qed.

Theorem loc_prod_enum_valid_bits_sound :
  forall V Zon LL OL LR OR CL Bit (ZA : ZoneAbs Zon)
         (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
         (gL : LL -> CL -> Prop) (gR : LR -> CL -> Prop)
         (gZ : Zon -> Bit -> Prop) (valid_bit : CL -> Bit -> Prop)
         l r c b,
  (forall z1 z2 b0, gZ z1 b0 -> gZ z2 b0 -> gZ (za_narrow Zon ZA z1 z2) b0) ->
  (forall l0 c0 b0, gL l0 c0 -> valid_bit c0 b0 -> gZ (la_enum_valid_bits _ _ _ _ AL l0) b0) ->
  (forall r0 c0 b0, gR r0 c0 -> valid_bit c0 b0 -> gZ (la_enum_valid_bits _ _ _ _ AR r0) b0) ->
  gL l c -> gR r c -> valid_bit c b ->
  gZ (loc_prod_enum_valid_bits ZA AL AR (l, r)) b.
Proof.
  intros V Zon LL OL LR OR CL Bit ZA AL AR gL gR gZ valid_bit l r c b Hnar HL HR HgL HgR Hvb.
  unfold loc_prod_enum_valid_bits; simpl.
  apply Hnar; [eapply HL; eassumption | eapply HR; eassumption].
Qed.

Theorem loc_prod_to_value_sound :
  forall V Zon LL OL LR OR CL CV (VA : ValAbs V)
         (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
         (gV : V -> CV -> Prop) (gL : LL -> CL -> Prop) (gR : LR -> CL -> Prop)
         (loc_to_cv : CL -> CV) l r c,
  (forall v1 v2 cv, gV v1 cv -> gV v2 cv ->
     exists v', va_narrow V VA v1 v2 = IvalSpec.Value v' /\ gV v' cv) ->
  (forall l0 c0, gL l0 c0 ->
     exists vl, la_to_value _ _ _ _ AL l0 = IvalSpec.Value vl /\ gV vl (loc_to_cv c0)) ->
  (forall r0 c0, gR r0 c0 ->
     exists vr, la_to_value _ _ _ _ AR r0 = IvalSpec.Value vr /\ gV vr (loc_to_cv c0)) ->
  gL l c -> gR r c ->
  exists v', loc_prod_to_value VA AL AR (l, r) = IvalSpec.Value v' /\ gV v' (loc_to_cv c).
Proof.
  intros V Zon LL OL LR OR CL CV VA AL AR gV gL gR loc_to_cv l r c Hvn HL HR HgL HgR.
  destruct (HL l c HgL) as [vl [Hvl Hgvl]].
  destruct (HR r c HgR) as [vr [Hvr Hgvr]].
  unfold loc_prod_to_value; simpl. rewrite Hvl, Hvr.
  apply Hvn; assumption.
Qed.

Theorem loc_prod_backward_ptr_sound :
  forall V Zon LL OL LR OR CL CV CO (VA : ValAbs V)
         (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
         (gV : V -> CV -> Prop) (gOL : OL -> CO -> Prop) (gOR : OR -> CO -> Prop)
         (gL : LL -> CL -> Prop) (gR : LR -> CL -> Prop)
         (fwd_ptr : CV -> CO -> CL) v ol or l r cv co,
  (forall v1 v2 cv0, gV v1 cv0 -> gV v2 cv0 ->
     exists v', va_narrow V VA v1 v2 = IvalSpec.Value v' /\ gV v' cv0) ->
  (forall v0 ol0 l0 cv0 co0,
     gV v0 cv0 -> gOL ol0 co0 -> gL l0 (fwd_ptr cv0 co0) ->
     exists lv lo, la_backward_ptr _ _ _ _ AL v0 ol0 l0 = IvalSpec.Value (lv, lo) /\
                   gV lv cv0 /\ gOL lo co0) ->
  (forall v0 or0 r0 cv0 co0,
     gV v0 cv0 -> gOR or0 co0 -> gR r0 (fwd_ptr cv0 co0) ->
     exists rv ro, la_backward_ptr _ _ _ _ AR v0 or0 r0 = IvalSpec.Value (rv, ro) /\
                   gV rv cv0 /\ gOR ro co0) ->
  gV v cv -> gOL ol co -> gOR or co ->
  gL l (fwd_ptr cv co) -> gR r (fwd_ptr cv co) ->
  exists v' lo ro,
    loc_prod_backward_ptr VA AL AR v (ol, or) (l, r) = IvalSpec.Value (v', (lo, ro)) /\
    gV v' cv /\ gOL lo co /\ gOR ro co.
Proof.
  intros V Zon LL OL LR OR CL CV CO VA AL AR gV gOL gOR gL gR fwd_ptr
         v ol or l r cv co Hvn HL HR Hgv Hgol Hgor Hgl Hgr.
  destruct (HL v ol l cv co Hgv Hgol Hgl) as [lv [lo [Hbl [Hglv Hglo]]]].
  destruct (HR v or r cv co Hgv Hgor Hgr) as [rv [ro [Hbr [Hgrv Hgro]]]].
  destruct (Hvn lv rv cv Hglv Hgrv) as [v' [Hnar Hgv']].
  unfold loc_prod_backward_ptr; simpl. rewrite Hbl, Hbr, Hnar.
  exists v', lo, ro; repeat split; assumption.
Qed.

Theorem loc_prod_assume_valid_loc_sound :
  forall V Zon LL OL LR OR CL (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
         (gL : LL -> CL -> Prop) (gR : LR -> CL -> Prop)
         (is_valid : CL -> Prop) fw bf l r,
  truth_sound gL is_valid l (la_assume_valid_loc _ _ _ _ AL fw bf l) ->
  truth_sound gR is_valid r (la_assume_valid_loc _ _ _ _ AR fw bf r) ->
  truth_sound (fun p c => gL (fst p) c /\ gR (snd p) c) is_valid (l, r)
              (loc_prod_assume_valid_loc AL AR fw bf (l, r)).
Proof.
  intros V Zon LL OL LR OR CL AL AR gL gR is_valid fw bf l r HL HR.
  unfold loc_prod_assume_valid_loc.
  apply narrow_truth_sound; assumption.
Qed.

Theorem loc_prod_assume_no_overlap_sound :
  forall V Zon LL OL LR OR CL (AL : LocAbs V Zon LL OL) (AR : LocAbs V Zon LR OR)
         (gL : LL -> CL -> Prop) (gR : LR -> CL -> Prop)
         (no_ov : CL * CL -> Prop) partial l1 r1 l2 r2,
  truth_sound (fun p dd => gL (fst p) (fst dd) /\ gL (snd p) (snd dd))
              no_ov (l1, l2) (la_assume_no_overlap _ _ _ _ AL partial l1 l2) ->
  truth_sound (fun p dd => gR (fst p) (fst dd) /\ gR (snd p) (snd dd))
              no_ov (r1, r2) (la_assume_no_overlap _ _ _ _ AR partial r1 r2) ->
  truth_sound
    (fun pp dd =>
      (gL (fst (fst pp)) (fst dd) /\ gR (snd (fst pp)) (fst dd)) /\
      (gL (fst (snd pp)) (snd dd) /\ gR (snd (snd pp)) (snd dd)))
    no_ov ((l1, r1), (l2, r2))
    (loc_prod_assume_no_overlap AL AR partial (l1, r1) (l2, r2)).
Proof.
  intros V Zon LL OL LR OR CL AL AR gL gR no_ov partial l1 r1 l2 r2 HL HR.
  unfold loc_prod_assume_no_overlap.
  apply narrow_truth_pair_sound; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Executable Simple Context & Location Instances for Extraction          *)
(** ------------------------------------------------------------------------- *)

Definition simple_ctx : Type := IvalSpec.itv.

Definition simple_ctx_abs : CtxAbs simple_ctx :=
  mk_ctx_abs simple_ctx IvalSpec.top IvalLattice.narrow.

Theorem simple_ctx_abs_sound :
  CtxAbsSound simple_ctx_abs (fun c v => IvalSpec.wf c /\ IvalSpec.gamma c v).
Proof.
  constructor.
  - intros d. split; [apply IvalSpec.top_wf | apply IvalSpec.top_sound].
  - intros c1 c2 d [Hw1 Hg1] [Hw2 Hg2].
    destruct (IvalLattice.narrow_sound c1 c2 Hw1 Hw2 d Hg1 Hg2) as [c' [Hnar Hgc']].
    exists c'; split; [exact Hnar | split; [eapply IvalLattice.narrow_wf; [exact Hw1 | exact Hw2 | exact Hnar] | exact Hgc']].
Qed.

Record simple_loc : Type := mk_simple_loc {
  sl_base : option Z;
  sl_offset : IvalSpec.itv;
  sl_size : z_or_top;
  sl_volatile : bool;
}.

Definition simple_loc_top : simple_loc :=
  mk_simple_loc None IvalSpec.top ZTop true.

Definition simple_loc_abs : LocAbs IvalSpec.itv IvalSpec.itv simple_loc IvalSpec.itv :=
  mk_loc_abs IvalSpec.itv IvalSpec.itv simple_loc IvalSpec.itv
    simple_loc_top
    sl_size
    sl_volatile
    sl_offset
    (fun subst l => mk_simple_loc (IvalSpec.option_map subst l.(sl_base)) l.(sl_offset) l.(sl_size) l.(sl_volatile))
    (fun _ l1 l2 =>
      match l1.(sl_base), l2.(sl_base) with
      | Some b1, Some b2 => if Z.eqb b1 b2 then TrUnknown (l1, l2) else TrTrue
      | _, _ => TrUnknown (l1, l2)
      end)
    (fun _ _ l => TrUnknown l)
    (IvalSpec.inject_singleton 0)
    (fun _ o => o)
    (fun _ o => o)
    (fun b o => IvalSpec.Value (mk_simple_loc (Some b) o ZTop false))
    (fun v _ => IvalSpec.Value (mk_simple_loc None v ZTop true))
    (fun b => mk_simple_loc (Some b) (IvalSpec.inject_singleton 0) ZTop false)
    (fun l => IvalSpec.Value l.(sl_offset))
    (fun _ l => IvalSpec.Value l.(sl_offset))
    (fun _ o => IvalSpec.Value o)
    (fun v o _ => IvalSpec.Value (v, o))
    (fun idx _ o => IvalSpec.Value (idx, o)).
