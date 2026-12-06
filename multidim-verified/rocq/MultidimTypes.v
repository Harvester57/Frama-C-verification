From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice.
From CvalueVerified Require CvalTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Frozen core types and concretization of Multidim_core (Phase 0).          *)
(** Mirrors Frama-C 34.0~beta [src/plugins/eva/domains/multidim/]:            *)
(** [abstract_memory.ml] (bits), [segmentation.ml] (bounds),                  *)
(** [typed_memory.ml] (the recursive memory tree) and [abstract_offset.ml]    *)
(** (offsets).                                                                *)
(**                                                                           *)
(** This file holds the definitions shared by every other file, and the few   *)
(** lemmas that all of them need (bits, scalar values, [raw_sound]).          *)
(** All constructors are non-dependent, so that extraction yields no          *)
(** [Obj.magic] and no [assert false].                                        *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Identifiers                                                            *)
(** ------------------------------------------------------------------------- *)

(** A variable occurring in a segmentation bound ([Cil_types.varinfo]). *)
Definition var_id : Type := Z.
(** A field ([Cil_types.fieldinfo]); identifiers are unique across composites. *)
Definition field_id : Type := Z.
(** A struct or union ([Cil_types.compinfo], its [ckey]). *)
Definition comp_id : Type := Z.
(** Bases are the bases of [CvalueVerified]. *)
Definition base_id : Type := CvalTypes.base_id.

(** ------------------------------------------------------------------------- *)
(** 2. Imprecise bits ([Abstract_memory.Bit])                                 *)
(** ------------------------------------------------------------------------- *)

Inductive init : Type :=
| SurelyInit
| MaybeUninit.

Definition init_eqb (i1 i2 : init) : bool :=
  match i1, i2 with
  | SurelyInit, SurelyInit | MaybeUninit, MaybeUninit => true
  | _, _ => false
  end.

Definition init_is_included (i1 i2 : init) : bool :=
  match i1, i2 with
  | MaybeUninit, SurelyInit => false
  | _, _ => true
  end.

Definition init_join (i1 i2 : init) : init :=
  match i1, i2 with
  | SurelyInit, SurelyInit => SurelyInit
  | _, _ => MaybeUninit
  end.

Definition init_meet (i1 i2 : init) : init :=
  match i1, i2 with
  | MaybeUninit, MaybeUninit => MaybeUninit
  | _, _ => SurelyInit
  end.

(** [Base.SetLattice]: a finite set of bases, or all of them. *)
Inductive bases : Type :=
| BasesTop
| BasesSet (l : list base_id).

Fixpoint zmem (b : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | x :: q => Z.eqb x b || zmem b q
  end.

Definition bases_empty : bases := BasesSet [].

Definition bases_is_empty (bs : bases) : bool :=
  match bs with
  | BasesSet [] => true
  | _ => false
  end.

Definition bases_mem (b : base_id) (bs : bases) : bool :=
  match bs with
  | BasesTop => true
  | BasesSet l => zmem b l
  end.

Definition bases_is_included (bs1 bs2 : bases) : bool :=
  match bs1, bs2 with
  | _, BasesTop => true
  | BasesTop, BasesSet _ => false
  | BasesSet l1, BasesSet l2 => forallb (fun b => zmem b l2) l1
  end.

Definition bases_join (bs1 bs2 : bases) : bases :=
  match bs1, bs2 with
  | BasesSet l1, BasesSet l2 => BasesSet (l1 ++ filter (fun b => negb (zmem b l1)) l2)
  | _, _ => BasesTop
  end.

Definition bases_eqb (bs1 bs2 : bases) : bool :=
  bases_is_included bs1 bs2 && bases_is_included bs2 bs1.

Inductive bit : Type :=
| BUninit
| BZero (i : init)
| BAny (bs : bases) (i : init).

Definition bit_uninit : bit := BUninit.
Definition bit_zero : bit := BZero SurelyInit.
Definition bit_numerical : bit := BAny bases_empty SurelyInit.
Definition bit_top : bit := BAny BasesTop MaybeUninit.

Definition bit_is_any (b : bit) : bool :=
  match b with
  | BAny _ _ => true
  | _ => false
  end.

Definition bit_init (b : bit) : init :=
  match b with
  | BUninit => MaybeUninit
  | BZero i => i
  | BAny _ i => i
  end.

Definition bit_is_included (d1 d2 : bit) : bool :=
  init_is_included (bit_init d1) (bit_init d2) &&
  match d1, d2 with
  | BUninit, _ => true
  | _, BUninit => false
  | BZero _, _ => true
  | _, BZero _ => false
  | BAny s1 _, BAny s2 _ => bases_is_included s1 s2
  end.

Definition bit_join (d1 d2 : bit) : bit :=
  match d1, d2 with
  | BUninit, BUninit => BUninit
  | BZero i1, BZero i2 => BZero (init_join i1 i2)
  | BAny s1 i1, BAny s2 i2 => BAny (bases_join s1 s2) (init_join i1 i2)
  | BZero _, BUninit | BUninit, BZero _ => BZero MaybeUninit
  | BAny s i, (BZero _ | BUninit) => BAny s (init_join i (bit_init d2))
  | (BZero _ | BUninit), BAny s i => BAny s (init_join i (bit_init d1))
  end.

Definition bit_eqb (d1 d2 : bit) : bool :=
  match d1, d2 with
  | BUninit, BUninit => true
  | BZero i1, BZero i2 => init_eqb i1 i2
  | BAny s1 i1, BAny s2 i2 => bases_eqb s1 s2 && init_eqb i1 i2
  | _, _ => false
  end.

(** ------------------------------------------------------------------------- *)
(** 3. Concrete scalars and the concretization of bits                        *)
(** ------------------------------------------------------------------------- *)

(** The content of one scalar cell: uninitialized, an integer, or an address
    (a base and an offset).  Floats and the reinterpretation of a cell at
    another scalar type are outside the model. *)
Inductive cval : Type :=
| CUninit
| CInt (z : Z)
| CPtr (b : base_id) (o : Z).

Definition gamma_bit (b : bit) (c : cval) : Prop :=
  match c with
  | CUninit => bit_init b = MaybeUninit
  | CInt z =>
    match b with
    | BUninit => False
    | BZero _ => z = 0
    | BAny _ _ => True
    end
  | CPtr p _ =>
    match b with
    | BAny bs _ => bases_mem p bs = true
    | _ => False
    end
  end.

Lemma zmem_app : forall b l1 l2, zmem b (l1 ++ l2) = zmem b l1 || zmem b l2.
Proof.
  induction l1 as [|x q IH]; intros l2; simpl; [reflexivity |].
  rewrite IH, orb_assoc. reflexivity.
Qed.

Lemma zmem_filter_not : forall b l1 l2,
  zmem b (filter (fun x => negb (zmem x l1)) l2) = zmem b l2 && negb (zmem b l1).
Proof.
  induction l2 as [|x q IH]; simpl; [reflexivity |].
  destruct (zmem x l1) eqn:Hx; simpl.
  - rewrite IH. destruct (Z.eqb x b) eqn:Hxb; simpl; [| reflexivity].
    apply Z.eqb_eq in Hxb; subst x. rewrite Hx. simpl. apply andb_false_r.
  - rewrite IH. destruct (Z.eqb x b) eqn:Hxb; simpl; [| reflexivity].
    apply Z.eqb_eq in Hxb; subst x. rewrite Hx. reflexivity.
Qed.

Lemma bases_join_mem : forall b s1 s2,
  bases_mem b (bases_join s1 s2) = bases_mem b s1 || bases_mem b s2.
Proof.
  intros b [|l1] [|l2]; simpl; try reflexivity.
  - symmetry; apply orb_true_r.
  - rewrite zmem_app, zmem_filter_not.
    destruct (zmem b l1), (zmem b l2); reflexivity.
Qed.

Lemma zmem_forallb : forall b l1 l2,
  forallb (fun x => zmem x l2) l1 = true -> zmem b l1 = true -> zmem b l2 = true.
Proof.
  induction l1 as [|x q IH]; simpl; intros l2 Hall Hb; [discriminate |].
  apply andb_true_iff in Hall. destruct Hall as [Hx Hq].
  apply orb_true_iff in Hb. destruct Hb as [Hb | Hb].
  - apply Z.eqb_eq in Hb; subst x. exact Hx.
  - apply IH; assumption.
Qed.

Lemma bases_is_included_mem : forall b s1 s2,
  bases_is_included s1 s2 = true -> bases_mem b s1 = true -> bases_mem b s2 = true.
Proof.
  intros b [|l1] [|l2]; simpl; intros Hinc Hb; try reflexivity; try discriminate.
  eapply zmem_forallb; eassumption.
Qed.

Lemma init_join_maybe_l : forall i1 i2, i1 = MaybeUninit -> init_join i1 i2 = MaybeUninit.
Proof. intros i1 i2 ->. reflexivity. Qed.

Lemma init_join_maybe_r : forall i1 i2, i2 = MaybeUninit -> init_join i1 i2 = MaybeUninit.
Proof. intros i1 i2 ->. destruct i1; reflexivity. Qed.

Lemma bit_join_sound_l : forall d1 d2 c, gamma_bit d1 c -> gamma_bit (bit_join d1 d2) c.
Proof.
  intros d1 d2 c H.
  destruct c as [|z|p o]; destruct d1 as [|i1|s1 i1]; destruct d2 as [|i2|s2 i2];
    simpl in *; try contradiction; try discriminate; try exact I; try exact H;
    try reflexivity; subst;
    try (apply init_join_maybe_l; reflexivity);
    try (apply init_join_maybe_r; reflexivity);
    try (rewrite bases_join_mem, H; reflexivity).
Qed.

Lemma bit_join_sound_r : forall d1 d2 c, gamma_bit d2 c -> gamma_bit (bit_join d1 d2) c.
Proof.
  intros d1 d2 c H.
  destruct c as [|z|p o]; destruct d1 as [|i1|s1 i1]; destruct d2 as [|i2|s2 i2];
    simpl in *; try contradiction; try discriminate; try exact I; try exact H;
    try reflexivity; subst;
    try (apply init_join_maybe_l; reflexivity);
    try (apply init_join_maybe_r; reflexivity);
    try (rewrite bases_join_mem, H; apply orb_true_r).
Qed.

Lemma init_is_included_maybe : forall i1 i2,
  init_is_included i1 i2 = true -> i1 = MaybeUninit -> i2 = MaybeUninit.
Proof. intros [|] [|]; simpl; intros; congruence. Qed.

Lemma bit_is_included_sound : forall d1 d2 c,
  bit_is_included d1 d2 = true -> gamma_bit d1 c -> gamma_bit d2 c.
Proof.
  intros d1 d2 c Hinc H. unfold bit_is_included in Hinc.
  apply andb_true_iff in Hinc. destruct Hinc as [Hi Hs].
  destruct c as [|z|p o]; simpl in *.
  - eapply init_is_included_maybe; eassumption.
  - destruct d1, d2; simpl in *; try contradiction; try discriminate; auto.
  - destruct d1, d2; simpl in *; try contradiction; try discriminate.
    eapply bases_is_included_mem; eassumption.
Qed.

Lemma gamma_bit_top : forall c, gamma_bit bit_top c.
Proof. intros [|z|p o]; simpl; auto. Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Abstract scalar values ([Typed_memory.Value], instantiated upstream by *)
(**    [Cvalue.V_Or_Uninitialized])                                           *)
(** ------------------------------------------------------------------------- *)

(** An integer of an [IvalVerified] congruence interval, or any integer or
    address into a set of bases ("garbled mix").  Small integer sets and
    floats of [Cvalue.V] are not kept. *)
Inductive sval : Type :=
| SBot
| SInt (i : IvalSpec.itv)
| SAny (bs : bases).

Record mval : Type := mk_mval {
  mv_v : sval;
  mv_init : init
}.

Definition gamma_mval (v : mval) (c : cval) : Prop :=
  match c with
  | CUninit => mv_init v = MaybeUninit
  | CInt z =>
    match mv_v v with
    | SBot => False
    | SInt i => IvalSpec.gamma i z
    | SAny _ => True
    end
  | CPtr p _ =>
    match mv_v v with
    | SAny bs => bases_mem p bs = true
    | _ => False
    end
  end.

(** Decidable well-formedness of an interval.  The operations below check it
    and answer the top interval otherwise, so that their soundness needs no
    well-formedness hypothesis. *)
Definition opt_mod_ok (o : option Z) (r m : Z) : bool :=
  match o with
  | None => true
  | Some a => Z.eqb (Z.modulo a m) r
  end.

Definition itv_wfb (t : IvalSpec.itv) : bool :=
  Z.ltb 0 (IvalSpec.modu t) &&
  Z.leb 0 (IvalSpec.rem t) && Z.ltb (IvalSpec.rem t) (IvalSpec.modu t) &&
  opt_mod_ok (IvalSpec.min t) (IvalSpec.rem t) (IvalSpec.modu t) &&
  opt_mod_ok (IvalSpec.max t) (IvalSpec.rem t) (IvalSpec.modu t) &&
  match IvalSpec.min t, IvalSpec.max t with
  | Some a, Some b => Z.leb a b
  | _, _ => true
  end.

Lemma itv_wfb_sound : forall t, itv_wfb t = true -> IvalSpec.wf t.
Proof.
  intros [mn mx r m]. unfold itv_wfb, IvalSpec.wf; simpl.
  rewrite !andb_true_iff. intros [[[[[H1 H2] H3] H4] H5] H6].
  apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  repeat split; try lia.
  - destruct mn as [a|]; simpl in *; [apply Z.eqb_eq in H4; exact H4 | exact I].
  - destruct mx as [b|]; simpl in *; [apply Z.eqb_eq in H5; exact H5 | exact I].
  - destruct mn as [a|], mx as [b|]; try exact I. apply Z.leb_le in H6. exact H6.
Qed.

Definition itv_is_zero (t : IvalSpec.itv) : bool :=
  match IvalSpec.min t, IvalSpec.max t with
  | Some a, Some b => Z.eqb a 0 && Z.eqb b 0
  | _, _ => false
  end.

Definition itv_singleton (t : IvalSpec.itv) : option Z :=
  match IvalSpec.min t, IvalSpec.max t with
  | Some a, Some b => if Z.eqb a b then Some a else None
  | _, _ => None
  end.

Lemma itv_singleton_sound : forall t a z,
  itv_singleton t = Some a -> IvalSpec.gamma t z -> z = a.
Proof.
  intros [mn mx r m] a z. unfold itv_singleton, IvalSpec.gamma; simpl.
  destruct mn as [x|]; [| discriminate]. destruct mx as [y|]; [| discriminate].
  destruct (Z.eqb x y) eqn:E; [| discriminate].
  apply Z.eqb_eq in E. intros [= <-] [H1 [H2 _]]. simpl in *. lia.
Qed.

Lemma itv_is_zero_sound : forall t z, itv_is_zero t = true -> IvalSpec.gamma t z -> z = 0.
Proof.
  intros [mn mx r m] z. unfold itv_is_zero, IvalSpec.gamma; simpl.
  destruct mn as [x|]; [| discriminate]. destruct mx as [y|]; [| discriminate].
  rewrite andb_true_iff, !Z.eqb_eq. intros [-> ->] [H1 [H2 _]]. simpl in *. lia.
Qed.

Definition sv_join (s1 s2 : sval) : sval :=
  match s1, s2 with
  | SBot, s | s, SBot => s
  | SInt a, SInt b =>
    if itv_wfb a && itv_wfb b then SInt (IvalLattice.join a b) else SInt IvalSpec.top
  | SInt _, SAny bs | SAny bs, SInt _ => SAny bs
  | SAny a, SAny b => SAny (bases_join a b)
  end.

Definition sv_widen (hints : list Z) (s1 s2 : sval) : sval :=
  match s1, s2 with
  | SBot, s | s, SBot => s
  | SInt a, SInt b =>
    if itv_wfb a && itv_wfb b then SInt (IvalLattice.widen hints a b) else SInt IvalSpec.top
  | SInt _, SAny bs | SAny bs, SInt _ => SAny bs
  | SAny a, SAny b => SAny (bases_join a b)
  end.

Definition sv_is_included (s1 s2 : sval) : bool :=
  match s1, s2 with
  | SBot, _ => true
  | SInt a, SInt b => itv_wfb a && itv_wfb b && IvalSpec.is_included a b
  | SInt _, SAny _ => true
  | SAny a, SAny b => bases_is_included a b
  | _, _ => false
  end.

(** [None] is bottom. *)
Definition sv_narrow (s1 s2 : sval) : option sval :=
  match s1, s2 with
  | SBot, _ | _, SBot => None
  | SInt a, SInt b =>
    if itv_wfb a && itv_wfb b then
      match IvalLattice.narrow a b with
      | IvalSpec.Value t => Some (SInt t)
      | IvalSpec.Bottom => None
      end
    else Some (SInt a)
  | SInt a, SAny _ => Some (SInt a)
  | SAny _, SInt b => Some (SInt b)
  | SAny a, SAny _ => Some (SAny a)
  end.

Definition mv_join (v1 v2 : mval) : mval :=
  mk_mval (sv_join (mv_v v1) (mv_v v2)) (init_join (mv_init v1) (mv_init v2)).

Definition mv_widen (hints : list Z) (v1 v2 : mval) : mval :=
  mk_mval (sv_widen hints (mv_v v1) (mv_v v2)) (init_join (mv_init v1) (mv_init v2)).

Definition mv_is_included (v1 v2 : mval) : bool :=
  init_is_included (mv_init v1) (mv_init v2) && sv_is_included (mv_v v1) (mv_v v2).

(** [CvalueOrUninitialized.narrow]: bottom only when no content is left. *)
Definition mv_narrow (v1 v2 : mval) : option mval :=
  let i := init_meet (mv_init v1) (mv_init v2) in
  match sv_narrow (mv_v v1) (mv_v v2) with
  | Some s => Some (mk_mval s i)
  | None =>
    match i with
    | MaybeUninit => Some (mk_mval SBot MaybeUninit)
    | SurelyInit => None
    end
  end.

Definition mv_top : mval := mk_mval (SAny BasesTop) MaybeUninit.
Definition mv_bottom : mval := mk_mval SBot SurelyInit.
Definition mv_uninit : mval := mk_mval SBot MaybeUninit.
Definition mv_of_itv (i : IvalSpec.itv) : mval := mk_mval (SInt i) SurelyInit.
Definition mv_of_int (z : Z) : mval := mv_of_itv (IvalSpec.inject_singleton z).

(** [CvalueOrUninitialized.of_bit]. *)
Definition mv_of_bit (b : bit) : mval :=
  match b with
  | BUninit => mv_uninit
  | BZero i => mk_mval (SInt (IvalSpec.inject_singleton 0)) i
  | BAny bs i =>
    if bases_is_empty bs then mk_mval (SInt IvalSpec.top) i else mk_mval (SAny bs) i
  end.

(** [CvalueOrUninitialized.to_bit]. *)
Definition mv_to_bit (v : mval) : bit :=
  match mv_v v with
  | SBot => BUninit
  | SInt i => if itv_is_zero i then BZero (mv_init v) else BAny bases_empty (mv_init v)
  | SAny bs => BAny bs (mv_init v)
  end.

(** [CvalueOrUninitialized.to_integer]: the initialization flag is ignored,
    as upstream. *)
Definition mv_to_integer (v : mval) : option Z :=
  match mv_v v with
  | SInt i => itv_singleton i
  | _ => None
  end.

Definition mv_is_initialized (v : mval) : bool :=
  match mv_init v with
  | SurelyInit => true
  | MaybeUninit => false
  end.

Lemma sv_join_sound_l : forall s1 s2 i1 i2 c,
  gamma_mval (mk_mval s1 i1) c -> gamma_mval (mk_mval (sv_join s1 s2) (init_join i1 i2)) c.
Proof.
  intros s1 s2 i1 i2 c H. destruct c as [|z|p o]; simpl in *.
  - apply init_join_maybe_l; exact H.
  - destruct s1 as [|a|bs1]; [contradiction | |]; destruct s2 as [|b|bs2]; simpl; auto.
    destruct (itv_wfb a && itv_wfb b) eqn:E; [| apply IvalSpec.top_sound].
    apply andb_true_iff in E. destruct E as [Ea Eb].
    apply IvalLattice.join_sound_l; auto using itv_wfb_sound.
  - destruct s1 as [|a|bs1]; try contradiction; destruct s2 as [|b|bs2]; simpl; auto.
    rewrite bases_join_mem, H. reflexivity.
Qed.

Lemma sv_join_sound_r : forall s1 s2 i1 i2 c,
  gamma_mval (mk_mval s2 i2) c -> gamma_mval (mk_mval (sv_join s1 s2) (init_join i1 i2)) c.
Proof.
  intros s1 s2 i1 i2 c H. destruct c as [|z|p o]; simpl in *.
  - apply init_join_maybe_r; exact H.
  - destruct s2 as [|b|bs2]; [contradiction | |]; destruct s1 as [|a|bs1]; simpl; auto.
    destruct (itv_wfb a && itv_wfb b) eqn:E; [| apply IvalSpec.top_sound].
    apply andb_true_iff in E. destruct E as [Ea Eb].
    apply IvalLattice.join_sound_r; auto using itv_wfb_sound.
  - destruct s2 as [|b|bs2]; try contradiction; destruct s1 as [|a|bs1]; simpl; auto.
    rewrite bases_join_mem, H. apply orb_true_r.
Qed.

Lemma mv_join_sound_l : forall v1 v2 c, gamma_mval v1 c -> gamma_mval (mv_join v1 v2) c.
Proof. intros [s1 i1] [s2 i2] c H. apply sv_join_sound_l; exact H. Qed.

Lemma mv_join_sound_r : forall v1 v2 c, gamma_mval v2 c -> gamma_mval (mv_join v1 v2) c.
Proof. intros [s1 i1] [s2 i2] c H. apply sv_join_sound_r; exact H. Qed.

Lemma mv_widen_sound_l : forall h v1 v2 c, gamma_mval v1 c -> gamma_mval (mv_widen h v1 v2) c.
Proof.
  intros h [s1 i1] [s2 i2] c H. unfold mv_widen; simpl. destruct c as [|z|p o]; simpl in *.
  - apply init_join_maybe_l; exact H.
  - destruct s1 as [|a|bs1]; [contradiction | |]; destruct s2 as [|b|bs2]; simpl; auto.
    destruct (itv_wfb a && itv_wfb b) eqn:E; [| apply IvalSpec.top_sound].
    apply andb_true_iff in E. destruct E as [Ea Eb].
    apply IvalLattice.widen_sound; auto using itv_wfb_sound.
  - destruct s1 as [|a|bs1]; try contradiction; destruct s2 as [|b|bs2]; simpl; auto.
    rewrite bases_join_mem, H. reflexivity.
Qed.

Lemma mv_widen_sound_r : forall h v1 v2 c, gamma_mval v2 c -> gamma_mval (mv_widen h v1 v2) c.
Proof.
  intros h [s1 i1] [s2 i2] c H. unfold mv_widen; simpl. destruct c as [|z|p o]; simpl in *.
  - apply init_join_maybe_r; exact H.
  - destruct s2 as [|b|bs2]; [contradiction | |]; destruct s1 as [|a|bs1]; simpl; auto.
    destruct (itv_wfb a && itv_wfb b) eqn:E; [| apply IvalSpec.top_sound].
    apply andb_true_iff in E. destruct E as [Ea Eb].
    apply IvalLattice.widen_sound; auto using itv_wfb_sound.
  - destruct s2 as [|b|bs2]; try contradiction; destruct s1 as [|a|bs1]; simpl; auto.
    rewrite bases_join_mem, H. apply orb_true_r.
Qed.

Lemma mv_is_included_sound : forall v1 v2 c,
  mv_is_included v1 v2 = true -> gamma_mval v1 c -> gamma_mval v2 c.
Proof.
  intros [s1 i1] [s2 i2] c Hinc H. unfold mv_is_included in Hinc; simpl in Hinc.
  apply andb_true_iff in Hinc. destruct Hinc as [Hi Hs].
  destruct c as [|z|p o]; simpl in *.
  - eapply init_is_included_maybe; eassumption.
  - destruct s1 as [|a|bs1]; [contradiction | |]; destruct s2 as [|b|bs2];
      simpl in *; try discriminate; auto.
    apply andb_true_iff in Hs. destruct Hs as [Hw Hinc].
    apply andb_true_iff in Hw. destruct Hw as [Ha Hb].
    exact (IvalSpec.is_included_sound a b (itv_wfb_sound _ Ha) (itv_wfb_sound _ Hb) Hinc z H).
  - destruct s1 as [|a|bs1]; try contradiction; destruct s2 as [|b|bs2];
      simpl in *; try discriminate.
    eapply bases_is_included_mem; eassumption.
Qed.

Lemma mv_narrow_sound : forall v1 v2 c,
  gamma_mval v1 c -> gamma_mval v2 c ->
  exists v, mv_narrow v1 v2 = Some v /\ gamma_mval v c.
Proof.
  intros [s1 i1] [s2 i2] c H1 H2. unfold mv_narrow; simpl.
  destruct c as [|z|p o]; simpl in *.
  - subst i1 i2. simpl.
    destruct (sv_narrow s1 s2) as [s|]; eexists; split; reflexivity.
  - destruct s1 as [|a|bs1]; [contradiction | |]; (destruct s2 as [|b|bs2]; [contradiction | |]);
      simpl.
    + destruct (itv_wfb a && itv_wfb b) eqn:E.
      * apply andb_true_iff in E. destruct E as [Ea Eb].
        destruct (IvalLattice.narrow_sound a b (itv_wfb_sound _ Ea) (itv_wfb_sound _ Eb) z H1 H2)
          as [t [Ht Hg]].
        rewrite Ht. eexists; split; [reflexivity | exact Hg].
      * eexists; split; [reflexivity | exact H1].
    + eexists; split; [reflexivity | exact H1].
    + eexists; split; [reflexivity | exact H2].
    + eexists; split; [reflexivity | exact I].
  - destruct s1 as [|a|bs1]; try contradiction; destruct s2 as [|b|bs2]; try contradiction.
    simpl. eexists; split; [reflexivity | exact H1].
Qed.

Lemma mv_of_bit_sound : forall b c, gamma_bit b c -> gamma_mval (mv_of_bit b) c.
Proof.
  intros b c H. destruct b as [|i|bs i]; simpl.
  - destruct c; simpl in *; try contradiction; auto.
  - destruct c as [|z|p o]; simpl in *; try contradiction; [exact H |].
    subst z. apply IvalSpec.inject_singleton_sound. reflexivity.
  - destruct (bases_is_empty bs) eqn:E; destruct c as [|z|p o]; simpl in *; auto.
    + apply IvalSpec.top_sound.
    + destruct bs as [|l]; [discriminate E |].
      destruct l as [|x q]; [simpl in H; discriminate H | discriminate E].
Qed.

Lemma mv_to_bit_sound : forall v c, gamma_mval v c -> gamma_bit (mv_to_bit v) c.
Proof.
  intros [s i] c H. unfold mv_to_bit; simpl. destruct c as [|z|p o]; simpl in *.
  - destruct s as [|a|bs]; simpl; [reflexivity | | exact H].
    destruct (itv_is_zero a); exact H.
  - destruct s as [|a|bs]; simpl; [contradiction | | exact I].
    destruct (itv_is_zero a) eqn:E; simpl; [| exact I].
    eapply itv_is_zero_sound; eassumption.
  - destruct s as [|a|bs]; simpl; try contradiction. exact H.
Qed.

Lemma gamma_mval_top : forall c, gamma_mval mv_top c.
Proof. intros [|z|p o]; simpl; auto. Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Symbolic bounds ([Segmentation.Bound]) and oracles                     *)
(** ------------------------------------------------------------------------- *)

(** A constant, or a variable plus a constant.  Upstream allows any
    expression in place of the variable; [Ptroffset] is never built there. *)
Inductive mbound : Type :=
| BConst (c : Z)
| BVar (x : var_id) (c : Z).

Definition env : Type := var_id -> Z.

Definition eval_bound (e : env) (b : mbound) : Z :=
  match b with
  | BConst c => c
  | BVar x c => e x + c
  end.

(** [AgingBound]: a bound and its age; a negative age is an everlasting
    bound. *)
Definition abound : Type := (mbound * Z)%type.

(** The oracle gives an interval for each variable.  Upstream it maps any
    expression to an [Int_val.t]. *)
Definition oracle : Type := var_id -> IvalSpec.itv.

Definition oracle_sound (o : oracle) (e : env) : Prop :=
  forall x, IvalSpec.gamma (o x) (e x).

Inductive side : Type :=
| SLeft
| SRight.

Definition bioracle : Type := side -> oracle.

(** ------------------------------------------------------------------------- *)
(** 6. Types                                                                  *)
(** ------------------------------------------------------------------------- *)

(** The part of [Cil_types.typ] the domain looks at.  A composite carries its
    size in bits when it is known. *)
Inductive mtyp : Type :=
| TVoid
| TInt (bits : Z) (signed : bool)
| TFloat (bits : Z)
| TPtr
| TArr (elem : mtyp) (len : option Z)
| TComp (ci : comp_id) (is_struct : bool) (bits : option Z).

Definition opt_z_eqb (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Fixpoint typ_eqb (t1 t2 : mtyp) : bool :=
  match t1, t2 with
  | TVoid, TVoid => true
  | TInt b1 s1, TInt b2 s2 => Z.eqb b1 b2 && Bool.eqb s1 s2
  | TFloat b1, TFloat b2 => Z.eqb b1 b2
  | TPtr, TPtr => true
  | TArr e1 l1, TArr e2 l2 => typ_eqb e1 e2 && opt_z_eqb l1 l2
  | TComp c1 s1 b1, TComp c2 s2 b2 => Z.eqb c1 c2 && Bool.eqb s1 s2 && opt_z_eqb b1 b2
  | _, _ => false
  end.

(** [Cil.bitsSizeOf]; [None] where upstream raises [SizeOfError]. *)
Fixpoint typ_size (t : mtyp) : option Z :=
  match t with
  | TVoid => Some 8
  | TInt bits _ => Some bits
  | TFloat bits => Some bits
  | TPtr => Some 64
  | TArr elem len =>
    match typ_size elem, len with
    | Some s, Some n => Some (s * n)
    | _, _ => None
    end
  | TComp _ _ bits => bits
  end.

(** [Typed_memory.are_typ_compatible]: equal types, or the same size. *)
Definition are_typ_compatible (t1 t2 : mtyp) : bool :=
  typ_eqb t1 t2 ||
  match typ_size t1, typ_size t2 with
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

(** ------------------------------------------------------------------------- *)
(** 7. Concrete memory trees                                                  *)
(** ------------------------------------------------------------------------- *)

(** The content of one base, as a tree.  An array maps every index to a cell
    (indices outside the object are never read by a defined program) and a
    struct maps every field to its content.

    A union is its active member, the content of that member, and a residue:
    the bytes of the union that the active member does not cover.  Reading
    another member gives any tree that satisfies every bit property (section
    2) satisfied by both the active content and the residue: this is the only
    reinterpretation in the model (assumption U1 of the plan). *)
Inductive ctree : Type :=
| CLeaf (v : cval)
| CArr (cells : Z -> ctree)
| CStruct (flds : field_id -> ctree)
| CUnion (active : field_id) (t : ctree) (rest : ctree).

Fixpoint leaves_sat (P : cval -> Prop) (t : ctree) : Prop :=
  match t with
  | CLeaf v => P v
  | CArr cells => forall i, leaves_sat P (cells i)
  | CStruct flds => forall fi, leaves_sat P (flds fi)
  | CUnion _ t' r => leaves_sat P t' /\ leaves_sat P r
  end.

Lemma leaves_sat_impl : forall (P Q : cval -> Prop) t,
  (forall c, P c -> Q c) -> leaves_sat P t -> leaves_sat Q t.
Proof.
  intros P Q t HPQ. induction t as [v|cells IH|flds IH|a t1 IH1 r IHr]; simpl.
  - apply HPQ.
  - intros H i. apply IH, H.
  - intros H fi. apply IH, H.
  - intros [H1 H2]. split; [apply IH1 | apply IHr]; assumption.
Qed.

(** The trees a member may show when another member is active. *)
Definition pun (t rest tg : ctree) : Prop :=
  forall b : bit,
    leaves_sat (gamma_bit b) t -> leaves_sat (gamma_bit b) rest -> leaves_sat (gamma_bit b) tg.

Lemma pun_self_l : forall t rest, pun t rest t.
Proof. intros t rest b H _. exact H. Qed.

Lemma pun_self_r : forall t rest, pun t rest rest.
Proof. intros t rest b _ H. exact H. Qed.

(** The content [tg] and the residue [rg] that member [fi] shows in a union
    whose active member is [a]: the union itself when [a = fi], any
    reinterpretation otherwise. *)
Definition uview (a fi : field_id) (t r tg rg : ctree) : Prop :=
  (a = fi /\ tg = t /\ rg = r) \/ (a <> fi /\ pun t r tg /\ pun t r rg).

Lemma uview_self : forall a fi t r, uview a fi t r t r.
Proof.
  intros a fi t r. destruct (Z.eq_dec a fi) as [Heq|Hne].
  - left. repeat split; assumption.
  - right. split; [exact Hne |]. split; [apply pun_self_l | apply pun_self_r].
Qed.

Definition zupd (cells : Z -> ctree) (i : Z) (c : ctree) : Z -> ctree :=
  fun j => if Z.eqb j i then c else cells j.

(** A concrete access path. *)
Inductive pstep : Type :=
| PIdx (i : Z)
| PFld (fi : field_id)
| PUFld (fi : field_id).

Inductive cread : list pstep -> ctree -> ctree -> Prop :=
| cread_nil : forall t, cread [] t t
| cread_idx : forall i p cells r,
    cread p (cells i) r -> cread (PIdx i :: p) (CArr cells) r
| cread_fld : forall fi p flds r,
    cread p (flds fi) r -> cread (PFld fi :: p) (CStruct flds) r
| cread_ufld_same : forall fi p t rest r,
    cread p t r -> cread (PUFld fi :: p) (CUnion fi t rest) r
| cread_ufld_other : forall fi a p t rest tg r,
    a <> fi -> pun t rest tg -> cread p tg r ->
    cread (PUFld fi :: p) (CUnion a t rest) r.

(** [cupd R p t t']: [t'] is [t] where the subtree at path [p] is replaced by
    a tree related to it by [R]. *)
Inductive cupd (R : ctree -> ctree -> Prop) : list pstep -> ctree -> ctree -> Prop :=
| cupd_nil : forall t t', R t t' -> cupd R [] t t'
| cupd_idx : forall i p cells c',
    cupd R p (cells i) c' -> cupd R (PIdx i :: p) (CArr cells) (CArr (zupd cells i c'))
| cupd_fld : forall fi p flds c',
    cupd R p (flds fi) c' ->
    cupd R (PFld fi :: p) (CStruct flds)
      (CStruct (fun fj => if Z.eqb fj fi then c' else flds fj))
| cupd_ufld_same : forall fi p t rest t',
    cupd R p t t' -> cupd R (PUFld fi :: p) (CUnion fi t rest) (CUnion fi t' rest)
| cupd_ufld_other : forall fi a p t rest tg rest' t',
    a <> fi -> pun t rest tg -> pun t rest rest' -> cupd R p tg t' ->
    cupd R (PUFld fi :: p) (CUnion a t rest) (CUnion fi t' rest').

(** ------------------------------------------------------------------------- *)
(** 8. The abstract memory tree ([Typed_memory.ProtoMemory.t])                *)
(** ------------------------------------------------------------------------- *)

(** A valuation of key fields ([Abstract_structure.Disjunction.Valuation]). *)
Definition valuation : Type := list (field_id * Z).

(** - [MStruct]: the fields are an association list, first binding wins, and
      a field without binding has the padding as content;
    - [MDisj]: a disjunction of memories (structs upstream), each with the
      valuation of the key fields;
    - [MUnion]: the active field, the padding and the content of the field;
    - [MArray]: the cell type and a segmentation: a start bound, the segments
      (content and upper bound, excluded) and the padding outside. *)
#[local] Set Warnings "-register-all".

Inductive mem : Type :=
| MRaw (b : bit)
| MScalar (v : mval) (t : mtyp)
| MStruct (ci : comp_id) (pad : bit) (flds : list (field_id * mem))
| MDisj (ci : comp_id) (cases : list (valuation * mem))
| MUnion (fi : field_id) (pad : bit) (m : mem)
| MArray (cell : mtyp) (start : abound) (segs : list (mem * abound)) (pad : bit).

Lemma mem_ind' : forall (P : mem -> Prop),
  (forall b, P (MRaw b)) ->
  (forall v t, P (MScalar v t)) ->
  (forall ci pad flds, Forall (fun fm => P (snd fm)) flds -> P (MStruct ci pad flds)) ->
  (forall ci cases, Forall (fun c => P (snd c)) cases -> P (MDisj ci cases)) ->
  (forall fi pad m, P m -> P (MUnion fi pad m)) ->
  (forall cell start segs pad, Forall (fun s => P (fst s)) segs -> P (MArray cell start segs pad)) ->
  forall m, P m.
Proof.
  intros P Hraw Hsc Hst Hdj Hun Harr.
  fix IH 1. intros m. destruct m as [b|v t|ci pad flds|ci cases|fi pad m|cell start segs pad].
  - apply Hraw.
  - apply Hsc.
  - apply Hst.
    exact ((fix F (l : list (field_id * mem)) : Forall (fun fm => P (snd fm)) l :=
              match l with
              | [] => Forall_nil _
              | x :: q => Forall_cons x (IH (snd x)) (F q)
              end) flds).
  - apply Hdj.
    exact ((fix F (l : list (valuation * mem)) : Forall (fun c => P (snd c)) l :=
              match l with
              | [] => Forall_nil _
              | x :: q => Forall_cons x (IH (snd x)) (F q)
              end) cases).
  - apply Hun. apply IH.
  - apply Harr.
    exact ((fix F (l : list (mem * abound)) : Forall (fun s => P (fst s)) l :=
              match l with
              | [] => Forall_nil _
              | x :: q => Forall_cons x (IH (fst x)) (F q)
              end) segs).
Qed.

(** Association lists keyed by fields. *)
Fixpoint fld_find {A : Type} (fi : field_id) (l : list (field_id * A)) : option A :=
  match l with
  | [] => None
  | (k, v) :: q => if Z.eqb k fi then Some v else fld_find fi q
  end.

Definition fld_remove {A : Type} (fi : field_id) (l : list (field_id * A)) : list (field_id * A) :=
  filter (fun kv => negb (Z.eqb (fst kv) fi)) l.

Definition fld_add {A : Type} (fi : field_id) (v : A) (l : list (field_id * A)) :
  list (field_id * A) :=
  (fi, v) :: fld_remove fi l.

(** [raw]: the bits of a memory.  The union case joins the padding of the
    union; upstream returns the bits of the active field only (see
    [raw_upstream] and [NegativeWitnesses.v]). *)
Definition raw_cases_step (r : bit) (acc : option bit) : option bit :=
  match acc with
  | None => Some r
  | Some b => Some (bit_join r b)
  end.

Fixpoint raw_gen (union_pad : bool) (m : mem) : bit :=
  match m with
  | MRaw b => b
  | MScalar v _ => mv_to_bit v
  | MStruct _ pad flds =>
    fold_right (fun fm acc => bit_join acc (raw_gen union_pad (snd fm))) pad flds
  | MDisj _ cases =>
    match fold_right (fun c acc => raw_cases_step (raw_gen union_pad (snd c)) acc) None cases with
    | Some b => b
    | None => BUninit
    end
  | MUnion _ pad m' =>
    if union_pad then bit_join (raw_gen union_pad m') pad else raw_gen union_pad m'
  | MArray _ _ segs pad =>
    fold_right (fun s acc => bit_join acc (raw_gen union_pad (fst s))) pad segs
  end.

Definition raw : mem -> bit := raw_gen true.
Definition raw_upstream : mem -> bit := raw_gen false.

Definition of_raw (b : bit) : mem := MRaw b.

(** ------------------------------------------------------------------------- *)
(** 9. Concretization of the memory tree                                      *)
(** ------------------------------------------------------------------------- *)

(** Segments from the concrete lower bound [l]: the bounds do not decrease,
    and every cell of a segment is in the concretization of its content. *)
Fixpoint segs_sat {M : Type} (G : M -> ctree -> Prop) (ev : mbound -> Z) (l : Z)
    (segs : list (M * abound)) (cells : Z -> ctree) : Prop :=
  match segs with
  | [] => True
  | s :: q =>
    l <= ev (fst (snd s)) /\
    (forall i, l <= i < ev (fst (snd s)) -> G (fst s) (cells i)) /\
    segs_sat G ev (ev (fst (snd s))) q cells
  end.

Fixpoint segs_last {M : Type} (ev : mbound -> Z) (l : Z) (segs : list (M * abound)) : Z :=
  match segs with
  | [] => l
  | s :: q => segs_last ev (ev (fst (snd s))) q
  end.

Definition seg_sat {M : Type} (G : M -> ctree -> Prop) (ev : mbound -> Z) (start : abound)
    (segs : list (M * abound)) (pad : bit) (cells : Z -> ctree) : Prop :=
  segs_sat G ev (ev (fst start)) segs cells /\
  forall i, i < ev (fst start) \/ segs_last ev (ev (fst start)) segs <= i ->
            leaves_sat (gamma_bit pad) (cells i).

Fixpoint flds_sat {M : Type} (G : M -> ctree -> Prop) (padP : ctree -> Prop)
    (flds : list (field_id * M)) (fi : field_id) (c : ctree) : Prop :=
  match flds with
  | [] => padP c
  | kv :: q => if Z.eqb (fst kv) fi then G (snd kv) c else flds_sat G padP q fi c
  end.

Fixpoint cases_sat {M : Type} (G : M -> ctree -> Prop) (cases : list (valuation * M))
    (t : ctree) : Prop :=
  match cases with
  | [] => False
  | c :: q => G (snd c) t \/ cases_sat G q t
  end.

(** The cells of a tree seen as an array and the fields of a tree seen as a
    struct.  The memory tree carries no type, so a tree of another shape is
    seen as an array (a struct) whose every cell (field) is the tree itself:
    on the trees of the expected shape this is the usual meaning, and on the
    other ones the abstract value claims nothing beyond its contents. *)
Definition as_arr (t : ctree) : Z -> ctree :=
  match t with
  | CArr cells => cells
  | _ => fun _ => t
  end.

Definition as_str (t : ctree) : field_id -> ctree :=
  match t with
  | CStruct f => f
  | _ => fun _ => t
  end.

Lemma leaves_as_arr : forall (P : cval -> Prop) t i, leaves_sat P t -> leaves_sat P (as_arr t i).
Proof. intros P t i H. destruct t; simpl in *; auto. Qed.

Lemma leaves_of_as_arr : forall (P : cval -> Prop) t,
  (forall i, leaves_sat P (as_arr t i)) -> leaves_sat P t.
Proof. intros P t H. destruct t; simpl in *; try exact (H 0). exact H. Qed.

Lemma leaves_as_str : forall (P : cval -> Prop) t fi, leaves_sat P t -> leaves_sat P (as_str t fi).
Proof. intros P t fi H. destruct t; simpl in *; auto. Qed.

Lemma leaves_of_as_str : forall (P : cval -> Prop) t,
  (forall fi, leaves_sat P (as_str t fi)) -> leaves_sat P t.
Proof. intros P t H. destruct t; simpl in *; try exact (H 0). exact H. Qed.

Fixpoint gamma (e : env) (m : mem) (t : ctree) {struct m} : Prop :=
  match m with
  | MRaw b => leaves_sat (gamma_bit b) t
  | MScalar v _ => leaves_sat (gamma_mval v) t
  | MStruct _ pad flds =>
    forall fi, flds_sat (gamma e) (leaves_sat (gamma_bit pad)) flds fi (as_str t fi)
  | MDisj _ cases => cases_sat (gamma e) cases t
  | MUnion fi pad m' =>
    match t with
    | CUnion a t' r =>
      forall tg rg, uview a fi t' r tg rg -> gamma e m' tg /\ leaves_sat (gamma_bit pad) rg
    | _ => gamma e m' t /\ leaves_sat (gamma_bit pad) t
    end
  | MArray _ start segs pad => seg_sat (gamma e) (eval_bound e) start segs pad (as_arr t)
  end.

Lemma flds_sat_find : forall (M : Type) (G : M -> ctree -> Prop) padP flds fi c,
  flds_sat G padP flds fi c <->
  match fld_find fi flds with
  | Some sub => G sub c
  | None => padP c
  end.
Proof.
  induction flds as [|[k v] q IH]; intros fi c; simpl; [tauto |].
  destruct (Z.eqb k fi); [tauto | apply IH].
Qed.

Lemma leaves_sat_join_l : forall b1 b2 t,
  leaves_sat (gamma_bit b1) t -> leaves_sat (gamma_bit (bit_join b1 b2)) t.
Proof. intros b1 b2 t. apply leaves_sat_impl. intros c. apply bit_join_sound_l. Qed.

Lemma leaves_sat_join_r : forall b1 b2 t,
  leaves_sat (gamma_bit b2) t -> leaves_sat (gamma_bit (bit_join b1 b2)) t.
Proof. intros b1 b2 t. apply leaves_sat_impl. intros c. apply bit_join_sound_r. Qed.

Lemma raw_fold_pad : forall (A : Type) (f : A -> bit) (l : list A) pad t,
  leaves_sat (gamma_bit pad) t ->
  leaves_sat (gamma_bit (fold_right (fun x acc => bit_join acc (f x)) pad l)) t.
Proof.
  induction l as [|x q IH]; simpl; intros pad t H; [exact H |].
  apply leaves_sat_join_l. apply IH. exact H.
Qed.

Lemma raw_fold_in : forall (A : Type) (f : A -> bit) (l : list A) pad x t,
  In x l -> leaves_sat (gamma_bit (f x)) t ->
  leaves_sat (gamma_bit (fold_right (fun x acc => bit_join acc (f x)) pad l)) t.
Proof.
  induction l as [|y q IH]; simpl; intros pad x t Hin H; [contradiction |].
  destruct Hin as [-> | Hin].
  - apply leaves_sat_join_r. exact H.
  - apply leaves_sat_join_l. eapply IH; eassumption.
Qed.

Lemma cases_sat_ex : forall (M : Type) (G : M -> ctree -> Prop) cases t,
  cases_sat G cases t <-> exists c, In c cases /\ G (snd c) t.
Proof.
  induction cases as [|c q IH]; simpl; intros t.
  - split; [contradiction | intros [c [[] _]]].
  - rewrite IH. split.
    + intros [H | [c' [Hin H]]]; [exists c | exists c']; auto.
    + intros [c' [[<- | Hin] H]]; [left; exact H | right; exists c'; auto].
Qed.

Lemma raw_cases_fold_sound : forall (A : Type) (f : A -> bit) (l : list A) t,
  (exists x, In x l /\ leaves_sat (gamma_bit (f x)) t) ->
  exists b, fold_right (fun c acc => raw_cases_step (f c) acc) None l = Some b /\
            leaves_sat (gamma_bit b) t.
Proof.
  induction l as [|y q IH]; intros t [x [Hin Hx]]; simpl in *; [contradiction |].
  destruct Hin as [-> | Hin].
  - destruct (fold_right (fun c acc => raw_cases_step (f c) acc) None q) as [b'|]; simpl.
    + eexists; split; [reflexivity | apply leaves_sat_join_l; exact Hx].
    + eexists; split; [reflexivity | exact Hx].
  - destruct (IH t (ex_intro _ x (conj Hin Hx))) as [b' [Hb Hs]]. rewrite Hb. simpl.
    eexists; split; [reflexivity | apply leaves_sat_join_r; exact Hs].
Qed.

Lemma segs_raw_sound : forall (e : env) (segs : list (mem * abound)) pad cells l i,
  Forall (fun s => forall t, gamma e (fst s) t -> leaves_sat (gamma_bit (raw (fst s))) t) segs ->
  segs_sat (gamma e) (eval_bound e) l segs cells ->
  (segs_last (eval_bound e) l segs <= i -> leaves_sat (gamma_bit pad) (cells i)) ->
  l <= i ->
  leaves_sat (gamma_bit (fold_right (fun s acc => bit_join acc (raw (fst s))) pad segs))
    (cells i).
Proof.
  induction segs as [|[sub u] q IHq]; simpl; intros pad cells l i HF Hs Hp Hl.
  - apply Hp. exact Hl.
  - inversion HF as [|x l0 Hx Hl0]; subst. destruct Hs as [Hle [Hin Hq]].
    destruct (Z_lt_dec i (eval_bound e (fst u))) as [Hlt | Hge].
    + apply leaves_sat_join_r. apply Hx. apply Hin. lia.
    + apply leaves_sat_join_l.
      apply (IHq pad cells (eval_bound e (fst u)) i Hl0 Hq Hp). lia.
Qed.

(** Every leaf of a tree in the concretization of [m] satisfies [raw m]. *)
Lemma raw_sound : forall e m t, gamma e m t -> leaves_sat (gamma_bit (raw m)) t.
Proof.
  intros e m. induction m as [b|v ty|ci pad flds IH|ci cases IH|fi pad m IH|cell start segs pad IH]
    using mem_ind'; intros t Hg; simpl in Hg.
  - exact Hg.
  - simpl. eapply leaves_sat_impl; [| exact Hg]. intros c. apply mv_to_bit_sound.
  - apply leaves_of_as_str. intros fi.
    specialize (Hg fi). revert Hg. generalize (as_str t fi). intros c.
    change (raw (MStruct ci pad flds))
      with (fold_right (fun fm acc => bit_join acc (raw (snd fm))) pad flds).
    induction flds as [|[k sub] q IHq]; simpl; intros Hg; [exact Hg |].
    inversion IH as [|x l Hx Hl]; subst.
    destruct (Z.eqb k fi).
    + apply leaves_sat_join_r. apply Hx. exact Hg.
    + apply leaves_sat_join_l. apply IHq; assumption.
  - change (raw (MDisj ci cases))
      with (match fold_right (fun c acc => raw_cases_step (raw (snd c)) acc) None cases with
            | Some b => b
            | None => BUninit
            end).
    apply cases_sat_ex in Hg. destruct Hg as [c [Hin Hc]].
    rewrite Forall_forall in IH. pose proof (IH c Hin t Hc) as Hraw.
    destruct (raw_cases_fold_sound _ (fun c => raw (snd c)) cases t
                (ex_intro _ c (conj Hin Hraw))) as [b [Hb Hs]].
    rewrite Hb. exact Hs.
  - change (raw (MUnion fi pad m)) with (bit_join (raw m) pad).
    destruct t as [v|cells0|f0|a t' r];
      try (apply leaves_sat_join_r; exact (proj2 Hg)).
    destruct (Hg t' r (uview_self a fi t' r)) as [Hm Hr].
    simpl. split.
    + apply leaves_sat_join_l. apply IH. exact Hm.
    + apply leaves_sat_join_r. exact Hr.
  - apply leaves_of_as_arr. intros i. revert Hg. generalize (as_arr t). intros cells Hg.
    destruct Hg as [Hs Hp].
    change (raw (MArray cell start segs pad))
      with (fold_right (fun s acc => bit_join acc (raw (fst s))) pad segs).
    destruct (Z_lt_dec i (eval_bound e (fst start))) as [Hlt | Hge].
    { apply raw_fold_pad. apply Hp. left. exact Hlt. }
    apply (segs_raw_sound e segs pad cells (eval_bound e (fst start)) i IH Hs); [| lia].
    intros Hlast. apply Hp. right. exact Hlast.
Qed.

Lemma of_raw_sound : forall e b t, leaves_sat (gamma_bit b) t -> gamma e (of_raw b) t.
Proof. intros e b t H. exact H. Qed.

Lemma gamma_raw_of_gamma : forall e m t, gamma e m t -> gamma e (MRaw (raw m)) t.
Proof. intros e m t H. simpl. eapply raw_sound; eassumption. Qed.

(** ------------------------------------------------------------------------- *)
(** 10. Abstract offsets ([Abstract_offset.t])                                *)
(** ------------------------------------------------------------------------- *)

(** An index range (both bounds included), the cell type and the rest; or a
    field of a struct ([is_struct = true]) or of a union. *)
Inductive aoffset : Type :=
| ANoOffset (t : mtyp)
| AIndex (lo hi : mbound) (elem : mtyp) (sub : aoffset)
| AField (ci : comp_id) (is_struct : bool) (fi : field_id) (sub : aoffset).

Fixpoint gamma_off (e : env) (o : aoffset) (p : list pstep) {struct o} : Prop :=
  match o with
  | ANoOffset _ => p = []
  | AIndex lo hi _ sub =>
    match p with
    | PIdx i :: q => eval_bound e lo <= i <= eval_bound e hi /\ gamma_off e sub q
    | _ => False
    end
  | AField _ is_struct fi sub =>
    match p with
    | PFld fj :: q => is_struct = true /\ fj = fi /\ gamma_off e sub q
    | PUFld fj :: q => is_struct = false /\ fj = fi /\ gamma_off e sub q
    | _ => False
    end
  end.
