(** * DropinAdapters: invariants of the unverified drop-in adapter boundary

    The Track 1 adapters ([dropin-integration/eva_plugins/]) translate
    Frama-C data to the extracted verified cores and back.  This file
    states and proves the invariants they must satisfy, one section per
    item of [dropin-integration/TCB_AUDIT.md] (line numbers are those of
    the adapters on [main] at the time of Stage 36):
    - G4  [dropin_glue.ml:73-81] [view_of_bits]: sound over-approximation of
          [Addresses.Bits.t], with [project_small_set = None] read as "any
          offset";
    - G1/S1 base interning ([zid], [verified_symbolic_locs.ml:41-59]):
          injective, [NULL] is 0, other bases positive;
    - E5  [verified_equality.ml:329-410] keys of float constants: by bit
          pattern, so equal keys denote equal floats and [+0.0] / [-0.0]
          get distinct keys (CompCert [Floats.Float.of_bits]);
    - S6  [verified_symbolic_locs.ml:392-410] bit-to-byte zones: floor
          division is monotone, so bit-fields are over-approximated;
    - T3/T4 [verified_taint.ml:111-116]: [over] for zones added or tested,
          [under] for zones removed;
    - V1  [verified_sign.ml:195-208] [covers_base]: a base is read from the
          core only when fully covered; otherwise top;
    - FP  [DROPIN_FAST_PATH=1] physical-equality short-circuits: sound from
          reflexivity of inclusion alone;
    - K1/K4 Track 2 [Int_interval] record and [Fval] constructor bijections;
    - K7  [Ival.backward_mult_int_left] hull abstraction (sound; precision
          only);
    - K8  rounding-mode save/restore of [float_shim_stubs.c]. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* G4: view_of_bits                                                          *)
(* ========================================================================= *)

(** Offsets of a base in an [Addresses.Bits.t] map ([Ival.t] restricted to
    what matters here). *)
Inductive offs : Type := OSet (l : list Z) | OItv (lo hi : Z) | OTop.

Definition offs_mem (o : offs) (x : Z) : Prop :=
  match o with OSet l => In x l | OItv lo hi => lo <= x <= hi | OTop => True end.

(** [Addresses.Bits.t]: [Top (Top, _)], [Top (Set s, _)], [Map m]. *)
Inductive bits : Type := BTopAll | BTopSet (bs : list Z) | BMap (m : list (Z * offs)).

Definition bits_mem (a : bits) (b x : Z) : Prop :=
  match a with
  | BTopAll => True
  | BTopSet bs => In b bs
  | BMap m => exists o, In (b, o) m /\ offs_mem o x
  end.

(** [Ival.project_small_set]: exact for finite sets only. *)
Definition project_small_set (o : offs) : option (list Z) :=
  match o with OSet l => Some l | _ => None end.

Inductive view : Type := VTopAll | VTopBases (bs : list Z) | VMap (m : list (Z * option (list Z))).

Definition view_mem (v : view) (b x : Z) : Prop :=
  match v with
  | VTopAll => True
  | VTopBases bs => In b bs
  | VMap m => In (b, None) m \/ exists l, In (b, Some l) m /\ In x l
  end.

Definition view_of_bits (a : bits) : view :=
  match a with
  | BTopAll => VTopAll
  | BTopSet bs => VTopBases bs
  | BMap m => VMap (map (fun p => (fst p, project_small_set (snd p))) m)
  end.

Theorem view_of_bits_sound : forall a b x, bits_mem a b x -> view_mem (view_of_bits a) b x.
Proof.
  intros [|bs|m] b x H; simpl in *; auto.
  destruct H as [o [Hin Hx]].
  destruct o as [l|lo hi|]; simpl in Hx.
  - right. exists l. split; [|exact Hx].
    apply in_map_iff. exists (b, OSet l). split; [reflexivity|exact Hin].
  - left. apply in_map_iff. exists (b, OItv lo hi). split; [reflexivity|exact Hin].
  - left. apply in_map_iff. exists (b, OTop). split; [reflexivity|exact Hin].
Qed.

(** Consumers must read [None] as "any offset": a [None] entry covers every
    offset of its base. *)
Lemma view_none_any_offset : forall m b x, In (b, None) m -> view_mem (VMap m) b x.
Proof. intros m b x H; left; exact H. Qed.

(* ========================================================================= *)
(* G1 / S1: base interning                                                   *)
(* ========================================================================= *)

(** A table of interned bases: [base id -> positive interned id]; 0 is
    [NULL]. Interning appends a fresh identifier. *)
Record itab : Type := { it_map : list (Z * Z); it_next : Z }.

Fixpoint it_find (b : Z) (m : list (Z * Z)) : option Z :=
  match m with [] => None | (k, v) :: r => if Z.eqb k b then Some v else it_find b r end.

Definition null_base : Z := 0.

Definition intern (b : Z) (t : itab) : Z * itab :=
  if Z.eqb b null_base then (0, t)
  else match it_find b (it_map t) with
       | Some v => (v, t)
       | None => (it_next t, {| it_map := (b, it_next t) :: it_map t; it_next := it_next t + 1 |})
       end.

(** Well-formed table: ids are positive, below [it_next], and distinct for
    distinct bases; NULL is never stored. *)
Definition wf_itab (t : itab) : Prop :=
  1 <= it_next t /\
  (forall b v, it_find b (it_map t) = Some v -> b <> null_base /\ 1 <= v < it_next t) /\
  (forall b1 b2 v, it_find b1 (it_map t) = Some v -> it_find b2 (it_map t) = Some v -> b1 = b2).

Definition empty_itab : itab := {| it_map := []; it_next := 1 |}.

Lemma wf_empty : wf_itab empty_itab.
Proof. repeat split; simpl; try lia; discriminate. Qed.

Lemma intern_wf : forall b t, wf_itab t -> wf_itab (snd (intern b t)).
Proof.
  intros b t (Hn & Hr & Hi). unfold intern.
  destruct (Z.eqb_spec b null_base) as [Hb|Hb]; [exact (conj Hn (conj Hr Hi))|].
  destruct (it_find b (it_map t)) as [v0|] eqn:F; [exact (conj Hn (conj Hr Hi))|].
  unfold wf_itab; cbn [snd it_next it_map]. split; [lia|split].
  - intros b' v' H. simpl in H. destruct (Z.eqb_spec b b') as [<-|Hne].
    + injection H as <-. split; [exact Hb|lia].
    + destruct (Hr b' v' H) as [H1 H2]. split; [exact H1|lia].
  - intros b1 b2 v' H1 H2. simpl in H1, H2.
    destruct (Z.eqb_spec b b1) as [E1|E1], (Z.eqb_spec b b2) as [E2|E2]; try congruence.
    + injection H1 as <-. apply Hr in H2. lia.
    + injection H2 as <-. apply Hr in H1. lia.
    + eapply Hi; eauto.
Qed.

Lemma intern_find : forall b t, wf_itab t -> b <> null_base ->
  it_find b (it_map (snd (intern b t))) = Some (fst (intern b t)).
Proof.
  intros b t _ Hb. unfold intern. destruct (Z.eqb_spec b null_base); [contradiction|].
  destruct (it_find b (it_map t)) eqn:F; simpl; [exact F|rewrite Z.eqb_refl; reflexivity].
Qed.

(** Injectivity, NULL = 0, positivity, for any well-formed table. *)
Theorem intern_injective : forall b1 b2 t, wf_itab t ->
  let r1 := intern b1 t in let r2 := intern b2 (snd r1) in
  fst r1 = fst r2 -> b1 = b2.
Proof.
  intros b1 b2 t Hw r1 r2 E. subst r1 r2.
  pose proof (intern_wf b1 t Hw) as Hw1.
  destruct (Z.eqb_spec b1 null_base) as [H1|H1], (Z.eqb_spec b2 null_base) as [H2|H2]; [congruence| | |].
  - exfalso. unfold intern at 1 in E. rewrite (proj2 (Z.eqb_eq _ _) H1) in E. simpl in E.
    pose proof (intern_find b2 _ Hw1 H2) as F. destruct (intern_wf b2 _ Hw1) as (_ & Hr & _).
    destruct (Hr _ _ F) as [_ Hp]. rewrite <- E in Hp. lia.
  - exfalso. unfold intern at 2 in E. rewrite (proj2 (Z.eqb_eq _ _) H2) in E. simpl in E.
    pose proof (intern_find b1 _ Hw H1) as F. destruct Hw1 as (_ & Hr & _).
    destruct (Hr _ _ F) as [_ Hp]. lia.
  - pose proof (intern_find b1 _ Hw H1) as F1.
    pose proof (intern_find b2 _ Hw1 H2) as F2.
    (* b1 is still bound in the second table, to the same id *)
    assert (F1' : it_find b1 (it_map (snd (intern b2 (snd (intern b1 t))))) = Some (fst (intern b1 t))).
    { unfold intern at 1. destruct (Z.eqb_spec b2 null_base); [exact F1|].
      destruct (it_find b2 (it_map (snd (intern b1 t)))) eqn:G; [exact F1|]. simpl.
      destruct (Z.eqb_spec b2 b1) as [->|_]; [rewrite F1 in G; discriminate|exact F1]. }
    destruct (intern_wf b2 _ Hw1) as (_ & _ & Hi). rewrite E in F1'. eapply Hi; eauto.
Qed.

Theorem intern_null_zero : forall t, fst (intern null_base t) = 0.
Proof. intros t; reflexivity. Qed.

Theorem intern_positive : forall b t, wf_itab t -> b <> null_base -> 1 <= fst (intern b t).
Proof.
  intros b t Hw Hb. pose proof (intern_find b t Hw Hb) as F.
  destruct (intern_wf b t Hw) as (_ & Hr & _). apply Hr in F. lia.
Qed.

(* ========================================================================= *)
(* E5: keys of float constants (verified_equality.ml tr_const)              *)
(* ========================================================================= *)

(** A double constant is keyed by its IEEE bit pattern. *)
Definition float_key (f : float) : Z := Int64.unsigned (Float.to_bits f).

Theorem float_key_injective : forall f1 f2, float_key f1 = float_key f2 -> f1 = f2.
Proof.
  intros f1 f2 E. unfold float_key in E.
  rewrite <- (Float.of_to_bits f1), <- (Float.of_to_bits f2).
  f_equal. rewrite <- (Int64.repr_unsigned (Float.to_bits f1)), <- (Int64.repr_unsigned (Float.to_bits f2)).
  rewrite E. reflexivity.
Qed.

(** [+0.0] and [-0.0] compare equal in C but get distinct keys (equality
    issue #117): a key by value would merge them and lose [1/x]. *)
Theorem float_key_signed_zero :
  Float.cmp Ceq Float.zero (Float.neg Float.zero) = true /\
  float_key Float.zero <> float_key (Float.neg Float.zero).
Proof. split; [reflexivity|vm_compute; discriminate]. Qed.

(** Lvalue keys carry the scalar read type: same variable read at two
    types gives two keys. *)
Definition lval_key (vid : Z) (sty : Z) : Z * Z := (vid, sty).

Lemma lval_key_injective : forall v1 t1 v2 t2, lval_key v1 t1 = lval_key v2 t2 -> v1 = v2 /\ t1 = t2.
Proof. intros v1 t1 v2 t2 H; injection H; auto. Qed.

(* ========================================================================= *)
(* S6: bit zones to byte zones                                               *)
(* ========================================================================= *)

Definition byte_itv (lo hi : Z) : Z * Z := (lo / 8, hi / 8).

Theorem bit_to_byte_sound : forall lo hi bit, lo <= bit <= hi ->
  fst (byte_itv lo hi) <= bit / 8 <= snd (byte_itv lo hi).
Proof. intros lo hi bit [H1 H2]; simpl; split; apply Z.div_le_mono; lia. Qed.

(** A bit-field [bit, bit+w) lies in the byte zone of its bit interval. *)
Corollary bitfield_bytes_covered : forall start w k, 0 < w -> 0 <= k < w ->
  fst (byte_itv start (start + w - 1)) <= (start + k) / 8 <= snd (byte_itv start (start + w - 1)).
Proof. intros; apply bit_to_byte_sound; lia. Qed.

(* ========================================================================= *)
(* T3 / T4: taint zones                                                      *)
(* ========================================================================= *)

Inductive zone : Type := ZBot | ZTop | ZItvs (l : list (Z * Z * Z)).

Definition zone_mem (z : zone) (b x : Z) : Prop :=
  match z with
  | ZBot => False | ZTop => True
  | ZItvs l => exists lo hi, In (b, lo, hi) l /\ lo <= x <= hi
  end.

(** [zone_of_mz]: exact when representable, [None] otherwise. *)
Definition over (oz : option zone) : zone := match oz with Some z => z | None => ZTop end.
Definition under (oz : option zone) : zone := match oz with Some z => z | None => ZBot end.

Definition exact_or_none (oz : option zone) (mem : Z -> Z -> Prop) : Prop :=
  match oz with Some z => forall b x, zone_mem z b x <-> mem b x | None => True end.

Theorem over_sound : forall oz mem, exact_or_none oz mem -> forall b x, mem b x -> zone_mem (over oz) b x.
Proof. intros [z|] mem H b x Hm; simpl in *; [apply H; exact Hm|exact I]. Qed.

Theorem under_sound : forall oz mem, exact_or_none oz mem -> forall b x, zone_mem (under oz) b x -> mem b x.
Proof. intros [z|] mem H b x Hm; simpl in *; [apply H; exact Hm|destruct Hm]. Qed.

(* ========================================================================= *)
(* V1: sign covers_base                                                      *)
(* ========================================================================= *)

Record vinfo : Type := { vi_size : Z; vi_typ : Z; vi_tracked : bool; vi_volatile : bool }.

Definition covers_base (env : Z -> option vinfo) (b : Z) (typ : Z) (offsets : option (list Z)) (size : Z)
  : bool :=
  match env b with
  | Some vi => negb (vi_volatile vi) && vi_tracked vi && Z.eqb (vi_typ vi) typ &&
               match offsets with Some [0] => true | _ => false end && Z.eqb (vi_size vi) size
  | None => false
  end.

Inductive sval : Type := STop | SVal (z : Z).

(** A read returns the core's value only on covered bases. *)
Definition sign_read (env : Z -> option vinfo) (core : Z -> option Z) (b typ : Z) (o : option (list Z)) (sz : Z)
  : sval :=
  if covers_base env b typ o sz then match core b with Some v => SVal v | None => STop end else STop.

Theorem sign_read_uncovered_top : forall env core b typ o sz,
  covers_base env b typ o sz = false -> sign_read env core b typ o sz = STop.
Proof. intros; unfold sign_read; rewrite H; reflexivity. Qed.

Theorem covers_base_requirements : forall env b typ o sz, covers_base env b typ o sz = true ->
  exists vi, env b = Some vi /\ vi_volatile vi = false /\ vi_tracked vi = true /\ vi_typ vi = typ /\
             o = Some [0] /\ vi_size vi = sz.
Proof.
  intros env b typ o sz H. unfold covers_base in H. destruct (env b) as [vi|]; [|discriminate].
  exists vi. repeat (apply andb_prop in H as [H ?]).
  destruct (vi_volatile vi); [discriminate|]. split; [reflexivity|split; [reflexivity|]].
  repeat match goal with
         | Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx
         end.
  destruct o as [[|z [|]]|]; try discriminate;
    match goal with Hm : match _ with _ => _ end = true |- _ => idtac | _ => idtac end.
  all: try (destruct (vi_tracked vi); try discriminate).
  all: try (destruct z as [|p|p]; try discriminate).
  all: repeat split; auto.
Qed.

(* ========================================================================= *)
(* FP: DROPIN_FAST_PATH physical-equality short-circuits                     *)
(* ========================================================================= *)

Section FastPath.
  Variable A : Type.
  Variable gamma : A -> Z -> Prop.
  Variable incl : A -> A -> bool.
  Variable join : A -> A -> A.
  (** [phys a b = true] models [a == b]: it implies structural equality. *)
  Variable phys : A -> A -> bool.
  Hypothesis phys_eq : forall a b, phys a b = true -> a = b.
  Hypothesis incl_sound : forall a b, incl a b = true -> forall x, gamma a x -> gamma b x.
  Hypothesis join_sound : forall a b x, gamma a x \/ gamma b x -> gamma (join a b) x.

  Definition fast_incl (fast : bool) (a b : A) : bool := (fast && phys a b) || incl a b.
  Definition fast_join (fast : bool) (a b : A) : A := if fast && phys a b then a else join a b.

  Theorem fast_incl_sound : forall fast a b, fast_incl fast a b = true -> forall x, gamma a x -> gamma b x.
  Proof.
    intros fast a b H x Hx. unfold fast_incl in H. apply orb_prop in H as [H|H].
    - apply andb_prop in H as [_ H]. apply phys_eq in H; subst; exact Hx.
    - eapply incl_sound; eauto.
  Qed.

  Theorem fast_join_sound : forall fast a b x, gamma a x \/ gamma b x -> gamma (fast_join fast a b) x.
  Proof.
    intros fast a b x H. unfold fast_join. destruct (fast && phys a b) eqn:E.
    - apply andb_prop in E as [_ E]. apply phys_eq in E; subst. destruct H; exact H.
    - apply join_sound; exact H.
  Qed.

  (** Same result as the core when its inclusion is reflexive. *)
  Theorem fast_incl_agrees : (forall a, incl a a = true) -> forall fast a b, fast_incl fast a b = incl a b.
  Proof.
    intros Hr fast a b. unfold fast_incl. destruct (fast && phys a b) eqn:E; simpl; [|reflexivity].
    apply andb_prop in E as [_ E]. apply phys_eq in E; subst. rewrite Hr; reflexivity.
  Qed.
End FastPath.

(* ========================================================================= *)
(* K1 / K4: Track 2 kernel conversions                                       *)
(* ========================================================================= *)

Record int_itv_native : Type := { n_min : option Z; n_max : option Z; n_rem : Z; n_modu : Z }.
Record int_itv_core : Type := { c_min : option Z; c_max : option Z; c_rem : Z; c_modu : Z }.

Definition to_core (t : int_itv_native) : int_itv_core :=
  {| c_min := n_min t; c_max := n_max t; c_rem := n_rem t; c_modu := n_modu t |}.
Definition of_core (v : int_itv_core) : int_itv_native :=
  {| n_min := c_min v; n_max := c_max v; n_rem := c_rem v; n_modu := c_modu v |}.

Theorem int_itv_bijection : (forall t, of_core (to_core t) = t) /\ (forall v, to_core (of_core v) = v).
Proof. split; intros []; reflexivity. Qed.

Inductive fval_native : Type := NItv (b e : Z) (nan : bool) | NNaN.
Inductive fval_core : Type := FItv (b e : Z) (nan : bool) | FNaN.

Definition fval_to (v : fval_native) : fval_core :=
  match v with NItv b e n => FItv b e n | NNaN => FNaN end.
Definition fval_of (v : fval_core) : fval_native :=
  match v with FItv b e n => NItv b e n | FNaN => NNaN end.

Theorem fval_bijection : (forall v, fval_of (fval_to v) = v) /\ (forall v, fval_to (fval_of v) = v).
Proof. split; intros []; reflexivity. Qed.

(* ========================================================================= *)
(* K7: backward_mult_int_left hull abstraction                              *)
(* ========================================================================= *)

(** The patch passes the hull [min, max] of a finite set to the core. *)
Definition hull (l : list Z) : option (Z * Z) :=
  match l with
  | [] => None
  | x :: r => Some (fold_left Z.min r x, fold_left Z.max r x)
  end.

Lemma fold_min_le : forall r x y, In y (x :: r) -> fold_left Z.min r x <= y.
Proof.
  induction r as [|a r IH]; intros x y H; simpl in *.
  - destruct H as [->|[]]; lia.
  - destruct H as [->|[->|H]].
    + assert (fold_left Z.min r (Z.min y a) <= Z.min y a) by (apply IH; left; reflexivity). lia.
    + assert (fold_left Z.min r (Z.min x y) <= Z.min x y) by (apply IH; left; reflexivity). lia.
    + apply IH; right; exact H.
Qed.

Lemma fold_max_ge : forall r x y, In y (x :: r) -> y <= fold_left Z.max r x.
Proof.
  induction r as [|a r IH]; intros x y H; simpl in *.
  - destruct H as [->|[]]; lia.
  - destruct H as [->|[->|H]].
    + assert (Z.max y a <= fold_left Z.max r (Z.max y a)) by (apply IH; left; reflexivity). lia.
    + assert (Z.max x y <= fold_left Z.max r (Z.max x y)) by (apply IH; left; reflexivity). lia.
    + apply IH; right; exact H.
Qed.

Theorem hull_sound : forall l y, In y l -> exists lo hi, hull l = Some (lo, hi) /\ lo <= y <= hi.
Proof.
  intros [|x r] y H; [destruct H|]. exists (fold_left Z.min r x), (fold_left Z.max r x).
  split; [reflexivity|split; [apply fold_min_le|apply fold_max_ge]; exact H].
Qed.

(** The hull of a zero-free set may contain 0: the exact
    [contains_zero result] test of native Ival is lost (precision only,
    candidate N3). *)
Theorem hull_loses_zero_freedom : ~ In 0 [-6; 6] /\ hull [-6; 6] = Some (-6, 6).
Proof. split; [simpl; lia|reflexivity]. Qed.

(* ========================================================================= *)
(* K8: rounding-mode save/restore                                            *)
(* ========================================================================= *)

Inductive rmode : Type := RNE | RUP | RDN | RTZ.

(** [enter_round] saves the current mode and sets the requested one;
    [leave_round] restores the saved one; the result is copied after. *)
Definition enter_round (want cur : rmode) : rmode * rmode := (cur, want).
Definition leave_round (saved _cur : rmode) : rmode := saved.

Definition stub (want cur : rmode) (op : rmode -> Z) : Z * rmode :=
  let (saved, m) := enter_round want cur in
  let r := op m in
  (r, leave_round saved m).

Theorem stub_restores_mode : forall want cur op, snd (stub want cur op) = cur.
Proof. reflexivity. Qed.

Theorem stub_runs_in_requested_mode : forall want cur op, fst (stub want cur op) = op want.
Proof. reflexivity. Qed.
