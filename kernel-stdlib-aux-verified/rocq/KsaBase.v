From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.

Open Scope Z_scope.

(** * KsaBase: Shared Formal Verification Primitives for Stage 47 (KernelStdlibAux_core)

    Provides closed, extraction-clean primitives shared across all six verification
    pillars of kernel-stdlib-aux-verified:
      1. KsaVariadic   (ast_transformations/variadic)
      2. KsaAnalysis   (services/analysis + ast_queries/filecheck)
      3. KsaPrinting   (services/ast_printing)
      4. KsaLibcCore   (share/libc core C99 headers & stubs)
      5. KsaLibcMath   (share/libc math/fenv/float/stdatomic/gcc builtins)
      6. KsaLibcPosix  (share/libc POSIX headers & stubs)
*)

(** ** 1. Error and Result Types *)

Inductive ksa_err : Type :=
| KErrNone
| KErrInvalidFormat
| KErrNotAscii
| KErrTypeMismatch
| KErrMissingVar
| KErrOutOfBounds
| KErrContractUnsound
| KErrCrash
| KErrParse
| KErrSyntax
| KErrDomain.

Definition ksa_err_eqb (e1 e2 : ksa_err) : bool :=
  match e1, e2 with
  | KErrNone, KErrNone => true
  | KErrInvalidFormat, KErrInvalidFormat => true
  | KErrNotAscii, KErrNotAscii => true
  | KErrTypeMismatch, KErrTypeMismatch => true
  | KErrMissingVar, KErrMissingVar => true
  | KErrOutOfBounds, KErrOutOfBounds => true
  | KErrContractUnsound, KErrContractUnsound => true
  | KErrCrash, KErrCrash => true
  | KErrParse, KErrParse => true
  | KErrSyntax, KErrSyntax => true
  | KErrDomain, KErrDomain => true
  | _, _ => false
  end.

Theorem ksa_err_eqb_iff : forall e1 e2,
  ksa_err_eqb e1 e2 = true <-> e1 = e2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Inductive ksa_res (A : Type) : Type :=
| KOk : A -> ksa_res A
| KErr : ksa_err -> ksa_res A.

Arguments KOk {A} _.
Arguments KErr {A} _.

Definition ksa_is_ok {A : Type} (r : ksa_res A) : bool :=
  match r with
  | KOk _ => true
  | KErr _ => false
  end.

(** ** 2. Byte Strings and Decidable Integer List Helpers *)

Definition bstring : Type := list Z.

Fixpoint bstring_eqb (s1 s2 : bstring) : bool :=
  match s1, s2 with
  | [], [] => true
  | a :: t1, b :: t2 => Z.eqb a b && bstring_eqb t1 t2
  | _, _ => false
  end.

Theorem bstring_eqb_iff : forall s1 s2,
  bstring_eqb s1 s2 = true <-> s1 = s2.
Proof.
  induction s1 as [| a t1 IH]; intros [| b t2]; simpl.
  - split; reflexivity.
  - split; intro H; discriminate.
  - split; intro H; discriminate.
  - rewrite andb_true_iff, Z.eqb_eq, IH.
    split.
    + intros [-> ->]. reflexivity.
    + intro H. inversion H. auto.
Qed.

Fixpoint z_mem (x : Z) (xs : list Z) : bool :=
  match xs with
  | [] => false
  | y :: ys => Z.eqb x y || z_mem x ys
  end.

Lemma z_mem_iff : forall x xs,
  z_mem x xs = true <-> In x xs.
Proof.
  intros x xs. induction xs as [| y ys IH]; simpl.
  - split; [discriminate | contradiction].
  - rewrite orb_true_iff, Z.eqb_eq, IH.
    split; intros [H | H]; [left; congruence | right; exact H | left; congruence | right; exact H].
Qed.

Fixpoint z_subset (xs ys : list Z) : bool :=
  match xs with
  | [] => true
  | x :: rest => z_mem x ys && z_subset rest ys
  end.

Theorem z_subset_iff : forall xs ys,
  z_subset xs ys = true <-> (forall x, In x xs -> In x ys).
Proof.
  induction xs as [| x rest IH]; intro ys; simpl.
  - split; [intros _ ? H; contradiction | intros _; reflexivity].
  - rewrite andb_true_iff, z_mem_iff, IH.
    split.
    + intros [Hx Hrest] z [<- | Hin]; [exact Hx | exact (Hrest z Hin)].
    + intro H. split; [apply H; left; reflexivity | intros z Hin; apply H; right; exact Hin].
Qed.

(** ** 3. Memory Locations, Byte Ranges, Zones, and Frame Soundness *)

Definition loc_id : Type := Z.

Definition LOC_ERRNO : loc_id := 1.
Definition LOC_STDOUT : loc_id := 2.
Definition LOC_STDERR : loc_id := 3.
Definition LOC_FENV_STATE : loc_id := 4.
Definition LOC_TIMEZONE : loc_id := 5.
Definition LOC_OPTARG : loc_id := 6.
Definition LOC_GLOBAL_HEAP : loc_id := 7.

Record byte_range : Type := mk_byte_range {
  br_base : loc_id;
  br_lo : Z;
  br_hi : Z;
}.

Definition in_byte_range (b off : Z) (r : byte_range) : bool :=
  Z.eqb b (br_base r) && Z.leb (br_lo r) off && Z.ltb off (br_hi r).

Definition zone : Type := list byte_range.

Fixpoint zone_mem (b off : Z) (z : zone) : bool :=
  match z with
  | [] => false
  | r :: rs => in_byte_range b off r || zone_mem b off rs
  end.

Lemma zone_mem_app : forall b off z1 z2,
  zone_mem b off (z1 ++ z2) = zone_mem b off z1 || zone_mem b off z2.
Proof.
  intros b off z1 z2. induction z1 as [| r rs IH]; simpl.
  - reflexivity.
  - rewrite IH, orb_assoc. reflexivity.
Qed.

Definition zone_sub (z1 z2 : zone) : Prop :=
  forall b off, zone_mem b off z1 = true -> zone_mem b off z2 = true.

Definition mem_state : Type := loc_id -> Z -> option Z.

Definition frame_sound (written : zone) (s1 s2 : mem_state) : Prop :=
  forall b off, zone_mem b off written = false -> s2 b off = s1 b off.

Theorem frame_sound_mono : forall actual spec s1 s2,
  zone_sub actual spec ->
  frame_sound actual s1 s2 ->
  frame_sound spec s1 s2.
Proof.
  intros actual spec s1 s2 Hsub Hframe b off Hnot_spec.
  apply Hframe.
  destruct (zone_mem b off actual) eqn:Hact; [| reflexivity].
  specialize (Hsub b off Hact).
  congruence.
Qed.

Theorem zone_sub_refl : forall z, zone_sub z z.
Proof.
  intros z b off H. exact H.
Qed.

Theorem zone_sub_trans : forall z1 z2 z3,
  zone_sub z1 z2 -> zone_sub z2 z3 -> zone_sub z1 z3.
Proof.
  intros z1 z2 z3 H12 H23 b off H.
  apply H23. apply H12. exact H.
Qed.

Theorem zone_sub_app_l : forall z1 z2, zone_sub z1 (z1 ++ z2).
Proof.
  intros z1 z2 b off H.
  rewrite zone_mem_app, H. reflexivity.
Qed.

Theorem zone_sub_app_r : forall z1 z2, zone_sub z2 (z1 ++ z2).
Proof.
  intros z1 z2 b off H.
  rewrite zone_mem_app, H, orb_true_r. reflexivity.
Qed.

(** ** 4. C99 Integer, Float, and Qualifier Descriptors (LP64 x86_64) *)

Inductive c_int_kind : Type :=
| CIKBool
| CIKChar
| CIKSChar
| CIKUChar
| CIKShort
| CIKUShort
| CIKInt
| CIKUInt
| CIKLong
| CIKULong
| CIKLongLong
| CIKULongLong
| CIKInt128
| CIKUInt128.

Definition c_int_signed (k : c_int_kind) : bool :=
  match k with
  | CIKChar | CIKSChar | CIKShort | CIKInt | CIKLong | CIKLongLong | CIKInt128 => true
  | CIKBool | CIKUChar | CIKUShort | CIKUInt | CIKULong | CIKULongLong | CIKUInt128 => false
  end.

Definition c_int_size (k : c_int_kind) : Z :=
  match k with
  | CIKBool | CIKChar | CIKSChar | CIKUChar => 1
  | CIKShort | CIKUShort => 2
  | CIKInt | CIKUInt => 4
  | CIKLong | CIKULong | CIKLongLong | CIKULongLong => 8
  | CIKInt128 | CIKUInt128 => 16
  end.

Definition c_int_bits (k : c_int_kind) : Z :=
  match k with
  | CIKBool => 1
  | _ => 8 * c_int_size k
  end.

Definition c_int_min (k : c_int_kind) : Z :=
  if c_int_signed k then -(Z.pow 2 (c_int_bits k - 1)) else 0.

Definition c_int_max (k : c_int_kind) : Z :=
  match k with
  | CIKBool => 1
  | _ =>
    if c_int_signed k then Z.pow 2 (c_int_bits k - 1) - 1
    else Z.pow 2 (c_int_bits k) - 1
  end.

Definition c_int_in_range (k : c_int_kind) (v : Z) : bool :=
  Z.leb (c_int_min k) v && Z.leb v (c_int_max k).

Theorem c_int_in_range_iff : forall k v,
  c_int_in_range k v = true <-> c_int_min k <= v <= c_int_max k.
Proof.
  intros k v. unfold c_int_in_range.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Definition c_int_promote (k : c_int_kind) : c_int_kind :=
  match k with
  | CIKBool | CIKChar | CIKSChar | CIKUChar | CIKShort | CIKUShort => CIKInt
  | _ => k
  end.

Theorem c_int_promote_size_ge_4 : forall k,
  4 <= c_int_size (c_int_promote k).
Proof.
  intros []; simpl; lia.
Qed.

Inductive c_float_kind : Type :=
| CFKFloat
| CFKDouble
| CFKLongDouble.

Definition c_float_size (k : c_float_kind) : Z :=
  match k with
  | CFKFloat => 4
  | CFKDouble => 8
  | CFKLongDouble => 16
  end.

Record c_qual : Type := mk_c_qual {
  cq_const : bool;
  cq_volatile : bool;
}.

(** ** 5. ACSL Contract Soundness Framework *)

Record behavior_spec (S R : Type) : Type := mk_behavior_spec {
  bhv_assumes : S -> Prop;
  bhv_ensures : S -> S -> R -> Prop;
}.

Arguments mk_behavior_spec {S R} _ _.
Arguments bhv_assumes {S R} _ _.
Arguments bhv_ensures {S R} _ _ _ _.

Record contract_spec (S R : Type) : Type := mk_contract_spec {
  cs_requires : S -> Prop;
  cs_assigns : S -> zone;
  cs_ensures : S -> S -> R -> Prop;
  cs_behaviors : list (behavior_spec S R);
}.

Arguments mk_contract_spec {S R} _ _ _ _.
Arguments cs_requires {S R} _ _.
Arguments cs_assigns {S R} _ _.
Arguments cs_ensures {S R} _ _ _ _.
Arguments cs_behaviors {S R} _.

Definition behaviors_sound {S R : Type}
  (bs : list (behavior_spec S R)) (s s' : S) (r : R) : Prop :=
  Forall (fun b => bhv_assumes b s -> bhv_ensures b s s' r) bs.

Definition contract_sound_rel {S R : Type}
  (step : S -> S -> R -> Prop)
  (c : contract_spec S R) : Prop :=
  forall s s' r,
    cs_requires c s ->
    step s s' r ->
    cs_ensures c s s' r /\ behaviors_sound (cs_behaviors c) s s' r.

Theorem overlapping_contradictory_behaviors_unsound :
  forall (S R : Type) (step : S -> S -> R -> Prop) (c : contract_spec S R)
         (b1 b2 : behavior_spec S R) (s s' : S) (r : R),
    In b1 (cs_behaviors c) ->
    In b2 (cs_behaviors c) ->
    cs_requires c s ->
    step s s' r ->
    bhv_assumes b1 s ->
    bhv_assumes b2 s ->
    (bhv_ensures b1 s s' r -> bhv_ensures b2 s s' r -> False) ->
    ~ contract_sound_rel step c.
Proof.
  intros S R step c b1 b2 s s' r Hin1 Hin2 Hreq Hstep Ha1 Ha2 Hcontra Hsound.
  destruct (Hsound s s' r Hreq Hstep) as [_ Hbs].
  unfold behaviors_sound in Hbs.
  rewrite Forall_forall in Hbs.
  exact (Hcontra (Hbs b1 Hin1 Ha1) (Hbs b2 Hin2 Ha2)).
Qed.

(** ** 6. CFG Primitives *)

Definition node_id : Type := Z.
Definition cfg_edge : Type := (node_id * node_id)%type.

Fixpoint cfg_succs (edges : list cfg_edge) (u : node_id) : list node_id :=
  match edges with
  | [] => []
  | (a, b) :: rest =>
    if Z.eqb a u then b :: cfg_succs rest u else cfg_succs rest u
  end.

Lemma cfg_succs_in_iff : forall edges u v,
  In v (cfg_succs edges u) <-> In (u, v) edges.
Proof.
  induction edges as [| [a b] rest IH]; intros u v; simpl.
  - split; contradiction.
  - destruct (Z.eqb a u) eqn:Heq.
    + apply Z.eqb_eq in Heq. subst a. simpl. rewrite IH.
      split; intros [H | H]; [left; congruence | right; exact H | left; inversion H; reflexivity | right; exact H].
    + apply Z.eqb_neq in Heq. rewrite IH.
      split; intro H; [right; exact H | destruct H as [H | H]; [inversion H; congruence | exact H]].
Qed.

Inductive cfg_path (edges : list cfg_edge) : node_id -> node_id -> list node_id -> Prop :=
| CFGPathRefl : forall u, cfg_path edges u u [u]
| CFGPathStep : forall u v w p,
    In (u, v) edges ->
    cfg_path edges v w p ->
    cfg_path edges u w (u :: p).

Theorem cfg_path_start_in : forall edges u w p,
  cfg_path edges u w p -> In u p.
Proof.
  intros edges u w p H. destruct H; simpl; left; reflexivity.
Qed.

Theorem cfg_path_end_in : forall edges u w p,
  cfg_path edges u w p -> In w p.
Proof.
  intros edges u w p H. induction H; simpl; [left; reflexivity | right; exact IHcfg_path].
Qed.
