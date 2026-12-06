(** * MemExecContract: Abstract Domain MemExec Soundness Contract.

    Formalizes the exact semantic contract a domain
    [(D, gamma, relate, filter, reuse, eqb)] must satisfy for Frama-C
    Eva [Mem_exec] interprocedural call caching to be sound:
    1. Concrete store agreement, splicing, and call frame separation.
    2. Sorted base-set lattice [base_set_lat] over [ModelVerified].
    3. [MemExecDomain] operations and [memexec_domain_contract].
    4. Product domain preservation ([Domain_product], [domain_product.ml])
       and formal theorem proving 1-step [relate] is insufficient across
       two relational domains. *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Concrete stores, agreement, and call frame separation          *)
(** ========================================================================= *)

Definition store (V : Type) : Type := base_id -> V.

Definition agree_on {V : Type} (P : base_id -> Prop) (s1 s2 : store V) : Prop :=
  forall b, P b -> s1 b = s2 b.

Definition mem_list (l : list base_id) (b : base_id) : Prop := In b l.

Definition mem_list_b (l : list base_id) (b : base_id) : bool :=
  existsb (Z.eqb b) l.

Lemma mem_list_b_spec : forall l b,
  mem_list_b l b = true <-> mem_list l b.
Proof.
  intros l b. unfold mem_list_b, mem_list. apply existsb_eqb_iff.
Qed.

Lemma mem_list_b_false : forall l b,
  mem_list_b l b = false <-> ~ mem_list l b.
Proof.
  intros l b. unfold mem_list_b, mem_list. apply existsb_eqb_false.
Qed.

Definition splice_store {V : Type} (B : list base_id) (s_in s_out : store V) : store V :=
  fun b => if mem_list_b B b then s_in b else s_out b.

Lemma splice_store_in : forall V B (s1 s2 : store V) b,
  mem_list B b -> splice_store B s1 s2 b = s1 b.
Proof.
  intros V B s1 s2 b Hb. unfold splice_store.
  apply mem_list_b_spec in Hb. rewrite Hb. reflexivity.
Qed.

Lemma splice_store_out : forall V B (s1 s2 : store V) b,
  ~ mem_list B b -> splice_store B s1 s2 b = s2 b.
Proof.
  intros V B s1 s2 b Hb. unfold splice_store.
  apply mem_list_b_false in Hb. rewrite Hb. reflexivity.
Qed.

Lemma agree_on_refl : forall V P (s : store V), agree_on P s s.
Proof. intros V P s b _. reflexivity. Qed.

Lemma agree_on_sym : forall V P (s1 s2 : store V),
  agree_on P s1 s2 -> agree_on P s2 s1.
Proof. intros V P s1 s2 H b Hb. symmetry. exact (H b Hb). Qed.

Lemma agree_on_trans : forall V P (s1 s2 s3 : store V),
  agree_on P s1 s2 -> agree_on P s2 s3 -> agree_on P s1 s3.
Proof.
  intros V P s1 s2 s3 H12 H23 b Hb.
  transitivity (s2 b); [exact (H12 b Hb) | exact (H23 b Hb)].
Qed.

Lemma agree_on_mono : forall V (P Q : base_id -> Prop) (s1 s2 : store V),
  (forall b, P b -> Q b) -> agree_on Q s1 s2 -> agree_on P s1 s2.
Proof.
  intros V P Q s1 s2 Hsub Hag b Hb. exact (Hag b (Hsub b Hb)).
Qed.

(** Concrete frame separation for a call semantics [sem]:
    - Bases outside [W] are never modified by [sem].
    - Any execution from [s2] can be matched from any [s1] agreeing with
      [s2] on [R], producing identical final values on [W]. *)
Definition frame_separated {V A : Type}
  (R W : base_id -> Prop)
  (sem : A -> store V -> store V -> Prop) : Prop :=
  forall a s1 s2 s2',
    agree_on R s1 s2 ->
    sem a s2 s2' ->
    agree_on (fun b => ~ W b) s2 s2' /\
    exists s1', sem a s1 s1' /\ agree_on W s1' s2'.

(** Strong / sure-write refinement: bases in [U] are unconditionally
    overwritten (every bit is replaced independently of pre-state). *)
Definition sure_write {V A : Type}
  (U R W : base_id -> Prop)
  (sem : A -> store V -> store V -> Prop) : Prop :=
  (forall b, U b -> W b) /\
  frame_separated (fun b => R b \/ (W b /\ ~ U b)) W sem.

Theorem sure_write_implies_frame_separated : forall V A U R W
  (sem : A -> store V -> store V -> Prop),
  sure_write U R W sem ->
  frame_separated (fun b => R b \/ (W b /\ ~ U b)) W sem.
Proof.
  intros V A U R W sem [_ H]. exact H.
Qed.

(** ========================================================================= *)
(** Section 2: Base-set lattice [base_set_lat] ([Base.SetLattice])            *)
(** ========================================================================= *)

Inductive base_set_lat : Type :=
| BSLTop
| BSLSet (l : list base_id).

Definition wf_bsl (s : base_set_lat) : Prop :=
  match s with
  | BSLTop => True
  | BSLSet l => CvalTypes.sorted_strict l /\ Forall (fun b => 0 <= b) l
  end.

Definition bsl_empty : base_set_lat := BSLSet [].

Definition bsl_inject (l : list base_id) : base_set_lat := BSLSet l.

Definition bsl_mem (b : base_id) (s : base_set_lat) : Prop :=
  match s with
  | BSLTop => 0 <= b
  | BSLSet l => In b l
  end.

Definition bsl_join (s1 s2 : base_set_lat) : base_set_lat :=
  match s1, s2 with
  | BSLTop, _ | _, BSLTop => BSLTop
  | BSLSet l1, BSLSet l2 => BSLSet (ls_union l1 l2)
  end.

Definition bsl_is_included (s1 s2 : base_set_lat) : bool :=
  match s1, s2 with
  | _, BSLTop => true
  | BSLTop, BSLSet _ => false
  | BSLSet l1, BSLSet l2 => forallb (fun b => existsb (Z.eqb b) l2) l1
  end.

Lemma wf_bsl_set_iff : forall l,
  wf_bsl (BSLSet l) <-> CvalTypes.sorted_strict l /\ forall b, In b l -> 0 <= b.
Proof.
  intros l. simpl. rewrite Forall_forall. tauto.
Qed.

Lemma bsl_empty_wf : wf_bsl bsl_empty.
Proof.
  apply wf_bsl_set_iff. split; [exact I | intros b []].
Qed.

Lemma bsl_join_wf : forall s1 s2,
  wf_bsl s1 -> wf_bsl s2 -> wf_bsl (bsl_join s1 s2).
Proof.
  intros [| l1] [| l2] H1 H2; simpl; try exact I.
  apply wf_bsl_set_iff in H1. apply wf_bsl_set_iff in H2. apply wf_bsl_set_iff.
  destruct H1 as [S1 P1]. destruct H2 as [S2 P2].
  split; [apply ls_union_sorted; assumption |].
  intros b Hb. apply ls_union_in in Hb; [| exact S1 | exact S2].
  destruct Hb as [Hb | Hb]; [apply P1 | apply P2]; exact Hb.
Qed.

Lemma bsl_join_mem : forall s1 s2 b,
  wf_bsl s1 -> wf_bsl s2 ->
  (bsl_mem b (bsl_join s1 s2) <-> bsl_mem b s1 \/ bsl_mem b s2).
Proof.
  intros [| l1] [| l2] b H1 H2; simpl.
  - tauto.
  - apply wf_bsl_set_iff in H2. split; [tauto | intros [Hb | Hb]; [exact Hb | apply (proj2 H2 _ Hb)]].
  - apply wf_bsl_set_iff in H1. split; [tauto | intros [Hb | Hb]; [apply (proj2 H1 _ Hb) | exact Hb]].
  - apply wf_bsl_set_iff in H1. apply wf_bsl_set_iff in H2.
    apply ls_union_in; [exact (proj1 H1) | exact (proj1 H2)].
Qed.

Theorem bsl_is_included_sound : forall s1 s2 b,
  wf_bsl s1 ->
  bsl_is_included s1 s2 = true ->
  bsl_mem b s1 ->
  bsl_mem b s2.
Proof.
  intros [| l1] [| l2] b H1 Hi Hb; simpl in *; try discriminate; try exact Hb.
  - apply wf_bsl_set_iff in H1. exact (proj2 H1 b Hb).
  - rewrite forallb_forall in Hi. apply existsb_eqb_iff. apply Hi. exact Hb.
Qed.

Lemma bsl_is_included_set_iff : forall l1 l2,
  bsl_is_included (BSLSet l1) (BSLSet l2) = true <->
  (forall b, In b l1 -> In b l2).
Proof.
  intros l1 l2. simpl. rewrite forallb_forall. split.
  - intros H b Hb. apply existsb_eqb_iff. apply H. exact Hb.
  - intros H b Hb. apply existsb_eqb_iff. apply H. exact Hb.
Qed.

Theorem bsl_join_included_iff : forall s1 s2 l,
  wf_bsl s1 -> wf_bsl s2 ->
  (bsl_is_included (bsl_join s1 s2) (BSLSet l) = true <->
   bsl_is_included s1 (BSLSet l) = true /\
   bsl_is_included s2 (BSLSet l) = true).
Proof.
  intros [| l1] [| l2] l H1 H2; simpl;
    try (split; [intros H; discriminate | intros [Ha Hb]; discriminate]).
  apply wf_bsl_set_iff in H1. apply wf_bsl_set_iff in H2.
  rewrite !forallb_forall. split.
  - intros H. split; intros b Hb; apply H;
      apply ls_union_in; [exact (proj1 H1) | exact (proj1 H2) | left; exact Hb |
                          exact (proj1 H1) | exact (proj1 H2) | right; exact Hb].
  - intros [Ha Hb] b Hmem.
    apply ls_union_in in Hmem; [| exact (proj1 H1) | exact (proj1 H2)].
    destruct Hmem as [Hmem | Hmem]; [apply Ha | apply Hb]; exact Hmem.
Qed.

(** ========================================================================= *)
(** Section 3: Abstract Domain MemExec Contract                               *)
(** ========================================================================= *)

Record memexec_domain (D V : Type) : Type := mk_memexec_domain {
  md_wf : D -> Prop;
  md_gamma : D -> store V -> Prop;
  md_relate : list base_id -> D -> base_set_lat;
  md_filter : list base_id -> D -> D;
  md_reuse : list base_id -> D -> D -> D;
  md_eqb : D -> D -> bool
}.

Arguments mk_memexec_domain {D V} _ _ _ _ _ _.
Arguments md_wf {D V} _ _.
Arguments md_gamma {D V} _ _ _.
Arguments md_relate {D V} _ _ _.
Arguments md_filter {D V} _ _ _.
Arguments md_reuse {D V} _ _ _ _.
Arguments md_eqb {D V} _ _ _.

(** Semantic contract required for [Mem_exec] caching to be sound:
    - [mc_gamma_ext]: concretization depends only on pointwise store values.
    - [mc_eqb_sound]: equality check preserves concretization.
    - [mc_relate_wf]: [md_relate] returns a well-formed base-set lattice.
    - [mc_filter_wf]: [md_filter] preserves domain well-formedness.
    - [mc_reuse_wf]: [md_reuse] preserves domain well-formedness.
    - [mc_filter_sound]: projection to [B] over-approximates [d].
    - [mc_relate_filter_closed]: if [B] is [relate]-closed in [d1] and
      [filter B d1] equals [filter B d2], any store in [gamma d2] can be
      matched by a store in [gamma d1] agreeing on [B].
    - [mc_relate_separable]: if [B] is [relate]-closed in [d], [gamma d]
      respects splicing between a store in [gamma d] on [B] and any store
      in [gamma d] outside [B].
    - [mc_reuse_sound]: splicing a cached output (filtered to [O]) into
      [cur] on write footprint [W <= O] when [B <= O] and [B] is
      [relate]-closed in [cur] yields a sound over-approximation of the
      concrete post-store. *)
Record memexec_contract {D V : Type} (dom : memexec_domain D V) : Prop := mk_memexec_contract {
  mc_gamma_ext : forall d s1 s2,
    (forall b, s1 b = s2 b) ->
    md_gamma dom d s1 -> md_gamma dom d s2;
  mc_eqb_sound : forall d1 d2,
    md_wf dom d1 -> md_wf dom d2 ->
    md_eqb dom d1 d2 = true ->
    forall s, md_gamma dom d1 s <-> md_gamma dom d2 s;
  mc_relate_wf : forall B d,
    md_wf dom d -> CvalTypes.sorted_strict B ->
    wf_bsl (md_relate dom B d);
  mc_filter_wf : forall B d,
    md_wf dom d -> CvalTypes.sorted_strict B ->
    md_wf dom (md_filter dom B d);
  mc_reuse_wf : forall O cur prev_out,
    md_wf dom cur -> md_wf dom prev_out -> CvalTypes.sorted_strict O ->
    md_wf dom (md_reuse dom O cur prev_out);
  mc_filter_sound : forall B d s,
    md_wf dom d -> CvalTypes.sorted_strict B ->
    md_gamma dom d s -> md_gamma dom (md_filter dom B d) s;
  mc_relate_filter_closed : forall B d1 s2,
    md_wf dom d1 -> CvalTypes.sorted_strict B ->
    bsl_is_included (md_relate dom B d1) (BSLSet B) = true ->
    md_gamma dom (md_filter dom B d1) s2 ->
    exists s1, md_gamma dom d1 s1 /\ agree_on (mem_list B) s1 s2;
  mc_relate_separable : forall B d s_in s_out,
    md_wf dom d -> CvalTypes.sorted_strict B ->
    bsl_is_included (md_relate dom B d) (BSLSet B) = true ->
    md_gamma dom d s_in ->
    md_gamma dom d s_out ->
    md_gamma dom d (splice_store B s_in s_out);
  mc_reuse_sound : forall B O W cur prev_out s_in s_prev s_out,
    md_wf dom cur -> md_wf dom prev_out ->
    CvalTypes.sorted_strict B -> CvalTypes.sorted_strict O ->
    (forall b, In b B -> In b O) ->
    (forall b, W b -> In b O) ->
    bsl_is_included (md_relate dom B cur) (BSLSet B) = true ->
    md_gamma dom cur s_in ->
    md_gamma dom (md_filter dom O prev_out) s_prev ->
    agree_on (mem_list O) s_prev s_out ->
    agree_on (fun b => ~ W b) s_in s_out ->
    md_gamma dom (md_reuse dom O cur prev_out) s_out
}.

Arguments mc_gamma_ext {D V dom} _.
Arguments mc_eqb_sound {D V dom} _.
Arguments mc_relate_wf {D V dom} _.
Arguments mc_filter_wf {D V dom} _.
Arguments mc_reuse_wf {D V dom} _.
Arguments mc_filter_sound {D V dom} _.
Arguments mc_relate_filter_closed {D V dom} _.
Arguments mc_relate_separable {D V dom} _.
Arguments mc_reuse_sound {D V dom} _.

(** ========================================================================= *)
(** Section 4: Product Domain Preservation ([Domain_product])                 *)
(** ========================================================================= *)

Definition prod_wf {D1 D2 V : Type}
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V) (p : D1 * D2) : Prop :=
  md_wf d1 (fst p) /\ md_wf d2 (snd p).

Definition prod_gamma {D1 D2 V : Type}
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V) (p : D1 * D2) (s : store V) : Prop :=
  md_gamma d1 (fst p) s /\ md_gamma d2 (snd p) s.

Definition prod_relate {D1 D2 V : Type}
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  (B : list base_id) (p : D1 * D2) : base_set_lat :=
  bsl_join (md_relate d1 B (fst p)) (md_relate d2 B (snd p)).

Definition prod_filter {D1 D2 V : Type}
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  (B : list base_id) (p : D1 * D2) : D1 * D2 :=
  (md_filter d1 B (fst p), md_filter d2 B (snd p)).

Definition prod_reuse {D1 D2 V : Type}
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  (O : list base_id) (cur prev_out : D1 * D2) : D1 * D2 :=
  (md_reuse d1 O (fst cur) (fst prev_out),
   md_reuse d2 O (snd cur) (snd prev_out)).

Definition prod_eqb {D1 D2 V : Type}
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  (p1 p2 : D1 * D2) : bool :=
  md_eqb d1 (fst p1) (fst p2) && md_eqb d2 (snd p1) (snd p2).

Definition product_domain {D1 D2 V : Type}
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  : memexec_domain (D1 * D2) V :=
  mk_memexec_domain
    (prod_wf d1 d2)
    (prod_gamma d1 d2)
    (prod_relate d1 d2)
    (prod_filter d1 d2)
    (prod_reuse d1 d2)
    (prod_eqb d1 d2).

Theorem prod_filter_sound : forall D1 D2 V
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  (C1 : memexec_contract d1) (C2 : memexec_contract d2)
  B p s,
  prod_wf d1 d2 p -> CvalTypes.sorted_strict B ->
  prod_gamma d1 d2 p s ->
  prod_gamma d1 d2 (prod_filter d1 d2 B p) s.
Proof.
  intros D1 D2 V d1 d2 C1 C2 B [a b] s [Wa Wb] HB [Ga Gb].
  split.
  - exact (mc_filter_sound C1 B a s Wa HB Ga).
  - exact (mc_filter_sound C2 B b s Wb HB Gb).
Qed.

Theorem prod_reuse_sound : forall D1 D2 V
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  (C1 : memexec_contract d1) (C2 : memexec_contract d2)
  B O W cur prev_out s_in s_prev s_out,
  prod_wf d1 d2 cur -> prod_wf d1 d2 prev_out ->
  CvalTypes.sorted_strict B -> CvalTypes.sorted_strict O ->
  (forall b, In b B -> In b O) ->
  (forall b, W b -> In b O) ->
  bsl_is_included (prod_relate d1 d2 B cur) (BSLSet B) = true ->
  prod_gamma d1 d2 cur s_in ->
  prod_gamma d1 d2 (prod_filter d1 d2 O prev_out) s_prev ->
  agree_on (mem_list O) s_prev s_out ->
  agree_on (fun b => ~ W b) s_in s_out ->
  prod_gamma d1 d2 (prod_reuse d1 d2 O cur prev_out) s_out.
Proof.
  intros D1 D2 V d1 d2 C1 C2 B O W [c1 c2] [p1 p2] s_in s_prev s_out
    [Wc1 Wc2] [Wp1 Wp2] HB HO Hsub Hout Hrel [Gin1 Gin2] [Gpr1 Gpr2] HagW HagF.
  unfold prod_relate in Hrel. simpl in Hrel.
  apply bsl_join_included_iff in Hrel;
    [| exact (mc_relate_wf C1 B c1 Wc1 HB) | exact (mc_relate_wf C2 B c2 Wc2 HB)].
  destruct Hrel as [Hrel1 Hrel2].
  split.
  - exact (mc_reuse_sound C1 B O W c1 p1 s_in s_prev s_out
             Wc1 Wp1 HB HO Hsub Hout Hrel1 Gin1 Gpr1 HagW HagF).
  - exact (mc_reuse_sound C2 B O W c2 p2 s_in s_prev s_out
             Wc2 Wp2 HB HO Hsub Hout Hrel2 Gin2 Gpr2 HagW HagF).
Qed.

(** Cross-domain match soundness for [Domain_product]:
    requires that the cached pair [p1 = (a1, b1)] has a joint concrete
    realization [s0] (i.e. the product state is non-bottom). *)
Theorem product_relate_filter_closed_sound : forall D1 D2 V
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V)
  (C1 : memexec_contract d1) (C2 : memexec_contract d2)
  B p1 s0 s2,
  prod_wf d1 d2 p1 -> CvalTypes.sorted_strict B ->
  prod_gamma d1 d2 p1 s0 ->
  bsl_is_included (prod_relate d1 d2 B p1) (BSLSet B) = true ->
  prod_gamma d1 d2 (prod_filter d1 d2 B p1) s2 ->
  exists s1, prod_gamma d1 d2 p1 s1 /\ agree_on (mem_list B) s1 s2.
Proof.
  intros D1 D2 V d1 d2 C1 C2 B [a1 b1] s0 s2
    [Wa1 Wb1] HB [G0a G0b] Hrel [G2a G2b].
  unfold prod_relate in Hrel. simpl in Hrel.
  apply bsl_join_included_iff in Hrel;
    [| exact (mc_relate_wf C1 B a1 Wa1 HB) | exact (mc_relate_wf C2 B b1 Wb1 HB)].
  destruct Hrel as [Hrel1 Hrel2].
  destruct (mc_relate_filter_closed C1 B a1 s2 Wa1 HB Hrel1 G2a)
    as [s1a [Gs1a Hag1]].
  destruct (mc_relate_filter_closed C2 B b1 s2 Wb1 HB Hrel2 G2b)
    as [s1b [Gs1b Hag2]].
  exists (splice_store B s2 s0). split.
  - split.
    + apply (mc_gamma_ext C1 a1 (splice_store B s1a s0) (splice_store B s2 s0)).
      * intros b. unfold splice_store.
        destruct (mem_list_b B b) eqn:Eb; [| reflexivity].
        apply mem_list_b_spec in Eb. exact (Hag1 b Eb).
      * exact (mc_relate_separable C1 B a1 s1a s0 Wa1 HB Hrel1 Gs1a G0a).
    + apply (mc_gamma_ext C2 b1 (splice_store B s1b s0) (splice_store B s2 s0)).
      * intros b. unfold splice_store.
        destruct (mem_list_b B b) eqn:Eb; [| reflexivity].
        apply mem_list_b_spec in Eb. exact (Hag2 b Eb).
      * exact (mc_relate_separable C2 B b1 s1b s0 Wb1 HB Hrel2 Gs1b G0b).
  - intros b Hb. apply splice_store_in. exact Hb.
Qed.

(** Full contract preservation when every well-formed product state is
    non-empty (realizable). *)
Theorem product_memexec_contract_preserved : forall D1 D2 V
  (d1 : memexec_domain D1 V) (d2 : memexec_domain D2 V),
  memexec_contract d1 ->
  memexec_contract d2 ->
  (forall p, prod_wf d1 d2 p -> exists s0, prod_gamma d1 d2 p s0) ->
  memexec_contract (product_domain d1 d2).
Proof.
  intros D1 D2 V d1 d2 C1 C2 Hnonempty.
  constructor; simpl.
  - intros [a b] s1 s2 Hext [Ga Gb]. split.
    + exact (mc_gamma_ext C1 a s1 s2 Hext Ga).
    + exact (mc_gamma_ext C2 b s1 s2 Hext Gb).
  - intros [a1 b1] [a2 b2] [Wa1 Wb1] [Wa2 Wb2] Heq s.
    unfold prod_eqb in Heq. simpl in Heq.
    apply andb_true_iff in Heq. destruct Heq as [Heq1 Heq2].
    unfold prod_gamma. simpl.
    rewrite (mc_eqb_sound C1 a1 a2 Wa1 Wa2 Heq1 s).
    rewrite (mc_eqb_sound C2 b1 b2 Wb1 Wb2 Heq2 s).
    tauto.
  - intros B [a b] [Wa Wb] HB.
    apply bsl_join_wf; [exact (mc_relate_wf C1 B a Wa HB) | exact (mc_relate_wf C2 B b Wb HB)].
  - intros B [a b] [Wa Wb] HB. split.
    + exact (mc_filter_wf C1 B a Wa HB).
    + exact (mc_filter_wf C2 B b Wb HB).
  - intros O [c1 c2] [p1 p2] [Wc1 Wc2] [Wp1 Wp2] HO. split.
    + exact (mc_reuse_wf C1 O c1 p1 Wc1 Wp1 HO).
    + exact (mc_reuse_wf C2 O c2 p2 Wc2 Wp2 HO).
  - intros B [a b] s [Wa Wb] HB [Ga Gb].
    exact (prod_filter_sound D1 D2 V d1 d2 C1 C2 B (a, b) s (conj Wa Wb) HB (conj Ga Gb)).
  - intros B p1 s2 W1 HB Hrel G2.
    destruct (Hnonempty p1 W1) as [s0 Gs0].
    exact (product_relate_filter_closed_sound D1 D2 V d1 d2 C1 C2 B p1 s0 s2
             W1 HB Gs0 Hrel G2).
  - intros B [a b] s_in s_out [Wa Wb] HB Hrel [Gin1 Gin2] [Gout1 Gout2].
    unfold prod_relate in Hrel. simpl in Hrel.
    apply bsl_join_included_iff in Hrel;
      [| exact (mc_relate_wf C1 B a Wa HB) | exact (mc_relate_wf C2 B b Wb HB)].
    destruct Hrel as [Hrel1 Hrel2].
    split.
    + exact (mc_relate_separable C1 B a s_in s_out Wa HB Hrel1 Gin1 Gout1).
    + exact (mc_relate_separable C2 B b s_in s_out Wb HB Hrel2 Gin2 Gout2).
  - intros B O W cur prev_out s_in s_prev s_out
      Wc Wp HB HO Hsub Hout Hrel Gin Gpr HagW HagF.
    exact (prod_reuse_sound D1 D2 V d1 d2 C1 C2 B O W cur prev_out s_in s_prev s_out
             Wc Wp HB HO Hsub Hout Hrel Gin Gpr HagW HagF).
Qed.

(** ========================================================================= *)
(** Section 5: Why 1-Step Product [relate] Breaks Soundness                   *)
(** ========================================================================= *)

(** Concrete 2-component example:
    - Domain 1 stores [x = y] (bases 1 and 2).
    - Domain 2 stores [y = z] (bases 2 and 3).
    Starting from [B = [1]], 1-step [prod_relate [1]] returns [[1; 2]],
    omitting [3] even though [x = z] holds transitively across the
    product!  Hence two states agreeing on [[1; 2]] can still disagree on
    the transitive closure [[1; 2; 3]] (and if the cached run also
    requires [y = z] with [z = 0] vs [z = 1], [x = 0] cannot match [x = 1]). *)
Definition ex_d1_relate (B : list base_id) (_ : unit) : base_set_lat :=
  if mem_list_b B 1 || mem_list_b B 2 then BSLSet [1; 2] else bsl_empty.

Definition ex_d2_relate (B : list base_id) (_ : unit) : base_set_lat :=
  if mem_list_b B 2 || mem_list_b B 3 then BSLSet [2; 3] else bsl_empty.

Definition ex_prod_relate_1step (B : list base_id) : base_set_lat :=
  bsl_join (ex_d1_relate B tt) (ex_d2_relate B tt).

Theorem product_one_step_relate_insufficient :
  bsl_is_included (ex_prod_relate_1step [1]) (BSLSet [1; 2]) = true /\
  ~ bsl_mem 3 (ex_prod_relate_1step [1]) /\
  bsl_mem 3 (bsl_join (BSLSet [1]) (ex_prod_relate_1step [1; 2])).
Proof.
  vm_compute. split; [reflexivity | split; [lia | right; right; left; reflexivity]].
Qed.
