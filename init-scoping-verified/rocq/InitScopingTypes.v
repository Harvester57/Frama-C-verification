(** * InitScopingTypes: core types, abstract memory, and invariants of [InitScoping_core].

    Foundation for formally verifying Frama-C 34.0~beta Eva's program
    initialization ([initialization.ml], [cvalue_init.ml]), [-lib-entry]
    abstract state construction, and escaping-local scoping
    ([locals_scoping.ml], [cvalue_domain.ml]).

    Composes directly on top of the verified sibling theories:
    - [IvalVerified.IvalSpec]: integer congruence intervals;
    - [OffsetmapVerified.VOrUninit]: initialized/escaping value flags ([v_flags]);
    - [CvalueVerified.CvalTypes], [CvalSpec], [CvalLattice], [CvalOffsetmapBridge]:
      base identifiers, base sets, [cval] (integers, floats, pointers, garbled
      mixes), and [cval_or_uninit] ([V_Or_Uninitialized]);
    - [ModelVerified.ModelTypes]: strictly sorted association maps keyed by [Z].

    Conventions (aligned with upstream [coq-compcert.3.18] and [ModelCompCertBridge]):
    - [base_id := Z]: [0] is [NULL], and [b > 0] maps to CompCert block [Z.to_pos b];
    - byte offsets and object sizes are in bytes ([Z]); bitfield offsets are in bits;
    - endianness is parameterized by [le : bool] ([true] = Little-Endian,
      [false] = Big-Endian);
    - every type is non-dependent so OCaml extraction produces zero [Obj.magic]
      and zero [assert false]. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes.

Import ListNotations.
Local Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Base identifiers, base sets, and small cardinal                *)
(** ========================================================================= *)

Definition init_sc : Z := CvalTypes.default_small_cardinal.

Definition base_id : Type := CvalTypes.base_id.
Definition base_null : base_id := CvalTypes.base_null.
Definition base_set : Type := CvalTypes.base_set.

Definition bs_empty : base_set := CvalTypes.BSFin [].

Definition bs_singleton (b : base_id) : base_set :=
  if Z.ltb 0 b then CvalTypes.BSFin [b] else CvalTypes.BSFin [].

Definition bs_mem_b (b : base_id) (s : base_set) : bool :=
  match s with
  | CvalTypes.BSTop => Z.ltb 0 b
  | CvalTypes.BSFin l => CvalSpec.sorted_mem_b b l
  end.

Definition bs_union (s1 s2 : base_set) : base_set :=
  match s1, s2 with
  | CvalTypes.BSTop, _ | _, CvalTypes.BSTop => CvalTypes.BSTop
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 =>
      CvalTypes.BSFin (CvalSpec.sorted_union l1 l2)
  end.

Definition bs_add (b : base_id) (s : base_set) : base_set :=
  if Z.ltb 0 b then
    match s with
    | CvalTypes.BSTop => CvalTypes.BSTop
    | CvalTypes.BSFin l => CvalTypes.BSFin (CvalSpec.sorted_insert b l)
    end
  else s.

Definition bs_remove_list (rm : list base_id) (s : base_set) : base_set :=
  match s with
  | CvalTypes.BSTop => CvalTypes.BSTop
  | CvalTypes.BSFin l =>
      CvalTypes.BSFin (fold_right CvalSpec.sorted_remove l rm)
  end.

Definition bs_of_list (l : list base_id) : base_set :=
  fold_right bs_add bs_empty l.

Definition bs_inter_nonempty (s1 s2 : base_set) : bool :=
  match s1, s2 with
  | CvalTypes.BSTop, CvalTypes.BSTop => true
  | CvalTypes.BSTop, CvalTypes.BSFin l => negb (match l with [] => true | _ => false end)
  | CvalTypes.BSFin l, CvalTypes.BSTop => negb (match l with [] => true | _ => false end)
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 =>
      match CvalSpec.sorted_inter l1 l2 with
      | [] => false
      | _ :: _ => true
      end
  end.

Lemma bs_mem_b_spec : forall b s,
  CvalTypes.wf_base_set s ->
  bs_mem_b b s = true <-> CvalTypes.base_set_mem b s.
Proof.
  intros b [| l] Hwf; simpl in *.
  - destruct (Z.ltb_spec 0 b); split; intro H0; try lia; try discriminate; reflexivity.
  - destruct Hwf as [Hsort _]. apply CvalSpec.sorted_mem_b_iff. exact Hsort.
Qed.

Lemma bs_empty_wf : CvalTypes.wf_base_set bs_empty.
Proof. split; [exact I | constructor]. Qed.

Lemma bs_singleton_wf : forall b, CvalTypes.wf_base_set (bs_singleton b).
Proof.
  intros b. unfold bs_singleton. destruct (Z.ltb_spec 0 b).
  - split; [exact I | constructor; [lia | constructor]].
  - exact bs_empty_wf.
Qed.

Lemma bs_add_wf : forall b s,
  CvalTypes.wf_base_set s -> CvalTypes.wf_base_set (bs_add b s).
Proof.
  intros b [| l] Hwf; unfold bs_add; destruct (Z.ltb_spec 0 b); try exact Hwf.
  destruct Hwf as [Hsort Hpos]. split.
  - apply CvalSpec.sorted_insert_sorted. exact Hsort.
  - apply Forall_forall. intros z Hz.
    rewrite CvalSpec.sorted_insert_In in Hz.
    destruct Hz as [-> | Hin]; [exact H |].
    rewrite Forall_forall in Hpos. exact (Hpos z Hin).
Qed.

Lemma bs_add_mem : forall b s x,
  CvalTypes.wf_base_set s ->
  CvalTypes.base_set_mem x (bs_add b s) <->
  ((0 < b /\ x = b) \/ CvalTypes.base_set_mem x s).
Proof.
  intros b [| l] x Hwf; unfold bs_add; destruct (Z.ltb_spec 0 b); simpl in *.
  - split; [intro Hx; right; exact Hx | intros [[_ ->] | Hx]; [exact H | exact Hx]].
  - split; [intro Hx; right; exact Hx | intros [[Hb _] | Hx]; [lia | exact Hx]].
  - rewrite CvalSpec.sorted_insert_In.
    split; [intros [-> | Hin]; [left; split; auto | right; exact Hin]
          | intros [[_ ->] | Hin]; [left; reflexivity | right; exact Hin]].
  - split; [intro Hin; right; exact Hin | intros [[Hb _] | Hin]; [lia | exact Hin]].
Qed.

Lemma bs_union_wf : forall s1 s2,
  CvalTypes.wf_base_set s1 -> CvalTypes.wf_base_set s2 ->
  CvalTypes.wf_base_set (bs_union s1 s2).
Proof.
  intros [| l1] [| l2] H1 H2; simpl in *; try exact I.
  destruct H1 as [Hs1 Hp1], H2 as [Hs2 Hp2]. split.
  - apply CvalSpec.sorted_union_sorted; assumption.
  - apply Forall_forall. intros z Hz.
    rewrite CvalSpec.sorted_union_In in Hz by assumption.
    rewrite Forall_forall in Hp1, Hp2.
    destruct Hz as [Hz | Hz]; [apply Hp1 | apply Hp2]; exact Hz.
Qed.

Lemma bs_union_mem : forall s1 s2 b,
  CvalTypes.wf_base_set s1 -> CvalTypes.wf_base_set s2 ->
  CvalTypes.base_set_mem b (bs_union s1 s2) <->
  (CvalTypes.base_set_mem b s1 \/ CvalTypes.base_set_mem b s2).
Proof.
  intros [| l1] [| l2] b H1 H2; simpl in *.
  - tauto.
  - destruct H2 as [_ Hp2]. rewrite Forall_forall in Hp2.
    split; [intro H; left; exact H | intros [H | H]; [exact H | exact (Hp2 b H)]].
  - destruct H1 as [_ Hp1]. rewrite Forall_forall in Hp1.
    split; [intro H; right; exact H | intros [H | H]; [exact (Hp1 b H) | exact H]].
  - destruct H1 as [Hs1 _], H2 as [Hs2 _].
    apply CvalSpec.sorted_union_In; assumption.
Qed.

Lemma fold_sorted_remove_wf : forall rm l,
  CvalTypes.sorted_strict l -> Forall (fun b => 0 < b) l ->
  CvalTypes.sorted_strict (fold_right CvalSpec.sorted_remove l rm) /\
  Forall (fun b => 0 < b) (fold_right CvalSpec.sorted_remove l rm).
Proof.
  induction rm as [| r rs IH]; intros l Hs Hp; simpl.
  - split; assumption.
  - destruct (IH l Hs Hp) as [Hs' Hp']. split.
    + apply CvalSpec.sorted_remove_sorted. exact Hs'.
    + apply Forall_forall. intros z Hz.
      rewrite CvalSpec.sorted_remove_In in Hz by exact Hs'.
      rewrite Forall_forall in Hp'. apply Hp'. exact (proj1 Hz).
Qed.

Lemma fold_sorted_remove_In : forall rm l z,
  CvalTypes.sorted_strict l ->
  In z (fold_right CvalSpec.sorted_remove l rm) <-> (In z l /\ ~ In z rm).
Proof.
  induction rm as [| r rs IH]; intros l z Hs; simpl.
  - tauto.
  - assert (Hs' : CvalTypes.sorted_strict (fold_right CvalSpec.sorted_remove l rs)).
    { clear IH. induction rs as [| r0 rs0 IHr]; simpl; [exact Hs |].
      apply CvalSpec.sorted_remove_sorted. exact IHr. }
    rewrite CvalSpec.sorted_remove_In by exact Hs'.
    rewrite IH by exact Hs.
    split; [intros [[Hin Hnrs] Hneq]; split; [exact Hin | intros [Heq | H]; [lia | auto]]
          | intros [Hin Hnin]; split; [split; [exact Hin | intro H; apply Hnin; right; exact H]
                                      | intro Heq; apply Hnin; left; symmetry; exact Heq]].
Qed.

Lemma bs_remove_list_wf : forall rm s,
  CvalTypes.wf_base_set s -> CvalTypes.wf_base_set (bs_remove_list rm s).
Proof.
  intros rm [| l] Hwf; simpl in *; [exact I |].
  destruct Hwf as [Hs Hp]. apply fold_sorted_remove_wf; assumption.
Qed.

Lemma bs_remove_list_mem : forall rm s b,
  CvalTypes.wf_base_set s ->
  CvalTypes.base_set_mem b s ->
  ~ In b rm ->
  CvalTypes.base_set_mem b (bs_remove_list rm s).
Proof.
  intros rm [| l] b Hwf Hm Hnin; simpl in *; [exact Hm |].
  destruct Hwf as [Hs _]. rewrite fold_sorted_remove_In by exact Hs.
  split; assumption.
Qed.

Lemma bs_of_list_wf : forall l, CvalTypes.wf_base_set (bs_of_list l).
Proof.
  induction l as [| b bs IH]; simpl.
  - exact bs_empty_wf.
  - apply bs_add_wf. exact IH.
Qed.

Lemma bs_of_list_mem : forall l b,
  0 < b -> In b l -> CvalTypes.base_set_mem b (bs_of_list l).
Proof.
  induction l as [| a r IH]; intros b Hb Hin; simpl in *.
  - contradiction.
  - rewrite bs_add_mem by apply bs_of_list_wf.
    destruct Hin as [-> | Hin'].
    + left. split; [exact Hb | reflexivity].
    + right. apply IH; assumption.
Qed.

(** ========================================================================= *)
(** Section 2: Abstract cells ([cval_or_uninit]) & escaping-base operations   *)
(** ========================================================================= *)

Definition abs_cell : Type := CvalOffsetmapBridge.cval_or_uninit.

Definition cell_bottom : abs_cell := CvalOffsetmapBridge.cvou_bottom.
Definition cell_uninit : abs_cell := CvalOffsetmapBridge.cvou_uninitialized.
Definition cell_zero : abs_cell := CvalOffsetmapBridge.cvou_zero.
Definition cell_top : abs_cell := CvalOffsetmapBridge.cvou_top.

Definition cell_byte (n : Z) : abs_cell :=
  CvalOffsetmapBridge.mk_cvou
    (mk_v_flags true false)
    (CvalTypes.CVMap [(base_null, CvalTypes.ISet [Z.modulo n 256])]).

Definition cell_byte_range (lo hi : Z) : abs_cell :=
  if Z.ltb hi lo then cell_bottom
  else if Z.eqb lo hi then
    CvalOffsetmapBridge.mk_cvou
      (mk_v_flags true false)
      (CvalTypes.CVMap [(base_null, CvalTypes.ISet [lo])])
  else
    CvalOffsetmapBridge.mk_cvou
      (mk_v_flags true false)
      (CvalTypes.CVMap [(base_null, CvalTypes.ITop (IvalSpec.mk_itv (Some lo) (Some hi) 0 1))]).

Definition cell_top_byte : abs_cell := cell_byte_range 0 255.

Definition cell_top_int : abs_cell :=
  CvalOffsetmapBridge.mk_cvou
    (mk_v_flags true false)
    (CvalTypes.CVMap [(base_null, CvalTypes.ITop (IvalSpec.mk_itv None None 0 1))]).

Definition cell_ptr (b : base_id) (ofs : Z) : abs_cell :=
  if Z.ltb 0 b then
    CvalOffsetmapBridge.mk_cvou
      (mk_v_flags true false)
      (CvalTypes.CVMap [(b, CvalTypes.ISet [ofs])])
  else cell_zero.

Definition cell_ptr_range (b : base_id) (lo hi : Z) : abs_cell :=
  if Z.ltb 0 b then
    if Z.ltb hi lo then cell_bottom
    else if Z.eqb lo hi then cell_ptr b lo
    else
      CvalOffsetmapBridge.mk_cvou
        (mk_v_flags true false)
        (CvalTypes.CVMap [(b, CvalTypes.ITop (IvalSpec.mk_itv (Some lo) (Some hi) 0 1))])
  else cell_zero.

Definition cell_garbled (bs : base_set) : abs_cell :=
  CvalOffsetmapBridge.mk_cvou (mk_v_flags true false) (CvalTypes.CVTop bs 0).

Definition cell_wf (c : abs_cell) : Prop :=
  CvalOffsetmapBridge.wf_cvou init_sc c.

Definition cell_join (c1 c2 : abs_cell) : abs_cell :=
  CvalOffsetmapBridge.cvou_join init_sc c1 c2.

Definition cell_is_included (c1 c2 : abs_cell) : bool :=
  CvalOffsetmapBridge.cvou_is_included c1 c2.

(** Checking whether an abstract value or cell may mention base [b > 0]. *)
Definition cval_mentions_base (b : base_id) (cv : CvalTypes.cval) : bool :=
  if Z.ltb 0 b then
    match cv with
    | CvalTypes.CVTop CvalTypes.BSTop _ => true
    | CvalTypes.CVTop (CvalTypes.BSFin l) _ => CvalSpec.sorted_mem_b b l
    | CvalTypes.CVMap m =>
        match CvalTypes.map_lookup b m with
        | Some _ => true
        | None => false
        end
    end
  else false.

Definition cell_mentions_base (b : base_id) (c : abs_cell) : bool :=
  cval_mentions_base b (CvalOffsetmapBridge.cvou_val c).

Definition cval_mentions_any (bs : list base_id) (cv : CvalTypes.cval) : bool :=
  existsb (fun b => cval_mentions_base b cv) bs.

Definition cell_mentions_any (bs : list base_id) (c : abs_cell) : bool :=
  cval_mentions_any bs (CvalOffsetmapBridge.cvou_val c).

(** Remove a positive base [b > 0] from a [cval] (never strips [base_null]). *)
Definition cval_remove_base (b : base_id) (cv : CvalTypes.cval) : CvalTypes.cval :=
  if Z.ltb 0 b then
    match cv with
    | CvalTypes.CVTop CvalTypes.BSTop org => CvalTypes.CVTop CvalTypes.BSTop org
    | CvalTypes.CVTop (CvalTypes.BSFin l) org =>
        CvalTypes.CVTop (CvalTypes.BSFin (CvalSpec.sorted_remove b l)) org
    | CvalTypes.CVMap m => CvalTypes.CVMap (ModelTypes.am_remove b m)
    end
  else cv.

Definition cval_remove_bases (rm : list base_id) (cv : CvalTypes.cval) : CvalTypes.cval :=
  fold_right cval_remove_base cv rm.

(** [cell_mark_escaping rm c]: Frama-C's [V_Or_Uninitialized.remove_indeterminate]
    / [top_addresses_of_locals] at cell level.  If [c] may mention any exiting
    local in [rm], remove those bases from [cvou_val c] and set [v_esc = true];
    otherwise leave [c] completely untouched (preserving [v_esc = false]). *)
Definition cell_mark_escaping (rm : list base_id) (c : abs_cell) : abs_cell :=
  if cell_mentions_any rm c then
    let fl := CvalOffsetmapBridge.cvou_flags c in
    CvalOffsetmapBridge.mk_cvou
      (mk_v_flags (v_init fl) true)
      (cval_remove_bases rm (CvalOffsetmapBridge.cvou_val c))
  else c.

(** Well-formedness of standard cell constructors. *)
Lemma cell_bottom_wf : cell_wf cell_bottom.
Proof. apply CvalOffsetmapBridge.cvou_bottom_wf. Qed.

Lemma cell_uninit_wf : cell_wf cell_uninit.
Proof. apply CvalOffsetmapBridge.cvou_uninitialized_wf. Qed.

Lemma cell_zero_wf : cell_wf cell_zero.
Proof.
  apply CvalOffsetmapBridge.cvou_zero_wf.
  unfold init_sc, CvalTypes.default_small_cardinal. lia.
Qed.

Lemma cell_top_wf : cell_wf cell_top.
Proof. apply CvalOffsetmapBridge.cvou_top_wf. Qed.

Lemma cell_byte_wf : forall n, cell_wf (cell_byte n).
Proof.
  intro n. unfold cell_wf, CvalOffsetmapBridge.wf_cvou, cell_byte; simpl.
  split; [exact I |]. constructor; [| constructor].
  unfold CvalTypes.wf_cval_entry, CvalTypes.wf_ival, CvalTypes.wf_int_set,
    CvalTypes.ival_non_bottom, CvalTypes.ival_is_int_only,
    base_null, CvalTypes.base_null, init_sc, CvalTypes.default_small_cardinal; simpl.
  repeat split; try exact I; try (intros _; exact I); try lia.
Qed.

Lemma cell_byte_range_wf : forall lo hi, cell_wf (cell_byte_range lo hi).
Proof.
  intros lo hi. unfold cell_byte_range.
  destruct (Z.ltb_spec hi lo); [exact cell_bottom_wf |].
  destruct (Z.eqb_spec lo hi).
  - unfold cell_wf, CvalOffsetmapBridge.wf_cvou; simpl.
    split; [exact I |]. constructor; [| constructor].
    unfold CvalTypes.wf_cval_entry, CvalTypes.wf_ival, CvalTypes.wf_int_set,
      CvalTypes.ival_non_bottom, CvalTypes.ival_is_int_only,
      base_null, CvalTypes.base_null, init_sc, CvalTypes.default_small_cardinal; simpl.
    repeat split; try exact I; try (intros _; exact I); try lia.
  - unfold cell_wf, CvalOffsetmapBridge.wf_cvou; simpl.
    split; [exact I |]. constructor; [| constructor].
    unfold CvalTypes.wf_cval_entry, CvalTypes.wf_ival, CvalTypes.ival_non_bottom,
      CvalTypes.ival_is_int_only, base_null, CvalTypes.base_null, IvalSpec.wf; simpl.
    repeat split; try exact I; try (intros _; exact I); try lia; rewrite Z.mod_1_r; reflexivity.
Qed.

Lemma cell_top_byte_wf : cell_wf cell_top_byte.
Proof. apply cell_byte_range_wf. Qed.

Lemma cell_top_int_wf : cell_wf cell_top_int.
Proof.
  unfold cell_wf, CvalOffsetmapBridge.wf_cvou, cell_top_int; simpl.
  split; [exact I |]. constructor; [| constructor].
  unfold CvalTypes.wf_cval_entry, CvalTypes.wf_ival, CvalTypes.ival_non_bottom,
    CvalTypes.ival_is_int_only, base_null, CvalTypes.base_null, IvalSpec.wf; simpl.
  repeat split; try exact I; try (intros _; exact I); try lia.
Qed.

Lemma cell_ptr_wf : forall b ofs, cell_wf (cell_ptr b ofs).
Proof.
  intros b ofs. unfold cell_ptr. destruct (Z.ltb_spec 0 b); [| exact cell_zero_wf].
  unfold cell_wf, CvalOffsetmapBridge.wf_cvou; simpl.
  split; [exact I |]. constructor; [| constructor].
  unfold CvalTypes.wf_cval_entry, CvalTypes.wf_ival, CvalTypes.wf_int_set,
    CvalTypes.ival_non_bottom, CvalTypes.ival_is_int_only,
    init_sc, CvalTypes.default_small_cardinal; simpl.
  repeat split; try exact I; try (intros _; exact I); try lia.
Qed.

Lemma cell_ptr_range_wf : forall b lo hi, cell_wf (cell_ptr_range b lo hi).
Proof.
  intros b lo hi. unfold cell_ptr_range.
  destruct (Z.ltb_spec 0 b); [| exact cell_zero_wf].
  destruct (Z.ltb_spec hi lo); [exact cell_bottom_wf |].
  destruct (Z.eqb_spec lo hi); [apply cell_ptr_wf |].
  unfold cell_wf, CvalOffsetmapBridge.wf_cvou; simpl.
  split; [exact I |]. constructor; [| constructor].
  unfold CvalTypes.wf_cval_entry, CvalTypes.wf_ival, CvalTypes.ival_non_bottom,
    CvalTypes.ival_is_int_only, IvalSpec.wf; simpl.
  repeat split; try exact I; try (intros _; exact I); try lia; rewrite Z.mod_1_r; reflexivity.
Qed.

Lemma cell_garbled_wf : forall bs, CvalTypes.wf_base_set bs -> cell_wf (cell_garbled bs).
Proof. intros bs Hwf. exact Hwf. Qed.

Lemma cell_join_wf : forall c1 c2,
  cell_wf c1 -> cell_wf c2 -> cell_wf (cell_join c1 c2).
Proof. intros c1 c2 H1 H2. apply CvalOffsetmapBridge.cvou_join_wf; assumption. Qed.

(** Key lemmas connecting [cval_mentions_base], [gamma_cval], and [cval_remove_bases]. *)

Lemma map_lookup_eq_am_find : forall b m,
  CvalTypes.map_lookup b m = ModelTypes.am_find b m.
Proof.
  intros b m. induction m as [| [k v] r IH]; simpl; [reflexivity |].
  destruct (Z.eqb k b); [reflexivity |].
  destruct (Z.ltb b k); [reflexivity | exact IH].
Qed.

Theorem cval_mentions_base_gamma_ptr : forall cv b ofs,
  CvalTypes.wf_cval init_sc cv ->
  CvalTypes.gamma_cval cv (CvalTypes.CCPtr b ofs) ->
  cval_mentions_base b cv = true.
Proof.
  intros cv b ofs Hwf Hg. destruct cv as [bs org | m]; unfold cval_mentions_base; simpl in *.
  - destruct Hg as [Hb Hmem]. destruct (Z.ltb_spec 0 b); [| lia].
    destruct bs as [| l]; simpl in *; [reflexivity |].
    destruct Hwf as [Hs _]. rewrite CvalSpec.sorted_mem_b_iff by exact Hs. exact Hmem.
  - destruct Hg as [Hb Hlu]. destruct (Z.ltb_spec 0 b); [| lia].
    destruct (CvalTypes.map_lookup b m); [reflexivity | contradiction].
Qed.

Lemma cval_remove_base_wf : forall sc b cv,
  CvalTypes.wf_cval sc cv -> CvalTypes.wf_cval sc (cval_remove_base b cv).
Proof.
  intros sc b cv Hwf. unfold cval_remove_base.
  destruct (Z.ltb_spec 0 b); [| exact Hwf].
  destruct cv as [bs org | m]; simpl in *.
  - destruct bs as [| l]; simpl in *; [exact I |].
    destruct Hwf as [Hs Hp]. split.
    + apply CvalSpec.sorted_remove_sorted. exact Hs.
    + apply Forall_forall. intros z Hz.
      rewrite CvalSpec.sorted_remove_In in Hz by exact Hs.
      rewrite Forall_forall in Hp. apply Hp. exact (proj1 Hz).
  - destruct Hwf as [Hs Hf]. split.
    + apply ModelTypes.am_remove_sorted. exact Hs.
    + apply Forall_forall. intros [k v] Hin.
      assert (Hin' : In (k, v) m).
      { clear Hs Hf. induction m as [| [k' v'] r IH]; simpl in *; [contradiction |].
        destruct (Z.eqb b k'); [right; exact Hin |].
        destruct Hin as [Heq | Hin']; [left; exact Heq | right; apply IH; exact Hin']. }
      rewrite Forall_forall in Hf. exact (Hf _ Hin').
Qed.

Lemma cval_remove_bases_wf : forall sc rm cv,
  CvalTypes.wf_cval sc cv -> CvalTypes.wf_cval sc (cval_remove_bases rm cv).
Proof.
  induction rm as [| r rs IH]; intros cv Hwf; simpl; [exact Hwf |].
  apply cval_remove_base_wf. apply IH. exact Hwf.
Qed.

Theorem cell_mark_escaping_wf : forall rm c,
  cell_wf c -> cell_wf (cell_mark_escaping rm c).
Proof.
  intros rm c Hwf. unfold cell_mark_escaping.
  destruct (cell_mentions_any rm c); [| exact Hwf].
  apply cval_remove_bases_wf. exact Hwf.
Qed.

Lemma cval_remove_base_gamma_keep : forall sc r cv x,
  CvalTypes.wf_cval sc cv ->
  CvalTypes.gamma_cval cv x ->
  (match x with
   | CvalTypes.CCPtr b _ => b <> r
   | CvalTypes.CCGarbled bs => ~ CvalTypes.base_set_mem r bs
   | _ => True
   end) ->
  CvalTypes.gamma_cval (cval_remove_base r cv) x.
Proof.
  intros sc r cv x Hwf Hg Hkeep. unfold cval_remove_base.
  destruct (Z.ltb_spec 0 r) as [Hr | Hnr]; [| exact Hg].
  destruct cv as [bs org | m]; simpl in *.
  - destruct bs as [| l]; simpl in *; [exact Hg |].
    destruct Hwf as [Hs _].
    destruct x as [z | f | f | b ofs | bs']; simpl in *; try exact Hg.
    + destruct Hg as [Hb Hin]. split; [exact Hb |].
      rewrite CvalSpec.sorted_remove_In by exact Hs. split; assumption.
    + unfold CvalTypes.base_set_subset in *. intros b Hb. simpl in *.
      rewrite CvalSpec.sorted_remove_In by exact Hs.
      split; [apply Hg; exact Hb | intro Heq; subst b; contradiction].
  - destruct Hwf as [Hs Hf].
    assert (Hlu : forall k, k <> r ->
      CvalTypes.map_lookup k (ModelTypes.am_remove r m) = CvalTypes.map_lookup k m).
    { intros k Hne. rewrite !map_lookup_eq_am_find.
      rewrite ModelTypes.am_find_remove by exact Hs.
      destruct (Z.eqb_spec r k); [lia | reflexivity]. }
    destruct x as [z | f | f | b ofs | bs']; simpl in *; try exact Hg.
    + rewrite Hlu by (unfold CvalTypes.base_null; lia). exact Hg.
    + rewrite Hlu by (unfold CvalTypes.base_null; lia). exact Hg.
    + rewrite Hlu by (unfold CvalTypes.base_null; lia). exact Hg.
    + rewrite Hlu by exact Hkeep. exact Hg.
Qed.

Lemma cval_remove_bases_gamma_keep : forall sc rm cv x,
  CvalTypes.wf_cval sc cv ->
  CvalTypes.gamma_cval cv x ->
  (match x with
   | CvalTypes.CCPtr b _ => ~ In b rm
   | CvalTypes.CCGarbled bs => forall r, In r rm -> ~ CvalTypes.base_set_mem r bs
   | _ => True
   end) ->
  CvalTypes.gamma_cval (cval_remove_bases rm cv) x.
Proof.
  induction rm as [| r rs IH]; intros cv x Hwf Hg Hkeep; simpl; [exact Hg |].
  apply cval_remove_base_gamma_keep with (sc := sc).
  - apply cval_remove_bases_wf. exact Hwf.
  - apply IH; [exact Hwf | exact Hg |].
    destruct x; simpl in *; try exact I; [intro Hin; apply Hkeep; right; exact Hin |].
    intros r' Hr'. apply Hkeep. right. exact Hr'.
  - destruct x; simpl in *; try exact I; [intro Heq; apply Hkeep; left; symmetry; exact Heq |].
    apply Hkeep. left. reflexivity.
Qed.

Lemma cval_remove_base_mentions_other : forall sc r b cv,
  CvalTypes.wf_cval sc cv ->
  cval_mentions_base b (cval_remove_base r cv) = true ->
  cval_mentions_base b cv = true.
Proof.
  intros sc r b cv Hwf Hm. unfold cval_remove_base in Hm.
  destruct (Z.ltb_spec 0 r); [| exact Hm].
  destruct cv as [[| l] org | m]; unfold cval_mentions_base in *;
    destruct (Z.ltb_spec 0 b); try discriminate; try reflexivity.
  - destruct Hwf as [Hs _].
    rewrite CvalSpec.sorted_mem_b_iff in Hm by (apply CvalSpec.sorted_remove_sorted; exact Hs).
    rewrite CvalSpec.sorted_remove_In in Hm by exact Hs.
    rewrite CvalSpec.sorted_mem_b_iff by exact Hs. exact (proj1 Hm).
  - destruct Hwf as [Hs _].
    rewrite map_lookup_eq_am_find in Hm.
    rewrite ModelTypes.am_find_remove in Hm by exact Hs.
    destruct (Z.eqb r b); [discriminate |].
    rewrite map_lookup_eq_am_find. exact Hm.
Qed.

Lemma cval_remove_bases_mentions_other : forall sc rm b cv,
  CvalTypes.wf_cval sc cv ->
  cval_mentions_base b (cval_remove_bases rm cv) = true ->
  cval_mentions_base b cv = true.
Proof.
  induction rm as [| r rs IH]; intros b cv Hwf Hm; simpl in *; [exact Hm |].
  apply (IH b cv Hwf). eapply cval_remove_base_mentions_other; [| exact Hm].
  apply cval_remove_bases_wf. exact Hwf.
Qed.

Theorem cell_mark_escaping_mentions_mono : forall rm b c,
  cell_wf c ->
  cell_mentions_base b (cell_mark_escaping rm c) = true ->
  cell_mentions_base b c = true.
Proof.
  intros rm b c Hwf Hm. unfold cell_mark_escaping in Hm.
  destruct (cell_mentions_any rm c); [| exact Hm].
  unfold cell_mentions_base in Hm; simpl in Hm.
  eapply cval_remove_bases_mentions_other; [exact Hwf | exact Hm].
Qed.

Theorem cell_mark_escaping_preserves_non_escaping : forall rm c x,
  cell_wf c ->
  CvalOffsetmapBridge.gamma_cvou_val c x ->
  (match x with
   | CvalOffsetmapBridge.CVOU_val (CvalTypes.CCPtr b _) => ~ In b rm
   | CvalOffsetmapBridge.CVOU_val (CvalTypes.CCGarbled bs) =>
       forall r, In r rm -> ~ CvalTypes.base_set_mem r bs
   | _ => True
   end) ->
  CvalOffsetmapBridge.gamma_cvou_val (cell_mark_escaping rm c) x.
Proof.
  intros rm c x Hwf Hg Hkeep. unfold cell_mark_escaping.
  destruct (cell_mentions_any rm c); [| exact Hg].
  destruct x as [v | | ]; simpl in *.
  - eapply cval_remove_bases_gamma_keep; eassumption.
  - exact Hg.
  - reflexivity.
Qed.

Theorem cell_mark_escaping_sets_esc : forall rm c b ofs,
  cell_wf c ->
  In b rm ->
  CvalTypes.gamma_cval (CvalOffsetmapBridge.cvou_val c) (CvalTypes.CCPtr b ofs) ->
  v_esc (CvalOffsetmapBridge.cvou_flags (cell_mark_escaping rm c)) = true.
Proof.
  intros rm c b ofs Hwf Hin Hg. unfold cell_mark_escaping.
  assert (Hm : cell_mentions_any rm c = true).
  { unfold cell_mentions_any, cval_mentions_any.
    rewrite existsb_exists. exists b. split; [exact Hin |].
    eapply cval_mentions_base_gamma_ptr; eassumption. }
  rewrite Hm. reflexivity.
Qed.

Lemma cval_mentions_base_top_iff : forall b bs org,
  CvalTypes.wf_base_set bs ->
  cval_mentions_base b (CvalTypes.CVTop bs org) = true <-> CvalTypes.base_set_mem b bs.
Proof.
  intros b [| l] org Hwf; unfold cval_mentions_base; simpl in *.
  - destruct (Z.ltb_spec 0 b); split; intro H0; try lia; try discriminate; reflexivity.
  - destruct Hwf as [Hs Hp]. rewrite Forall_forall in Hp.
    destruct (Z.ltb_spec 0 b) as [Hb | Hnb].
    + apply CvalSpec.sorted_mem_b_iff. exact Hs.
    + split; [discriminate | intro Hin; specialize (Hp b Hin); lia].
Qed.

Lemma cval_mentions_base_join : forall sc b cv1 cv2,
  CvalTypes.wf_cval sc cv1 -> CvalTypes.wf_cval sc cv2 ->
  cval_mentions_base b (CvalLattice.cv_join sc cv1 cv2) = true ->
  cval_mentions_base b cv1 = true \/ cval_mentions_base b cv2 = true.
Proof.
  intros sc b [bs1 o1 | [| p1 r1]] [bs2 o2 | [| p2 r2]] H1 H2 Hm;
    cbn [CvalLattice.cv_join] in Hm;
    try (right; exact Hm); try (left; exact Hm).
  - rewrite cval_mentions_base_top_iff in Hm by (apply CvalSpec.bs_union_wf; assumption).
    rewrite CvalSpec.bs_union_mem in Hm by assumption.
    destruct Hm as [H | H]; [left | right];
      rewrite cval_mentions_base_top_iff by assumption; exact H.
  - destruct H2 as [Hs2 _].
    rewrite cval_mentions_base_top_iff in Hm
      by (apply CvalSpec.bs_union_wf; [exact H1 | apply CvalSpec.cv_map_bases_wf; exact Hs2]).
    rewrite CvalSpec.bs_union_mem in Hm
      by (try exact H1; apply CvalSpec.cv_map_bases_wf; exact Hs2).
    destruct Hm as [H | H].
    + left. rewrite cval_mentions_base_top_iff by exact H1. exact H.
    + right. rewrite CvalSpec.cv_map_bases_mem in H by exact Hs2.
      destruct H as [Hb [iv Hlu]]. unfold cval_mentions_base.
      rewrite (proj2 (Z.ltb_lt 0 b) Hb), Hlu. reflexivity.
  - destruct H1 as [Hs1 _].
    rewrite cval_mentions_base_top_iff in Hm
      by (apply CvalSpec.bs_union_wf; [apply CvalSpec.cv_map_bases_wf; exact Hs1 | exact H2]).
    rewrite CvalSpec.bs_union_mem in Hm
      by (try exact H2; apply CvalSpec.cv_map_bases_wf; exact Hs1).
    destruct Hm as [H | H].
    + left. rewrite CvalSpec.cv_map_bases_mem in H by exact Hs1.
      destruct H as [Hb [iv Hlu]]. unfold cval_mentions_base.
      rewrite (proj2 (Z.ltb_lt 0 b) Hb), Hlu. reflexivity.
    + right. rewrite cval_mentions_base_top_iff by exact H2. exact H.
  - destruct H1 as [Hs1 _], H2 as [Hs2 _].
    destruct (CvalLattice.cv_map_merge_opt (CvalLattice.cv_lat_iv_join sc) (p1 :: r1) (p2 :: r2))
      as [m3 |] eqn:Em.
    + unfold cval_mentions_base in Hm |- *.
      destruct (Z.ltb_spec 0 b) as [Hb | Hnb]; [| discriminate].
      pose proof (CvalLattice.cv_map_merge_opt_lookup _ _ _ _ b Hs1 Hs2 Em) as Hlu.
      destruct (CvalTypes.map_lookup b (p1 :: r1)) as [v1 |]; [left; reflexivity |].
      destruct (CvalTypes.map_lookup b (p2 :: r2)) as [v2 |]; [right; reflexivity |].
      rewrite Hlu in Hm. discriminate.
    + rewrite cval_mentions_base_top_iff in Hm
        by (apply CvalSpec.bs_union_wf; apply CvalSpec.cv_map_bases_wf; assumption).
      rewrite CvalSpec.bs_union_mem in Hm
        by (apply CvalSpec.cv_map_bases_wf; assumption).
      destruct Hm as [H | H]; [left | right];
        rewrite CvalSpec.cv_map_bases_mem in H by assumption;
        destruct H as [Hb [iv Hlu]]; unfold cval_mentions_base;
        rewrite (proj2 (Z.ltb_lt 0 b) Hb), Hlu; reflexivity.
Qed.

Theorem cell_mentions_base_join : forall b c1 c2,
  cell_wf c1 -> cell_wf c2 ->
  cell_mentions_base b (cell_join c1 c2) = true ->
  cell_mentions_base b c1 = true \/ cell_mentions_base b c2 = true.
Proof.
  intros b c1 c2 H1 H2 Hm.
  eapply cval_mentions_base_join; [exact H1 | exact H2 | exact Hm].
Qed.

(** ========================================================================= *)
(** Section 3: C99 Type & Initializer AST (structs, unions, bitfields, etc.)  *)
(** ========================================================================= *)

Inductive c_type : Type :=
| CTScalar (sz : Z) (signed : bool)
| CTFloat (sz : Z)
| CTPtr (target : c_type) (target_const : bool)
| CTVoidPtr
| CTFunPtr
| CTArray (elem : c_type) (len : Z)
| CTStruct (total_sz : Z) (fields : c_field_list)
| CTUnion (total_sz : Z) (members : c_member_list)
| CTQual (is_const : bool) (is_volatile : bool) (inner : c_type)
with c_field_list : Type :=
| CFNil
| CFCons (byte_ofs : Z) (bit_ofs : Z) (bit_width : Z) (is_bitfield : bool)
         (ftype : c_type) (rest : c_field_list)
with c_member_list : Type :=
| CMNil
| CMCons (mem_id : Z) (mtype : c_type) (rest : c_member_list).

Scheme c_type_ind_mut := Induction for c_type Sort Prop
  with c_field_list_ind_mut := Induction for c_field_list Sort Prop
  with c_member_list_ind_mut := Induction for c_member_list Sort Prop.

Combined Scheme c_type_mutind from c_type_ind_mut, c_field_list_ind_mut, c_member_list_ind_mut.

Fixpoint c_type_size (ptr_sz : Z) (t : c_type) : Z :=
  match t with
  | CTScalar sz _ => Z.max 0 sz
  | CTFloat sz => Z.max 0 sz
  | CTPtr _ _ => Z.max 0 ptr_sz
  | CTVoidPtr => Z.max 0 ptr_sz
  | CTFunPtr => Z.max 0 ptr_sz
  | CTArray elem len => Z.max 0 (Z.max 0 len * c_type_size ptr_sz elem)
  | CTStruct total_sz _ => Z.max 0 total_sz
  | CTUnion total_sz _ => Z.max 0 total_sz
  | CTQual _ _ inner => c_type_size ptr_sz inner
  end.

Fixpoint c_type_is_volatile (t : c_type) : bool :=
  match t with
  | CTQual _ vol inner => vol || c_type_is_volatile inner
  | _ => false
  end.

Fixpoint c_type_has_volatile (t : c_type) : bool :=
  match t with
  | CTScalar _ _ | CTFloat _ | CTPtr _ _ | CTVoidPtr | CTFunPtr => false
  | CTArray elem _ => c_type_has_volatile elem
  | CTStruct _ fields => c_fields_have_volatile fields
  | CTUnion _ members => c_members_have_volatile members
  | CTQual _ vol inner => vol || c_type_has_volatile inner
  end
with c_fields_have_volatile (fs : c_field_list) : bool :=
  match fs with
  | CFNil => false
  | CFCons _ _ _ _ ft rest => c_type_has_volatile ft || c_fields_have_volatile rest
  end
with c_members_have_volatile (ms : c_member_list) : bool :=
  match ms with
  | CMNil => false
  | CMCons _ mt rest => c_type_has_volatile mt || c_members_have_volatile rest
  end.

Fixpoint c_type_is_fully_arithmetic (t : c_type) : bool :=
  match t with
  | CTScalar _ _ | CTFloat _ => true
  | CTPtr _ _ | CTVoidPtr | CTFunPtr => false
  | CTArray elem _ => c_type_is_fully_arithmetic elem
  | CTStruct _ fields => c_fields_fully_arith fields
  | CTUnion _ members => c_members_fully_arith members
  | CTQual _ _ inner => c_type_is_fully_arithmetic inner
  end
with c_fields_fully_arith (fs : c_field_list) : bool :=
  match fs with
  | CFNil => true
  | CFCons _ _ _ _ ft rest => c_type_is_fully_arithmetic ft && c_fields_fully_arith rest
  end
with c_members_fully_arith (ms : c_member_list) : bool :=
  match ms with
  | CMNil => true
  | CMCons _ mt rest => c_type_is_fully_arithmetic mt && c_members_fully_arith rest
  end.

Fixpoint c_type_is_const (t : c_type) : bool :=
  match t with
  | CTQual cst _ inner => cst || c_type_is_const inner
  | _ => false
  end.

Fixpoint c_type_unqual (t : c_type) : c_type :=
  match t with
  | CTQual _ _ inner => c_type_unqual inner
  | _ => t
  end.

(** Global and compound initializers (mutual inductive for zero nesting warnings
    and clean structural recursion). *)
Inductive c_init : Type :=
| CIZero
| CIPadding
| CIInt (sz : Z) (val : Z)
| CIBitfield (bit_ofs : Z) (bit_width : Z) (val : Z)
| CIPtr (target_base : base_id) (ofs : Z) (ptr_sz : Z)
| CIString (bytes : list Z) (total_len : Z)
| CICompound (elems : c_init_list)
| CIUnion (total_sz : Z) (active_sz : Z) (active_init : c_init) (zero_tail : bool)
| CIOpaque (cell : abs_cell) (sz : Z)
with c_init_list : Type :=
| CINil
| CICons (elem_ofs : Z) (elem_init : c_init) (rest : c_init_list).

Scheme c_init_ind_mut := Induction for c_init Sort Prop
  with c_init_list_ind_mut := Induction for c_init_list Sort Prop.

Combined Scheme c_init_mutind from c_init_ind_mut, c_init_list_ind_mut.

Record glob_decl : Type := mk_glob_decl {
  gd_base : base_id;
  gd_size : Z;
  gd_type : c_type;
  gd_readonly : bool;
  gd_volatile : bool;
  gd_extern : bool;
  gd_fc_mutable : bool;
  gd_init : option c_init;
  gd_has_explicit_init : bool
}.

(** ========================================================================= *)
(** Section 4: [-lib-entry] and initialization configuration                  *)
(** ========================================================================= *)

(** 3-way padding initialization mode matching Frama-C 34.0~beta
    [-eva-initialization-padding-globals yes|no|maybe]. *)
Inductive padding_mode : Type :=
| PadInit
| PadUninit
| PadMaybeInit.

(** 3-way special float mode matching Frama-C [-warn-special-float]:
    - [SFAll]: [-warn-special-float none] (finite + +/-Inf + NaN);
    - [SFNoNan]: [-warn-special-float nan] (finite + +/-Inf);
    - [SFFinite]: [-warn-special-float non-finite] (finite only, default). *)
Inductive special_float_mode : Type :=
| SFAll
| SFNoNan
| SFFinite.

Record init_cfg : Type := mk_init_cfg {
  ic_le : bool;                   (* true = Little-Endian, false = Big-Endian *)
  ic_ptr_size : Z;                (* 4 or 8 bytes *)
  ic_context_depth : Z;           (* -eva-context-depth, default 2 *)
  ic_context_width : Z;           (* -eva-context-width, default 2 *)
  ic_valid_pointers : bool;       (* -eva-context-valid-pointers, default false *)
  ic_alloc_returns_null : bool;   (* -eva-alloc-returns-null, default true *)
  ic_padding_mode : padding_mode; (* -eva-initialization-padding-globals, default PadInit *)
  ic_special_float : special_float_mode; (* -warn-special-float, default SFFinite *)
  ic_initialized_locals : bool    (* -eva-initialized-locals, default false *)
}.

Definition default_init_cfg : init_cfg :=
  mk_init_cfg true 8 2 2 false true PadInit SFFinite false.

(** ========================================================================= *)
(** Section 5: Abstract memory state, frames, and invariants                  *)
(** ========================================================================= *)

Inductive base_kind : Type :=
| BKGlobal
| BKFormal
| BKLibTarget
| BKLocal (frame_id : Z)
| BKDynamic.

Record block_mem : Type := mk_block_mem {
  bm_size : Z;
  bm_default : abs_cell;
  bm_bytes : list (Z * abs_cell);
  bm_readonly : bool;
  bm_volatile : bool;
  bm_kind : base_kind;
  bm_live : bool
}.

Record call_frame : Type := mk_call_frame {
  cf_id : Z;
  cf_formals : list (base_id * Z);
  cf_blocks : list (list (base_id * Z))
}.

Record init_state : Type := mk_init_state {
  st_next_base : Z;
  st_blocks : list (base_id * block_mem);
  st_frames : list call_frame;
  st_clob : base_set;
  st_bottom : bool
}.

Definition empty_init_state : init_state :=
  mk_init_state 1 [] [] bs_empty false.

(** Raw stored cell at byte offset [q] (ignoring volatile). *)
Definition block_raw_byte (bm : block_mem) (q : Z) : abs_cell :=
  match ModelTypes.am_find q (bm_bytes bm) with
  | Some c => c
  | None => bm_default bm
  end.

(** Observable read of byte [q]: volatile blocks always yield [cell_top_byte]
    so even [const volatile] globals never fold to constant values. *)
Definition block_read_byte (bm : block_mem) (q : Z) : abs_cell :=
  if bm_volatile bm then cell_top_byte else block_raw_byte bm q.

Definition block_write_byte_strong (q : Z) (c : abs_cell) (bm : block_mem) : block_mem :=
  if Z.leb 0 q && Z.ltb q (bm_size bm) then
    mk_block_mem (bm_size bm) (bm_default bm)
      (ModelTypes.am_add q c (bm_bytes bm))
      (bm_readonly bm) (bm_volatile bm) (bm_kind bm) (bm_live bm)
  else bm.

Definition block_write_byte_weak (q : Z) (c : abs_cell) (bm : block_mem) : block_mem :=
  if Z.leb 0 q && Z.ltb q (bm_size bm) then
    let old := block_raw_byte bm q in
    mk_block_mem (bm_size bm) (bm_default bm)
      (ModelTypes.am_add q (cell_join old c) (bm_bytes bm))
      (bm_readonly bm) (bm_volatile bm) (bm_kind bm) (bm_live bm)
  else bm.

Definition state_find_block (b : base_id) (st : init_state) : option block_mem :=
  ModelTypes.am_find b (st_blocks st).

Definition state_read_raw (st : init_state) (b : base_id) (q : Z) : abs_cell :=
  match state_find_block b st with
  | Some bm => block_raw_byte bm q
  | None => cell_top
  end.

Definition state_read_byte (st : init_state) (b : base_id) (q : Z) : abs_cell :=
  match state_find_block b st with
  | Some bm => block_read_byte bm q
  | None => cell_top
  end.

Definition frame_local_ids (cf : call_frame) : list base_id :=
  map fst (cf_formals cf) ++ concat (map (map fst) (cf_blocks cf)).

Definition all_active_locals (st : init_state) : list base_id :=
  concat (map frame_local_ids (st_frames st)).

(** Well-formedness of a single block memory. *)
Definition wf_block_mem (bm : block_mem) : Prop :=
  0 <= bm_size bm /\
  cell_wf (bm_default bm) /\
  ModelTypes.sorted_keys (bm_bytes bm) /\
  Forall (fun kv => 0 <= fst kv < bm_size bm /\ cell_wf (snd kv)) (bm_bytes bm).

(** Sound-cover invariant for [st_clob]: every live block that holds any cell
    mentioning an active local base is covered by [st_clob]. *)
Definition wf_clob_cover (st : init_state) : Prop :=
  forall b_dst bm b_loc q,
    state_find_block b_dst st = Some bm ->
    bm_live bm = true ->
    In b_loc (all_active_locals st) ->
    cell_mentions_base b_loc (block_raw_byte bm q) = true ->
    CvalTypes.base_set_mem b_dst (st_clob st).

(** Every base mentioned in any cell of [st] is strictly below [st_next_base]
    unless the cell is [CVTop BSTop _]. *)
Definition cell_bases_below (bound : Z) (c : abs_cell) : Prop :=
  forall b, bound <= b ->
    match CvalOffsetmapBridge.cvou_val c with
    | CvalTypes.CVTop CvalTypes.BSTop _ => True
    | _ => cell_mentions_base b c = false
    end.

(** Full abstract state invariant. *)
Definition wf_init_state (st : init_state) : Prop :=
  1 <= st_next_base st /\
  ModelTypes.sorted_keys (st_blocks st) /\
  Forall (fun kv => 0 < fst kv < st_next_base st /\ wf_block_mem (snd kv)) (st_blocks st) /\
  CvalTypes.wf_base_set (st_clob st) /\
  Forall (fun b => 0 < b < st_next_base st) (all_active_locals st) /\
  wf_clob_cover st.

(** ========================================================================= *)
(** Section 6: Block & state foundation lemmas and abstract concretization    *)
(** ========================================================================= *)

Lemma block_raw_byte_wf : forall bm q,
  wf_block_mem bm -> cell_wf (block_raw_byte bm q).
Proof.
  intros bm q [_ [Hdef [Hsort Hall]]]. unfold block_raw_byte.
  destruct (ModelTypes.am_find q (bm_bytes bm)) as [c |] eqn:Ef; [| exact Hdef].
  apply ModelTypes.am_find_In in Ef; [| exact Hsort].
  rewrite Forall_forall in Hall. exact (proj2 (Hall (q, c) Ef)).
Qed.

Lemma block_read_byte_wf : forall bm q,
  wf_block_mem bm -> cell_wf (block_read_byte bm q).
Proof.
  intros bm q Hwf. unfold block_read_byte.
  destruct (bm_volatile bm); [exact cell_top_byte_wf | apply block_raw_byte_wf; exact Hwf].
Qed.

Lemma block_write_byte_strong_wf : forall q c bm,
  wf_block_mem bm -> cell_wf c ->
  wf_block_mem (block_write_byte_strong q c bm).
Proof.
  intros q c bm Hwf Hc. unfold block_write_byte_strong.
  destruct (Z.leb_spec 0 q) as [Hq0 | Hq0]; simpl; [| exact Hwf].
  destruct (Z.ltb_spec q (bm_size bm)) as [Hq1 | Hq1]; simpl; [| exact Hwf].
  destruct Hwf as [Hsz [Hdef [Hsort Hall]]].
  repeat split; simpl; try assumption.
  - apply ModelTypes.am_add_sorted. exact Hsort.
  - apply Forall_forall. intros [k v] Hin.
    assert (Hf : ModelTypes.am_find k (ModelTypes.am_add q c (bm_bytes bm)) = Some v).
    { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hin]. }
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec q k) as [-> | Hne].
    + inversion Hf; subst. simpl. split; [lia | exact Hc].
    + apply ModelTypes.am_find_In in Hf; [| exact Hsort].
      rewrite Forall_forall in Hall. exact (Hall (k, v) Hf).
Qed.

Lemma block_raw_byte_write_strong : forall q1 q2 c bm,
  wf_block_mem bm -> 0 <= q1 < bm_size bm ->
  block_raw_byte (block_write_byte_strong q1 c bm) q2 =
  if Z.eqb q1 q2 then c else block_raw_byte bm q2.
Proof.
  intros q1 q2 c bm [_ [_ [Hsort _]]] [Hq0 Hq1].
  unfold block_write_byte_strong, block_raw_byte.
  rewrite (proj2 (Z.leb_le 0 q1) Hq0), (proj2 (Z.ltb_lt q1 (bm_size bm)) Hq1). simpl.
  rewrite ModelTypes.am_find_add by exact Hsort.
  destruct (Z.eqb q1 q2); reflexivity.
Qed.

Lemma block_write_byte_weak_wf : forall q c bm,
  wf_block_mem bm -> cell_wf c ->
  wf_block_mem (block_write_byte_weak q c bm).
Proof.
  intros q c bm Hwf Hc. unfold block_write_byte_weak.
  destruct (Z.leb_spec 0 q) as [Hq0 | Hq0]; simpl; [| exact Hwf].
  destruct (Z.ltb_spec q (bm_size bm)) as [Hq1 | Hq1]; simpl; [| exact Hwf].
  pose proof (block_raw_byte_wf bm q Hwf) as Hold.
  destruct Hwf as [Hsz [Hdef [Hsort Hall]]].
  repeat split; simpl; try assumption.
  - apply ModelTypes.am_add_sorted. exact Hsort.
  - apply Forall_forall. intros [k v] Hin.
    assert (Hf : ModelTypes.am_find k (ModelTypes.am_add q (cell_join (block_raw_byte bm q) c) (bm_bytes bm)) = Some v).
    { apply ModelTypes.am_find_In; [apply ModelTypes.am_add_sorted; exact Hsort | exact Hin]. }
    rewrite ModelTypes.am_find_add in Hf by exact Hsort.
    destruct (Z.eqb_spec q k) as [-> | Hne].
    + inversion Hf; subst. simpl. split; [lia | apply cell_join_wf; assumption].
    + apply ModelTypes.am_find_In in Hf; [| exact Hsort].
      rewrite Forall_forall in Hall. exact (Hall (k, v) Hf).
Qed.

Lemma block_raw_byte_write_weak : forall q1 q2 c bm,
  wf_block_mem bm -> 0 <= q1 < bm_size bm ->
  block_raw_byte (block_write_byte_weak q1 c bm) q2 =
  if Z.eqb q1 q2 then cell_join (block_raw_byte bm q1) c else block_raw_byte bm q2.
Proof.
  intros q1 q2 c bm [_ [_ [Hsort _]]] [Hq0 Hq1].
  unfold block_write_byte_weak, block_raw_byte.
  rewrite (proj2 (Z.leb_le 0 q1) Hq0), (proj2 (Z.ltb_lt q1 (bm_size bm)) Hq1). simpl.
  rewrite ModelTypes.am_find_add by exact Hsort.
  destruct (Z.eqb q1 q2); reflexivity.
Qed.

Theorem empty_init_state_wf : wf_init_state empty_init_state.
Proof.
  unfold wf_init_state, empty_init_state. repeat split; simpl; try lia; try exact I;
    try constructor.
  unfold wf_clob_cover. intros b_dst bm b_loc q Hfind _ Hin _. simpl in Hin. contradiction.
Qed.

(** Concrete byte-level value for discrete internal soundness theorems
    (aligned with CompCert [Memdata.memval] in [InitScopingCompCertBridge.v]). *)
Inductive conc_byte : Type :=
| CBUndef
| CBVal (b : Z)                     (* initialized byte 0 <= b < 256 *)
| CBPtrFrag (blk : base_id) (ofs : Z) (* fragment of pointer Vptr blk ofs *)
| CBEscaping.

(** Concretization of an abstract cell against a live-base predicate [live].
    A [CBPtrFrag blk ofs] pointing to a dead base ([live blk = false]) is
    covered whenever [v_esc = true]; pointing to a live base requires
    [gamma_cval (cvou_val c) (CCPtr blk ofs)]. *)
Definition gamma_cell (live : base_id -> bool) (c : abs_cell) (cb : conc_byte) : Prop :=
  match cb with
  | CBUndef => v_init (CvalOffsetmapBridge.cvou_flags c) = false
  | CBEscaping => v_esc (CvalOffsetmapBridge.cvou_flags c) = true
  | CBVal n =>
      0 <= n < 256 /\
      CvalTypes.gamma_cval (CvalOffsetmapBridge.cvou_val c) (CvalTypes.CCInt n)
  | CBPtrFrag blk ofs =>
      if live blk then
        CvalTypes.gamma_cval (CvalOffsetmapBridge.cvou_val c) (CvalTypes.CCPtr blk ofs)
      else
        v_esc (CvalOffsetmapBridge.cvou_flags c) = true
  end.

Theorem gamma_cell_join_l : forall live c1 c2 cb,
  cell_wf c1 -> cell_wf c2 ->
  gamma_cell live c1 cb -> gamma_cell live (cell_join c1 c2) cb.
Proof.
  intros live c1 c2 [| n | blk ofs | ] H1 H2 Hg; simpl in *.
  - rewrite Hg. reflexivity.
  - destruct Hg as [Hr Hg]. split; [exact Hr |].
    exact (CvalLattice.cv_join_sound init_sc _ _ H1 H2 (CvalTypes.CCInt n) (or_introl Hg)).
  - destruct (live blk).
    + exact (CvalLattice.cv_join_sound init_sc _ _ H1 H2 (CvalTypes.CCPtr blk ofs) (or_introl Hg)).
    + rewrite Hg. reflexivity.
  - rewrite Hg. reflexivity.
Qed.

Theorem gamma_cell_join_r : forall live c1 c2 cb,
  cell_wf c1 -> cell_wf c2 ->
  gamma_cell live c2 cb -> gamma_cell live (cell_join c1 c2) cb.
Proof.
  intros live c1 c2 [| n | blk ofs | ] H1 H2 Hg; simpl in *.
  - rewrite Hg, andb_false_r. reflexivity.
  - destruct Hg as [Hr Hg]. split; [exact Hr |].
    exact (CvalLattice.cv_join_sound init_sc _ _ H1 H2 (CvalTypes.CCInt n) (or_intror Hg)).
  - destruct (live blk).
    + exact (CvalLattice.cv_join_sound init_sc _ _ H1 H2 (CvalTypes.CCPtr blk ofs) (or_intror Hg)).
    + rewrite Hg, orb_true_r. reflexivity.
  - rewrite Hg, orb_true_r. reflexivity.
Qed.

Theorem gamma_cell_top_byte : forall live n,
  0 <= n < 256 -> gamma_cell live cell_top_byte (CBVal n).
Proof.
  intros live n Hn. split; [exact Hn |].
  unfold cell_top_byte, cell_byte_range; simpl.
  unfold IvalSpec.gamma; simpl. repeat split; try lia.
  rewrite Z.mod_1_r. reflexivity.
Qed.

Theorem gamma_cell_byte : forall live n,
  0 <= n < 256 -> gamma_cell live (cell_byte n) (CBVal n).
Proof.
  intros live n Hn. split; [exact Hn |].
  unfold cell_byte; simpl. left. apply Z.mod_small. exact Hn.
Qed.

Theorem gamma_cell_zero : forall live,
  gamma_cell live cell_zero (CBVal 0).
Proof.
  intro live. split; [lia |].
  unfold cell_zero, CvalOffsetmapBridge.cvou_zero, CvalSpec.cv_singleton_zero; simpl.
  left. reflexivity.
Qed.

Theorem gamma_cell_uninit : forall live,
  gamma_cell live cell_uninit CBUndef.
Proof. intro live. reflexivity. Qed.

Theorem gamma_cell_ptr : forall live b ofs,
  0 < b -> live b = true ->
  gamma_cell live (cell_ptr b ofs) (CBPtrFrag b ofs).
Proof.
  intros live b ofs Hb Hl. unfold gamma_cell. rewrite Hl.
  unfold cell_ptr. rewrite (proj2 (Z.ltb_lt 0 b) Hb). simpl.
  rewrite Z.eqb_refl. split; [exact Hb | left; reflexivity].
Qed.

(** Concrete multi-block memory representation for internal soundness theorems. *)
Definition conc_mem : Type := base_id -> Z -> conc_byte.

Definition gamma_block (live : base_id -> bool) (bm : block_mem) (cm : Z -> conc_byte) : Prop :=
  forall q, 0 <= q < bm_size bm -> gamma_cell live (block_raw_byte bm q) (cm q).

Definition gamma_state (live : base_id -> bool) (st : init_state) (cm : conc_mem) : Prop :=
  st_bottom st = false /\
  forall b bm,
    state_find_block b st = Some bm ->
    bm_live bm = true ->
    live b = true /\ gamma_block live bm (cm b).
