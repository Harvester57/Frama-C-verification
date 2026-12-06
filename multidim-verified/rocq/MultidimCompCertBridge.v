(** * MultidimCompCertBridge: the multidim tree model against CompCert 3.18

    Direct bridge from the concrete tree model of [MultidimTypes] ([ctree],
    [cread], [cupd], [gamma]) to [compcert.common.Memory],
    [compcert.cfrontend.Ctypes], [compcert.cfrontend.Clight] and
    [compcert.cfrontend.ClightBigstep].  No CompCert type, function or
    semantics is re-declared here: sizes and layouts are [Ctypes.sizeof],
    [Ctypes.field_offset] and [Ctypes.union_field_offset], memory accesses
    are [Mem.load], [Mem.loadbytes] and [Mem.store], executions are
    [ClightBigstep.exec_stmt].

    Design choices.

    - Types.  [tree_at ce ty m b ofs t] decodes the bytes of block [b] from
      offset [ofs] at the C type [ty] into the tree [t], for the types built
      from [Tint I32 Signed], [Tarray], [Tstruct] and [Tunion] over the
      composite environment [ce].  No other type has a tree.
    - Leaves.  A leaf is what [Mem.load Mint32] returns: [CInt (Int.signed n)]
      for [Vint n], [CUninit] for [Vundef] ([load_int32_cases]: nothing else
      is ever loaded).  No byte order is assumed and no byte is decoded by
      hand: only [Mem.load_store_same] and [Mem.load_store_other] are used.
    - Arrays.  Cell [i] of [Tarray ty n] is at [ofs + sizeof ce ty * i], for
      [0 <= i < n] only: the cells of the tree outside the object are not
      constrained by the memory.
    - Structs.  The field [f] is the field [Z.pos f] of the tree.  Only the
      members laid out as [Full] by [field_offset] (no bit-field) are
      related to the memory; the other fields of the tree are free.
    - Unions.  [CUnion (Z.pos f) t rest] is the member [f] (laid out as
      [Full]) decoded at its type, and the residue [rest] described byte by
      byte: [rest] is an array whose cell [k], for
      [sizeof ce ty_f <= k < co_sizeof co], is the leaf of the byte at
      [ofs + k] read by [Mem.loadbytes] ([leaf_of_memval]).  The theorems
      on unions cover the active member only, plus the reading of an [int]
      member when the active one is an [int] too.
    - Field identifiers of the abstract memories are [Z.pos f] as well, and
      the temporary [i] of the loop is the symbol [Z.pos i] of the
      segmentation bounds.
    - Clight.  The loop [for (i = 0; i < N; i++) a[i] = v;] and the update
      [s.tag = c; s.val = w;] are Clight statements run by
      [ClightBigstep.exec_stmt]; the theorems hold for every execution
      (they invert the derivation), and [bridge_init_for_exec] builds one
      execution of the loop.  [a] and [s] are locals or globals
      ([var_block]), [i] is a temporary.
    - Architecture.  The installed CompCert is the x86_64 port: pointers
      are 64 bits wide ([ptrofs_max_unsigned_val]).

    Every theorem below is proved; nothing is assumed in this file. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert Require Import Coqlib Maps Errors Integers AST Memdata Memory Values Globalenvs Events.
From compcert Require Import Ctypes Cop Clight ClightBigstep.
From MultidimVerified Require Import MultidimTypes Segmentation.
From IvalVerified Require IvalSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: decoding a block into a tree                                   *)
(** ========================================================================= *)

Abbreviation tint := (Tint I32 Signed noattr).

(** The leaf of a value loaded at [Mint32]. *)
Definition leaf_of_val (v : val) : cval :=
  match v with
  | Vint n => CInt (Int.signed n)
  | _ => CUninit
  end.

(** The leaf of one byte of the residue of a union.  A fragment of a pointer
    is the pointer; a fragment of anything else has no integer content and
    is read as uninitialized. *)
Definition leaf_of_memval (mv : memval) : cval :=
  match mv with
  | Undef => CUninit
  | Byte x => CInt (Byte.unsigned x)
  | Fragment (Vptr b o) _ _ => CPtr (Z.pos b) (Ptrofs.unsigned o)
  | Fragment _ _ _ => CUninit
  end.

(** The bytes [ofs + lo .. ofs + hi - 1], one leaf each. *)
Definition residue_at (m : Mem.mem) (b : block) (ofs lo hi : Z) (rest : ctree) : Prop :=
  match rest with
  | CArr cells =>
    forall k, lo <= k < hi ->
      exists mv, Mem.loadbytes m b (ofs + k) 1 = Some [mv] /\ cells k = CLeaf (leaf_of_memval mv)
  | _ => False
  end.

Fixpoint tree_at (ce : composite_env) (ty : type) (m : Mem.mem) (b : block) (ofs : Z)
    (t : ctree) {struct t} : Prop :=
  match t with
  | CLeaf c =>
    match ty with
    | Tint I32 Signed _ => exists v, Mem.load Mint32 m b ofs = Some v /\ c = leaf_of_val v
    | _ => False
    end
  | CArr cells =>
    match ty with
    | Tarray ty' n _ =>
      forall i, 0 <= i < n -> tree_at ce ty' m b (ofs + sizeof ce ty' * i) (cells i)
    | _ => False
    end
  | CStruct flds =>
    match ty with
    | Tstruct id _ =>
      exists co, ce ! id = Some co /\ co_su co = Struct /\
        forall f tyf delta,
          field_type f (co_members co) = OK tyf ->
          field_offset ce f (co_members co) = OK (delta, Full) ->
          tree_at ce tyf m b (ofs + delta) (flds (Z.pos f))
    | _ => False
    end
  | CUnion act t' rest =>
    match ty with
    | Tunion id _ =>
      exists co f tyf, ce ! id = Some co /\ co_su co = Union /\ act = Z.pos f /\
        field_type f (co_members co) = OK tyf /\
        union_field_offset ce f (co_members co) = OK (0, Full) /\
        tree_at ce tyf m b ofs t' /\
        residue_at m b ofs (sizeof ce tyf) (co_sizeof co) rest
    | _ => False
    end
  end.

(** A [Mint32] load never returns anything but an integer or [Vundef]. *)
Lemma load_int32_cases : forall m b ofs v,
  Mem.load Mint32 m b ofs = Some v -> v = Vundef \/ exists n, v = Vint n.
Proof.
  intros m b ofs v H. apply Mem.load_type in H.
  destruct v; try (vm_compute in H; contradiction); try (vm_compute in H; discriminate H).
  - left. reflexivity.
  - right. eexists. reflexivity.
Qed.

Lemma tree_at_leaf_inv : forall ce ty m b ofs c,
  tree_at ce ty m b ofs (CLeaf c) ->
  exists a v, ty = Tint I32 Signed a /\ Mem.load Mint32 m b ofs = Some v /\ c = leaf_of_val v.
Proof.
  intros ce ty m b ofs c H.
  destruct ty as [ | sz sg a | sg a | fl a | t0 a | t0 n a | args res cc | id a | id a ];
    simpl in H; try contradiction.
  destruct sz; try contradiction. destruct sg; try contradiction.
  destruct H as (v & L & E). exists a, v. auto.
Qed.

Lemma tree_at_int_inv : forall ce a m b ofs t,
  tree_at ce (Tint I32 Signed a) m b ofs t ->
  exists v, t = CLeaf (leaf_of_val v) /\ Mem.load Mint32 m b ofs = Some v.
Proof.
  intros ce a m b ofs t H. destruct t as [c | cells | flds | act t' rest]; simpl in H;
    try contradiction.
  destruct H as (v & L & E). exists v. subst c. auto.
Qed.

Lemma tree_at_int_intro : forall ce a m b ofs v,
  Mem.load Mint32 m b ofs = Some v -> tree_at ce (Tint I32 Signed a) m b ofs (CLeaf (leaf_of_val v)).
Proof.
  intros ce a m b ofs v H. simpl. exists v. split; [exact H | reflexivity].
Qed.

Lemma tree_at_array_inv : forall ce ty n a m b ofs t,
  tree_at ce (Tarray ty n a) m b ofs t ->
  exists cells, t = CArr cells /\
    forall i, 0 <= i < n -> tree_at ce ty m b (ofs + sizeof ce ty * i) (cells i).
Proof.
  intros ce ty n a m b ofs t H. destruct t as [c | cells | flds | act t' rest]; simpl in H;
    try contradiction.
  exists cells. auto.
Qed.

Lemma tree_at_struct_inv : forall ce id a m b ofs t,
  tree_at ce (Tstruct id a) m b ofs t ->
  exists flds co, t = CStruct flds /\ ce ! id = Some co /\ co_su co = Struct /\
    forall f tyf delta,
      field_type f (co_members co) = OK tyf ->
      field_offset ce f (co_members co) = OK (delta, Full) ->
      tree_at ce tyf m b (ofs + delta) (flds (Z.pos f)).
Proof.
  intros ce id a m b ofs t H. destruct t as [c | cells | flds | act t' rest]; simpl in H;
    try contradiction.
  destruct H as (co & H1 & H2 & H3). exists flds, co. auto.
Qed.

Lemma tree_at_union_inv : forall ce id a m b ofs t,
  tree_at ce (Tunion id a) m b ofs t ->
  exists co f tyf t' rest, t = CUnion (Z.pos f) t' rest /\ ce ! id = Some co /\
    co_su co = Union /\ field_type f (co_members co) = OK tyf /\
    union_field_offset ce f (co_members co) = OK (0, Full) /\
    tree_at ce tyf m b ofs t' /\
    residue_at m b ofs (sizeof ce tyf) (co_sizeof co) rest.
Proof.
  intros ce id a m b ofs t H. destruct t as [c | cells | flds | act t' rest]; simpl in H;
    try contradiction.
  destruct H as (co & f & tyf & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  exists co, f, tyf, t', rest. subst act. repeat split; assumption.
Qed.

(** ========================================================================= *)
(** Section 2: sizes and the frame property                                   *)
(** ========================================================================= *)

Lemma co_alignof_gt0 : forall co, co_alignof co > 0.
Proof.
  intros co. destruct (co_alignof_two_p co) as [n E]. rewrite E. apply two_power_nat_pos.
Qed.

Lemma co_sizeof_ge : forall ce id co,
  composite_env_consistent ce -> ce ! id = Some co ->
  sizeof_composite ce (co_su co) (co_members co) <= co_sizeof co.
Proof.
  intros ce id co Hc Hid. pose proof (co_consistent_sizeof _ _ (Hc id co Hid)) as E.
  rewrite E. apply align_le. apply co_alignof_gt0.
Qed.

Lemma struct_field_range : forall ce id co f tyf delta,
  composite_env_consistent ce -> ce ! id = Some co -> co_su co = Struct ->
  field_type f (co_members co) = OK tyf ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  0 <= delta /\ delta + sizeof ce tyf <= co_sizeof co.
Proof.
  intros ce id co f tyf delta Hc Hid Hsu Ht Ho.
  destruct (field_offset_in_range _ _ _ _ _ Ho Ht) as [A B].
  pose proof (co_sizeof_ge _ _ _ Hc Hid) as C. rewrite Hsu in C. cbn [sizeof_composite] in C.
  lia.
Qed.

Lemma union_field_range : forall ce id co f tyf,
  composite_env_consistent ce -> ce ! id = Some co -> co_su co = Union ->
  field_type f (co_members co) = OK tyf ->
  union_field_offset ce f (co_members co) = OK (0, Full) ->
  sizeof ce tyf <= co_sizeof co.
Proof.
  intros ce id co f tyf Hc Hid Hsu Ht Ho.
  destruct (union_field_offset_in_range_gen _ _ _ _ _ _ Ho Ht) as [_ [A B]].
  pose proof (co_sizeof_ge _ _ _ Hc Hid) as C. rewrite Hsu in C. cbn [sizeof_composite] in C.
  cbv [layout_start layout_width bitsizeof] in B. lia.
Qed.

Lemma struct_fields_disjoint : forall ce ms f1 d1 ty1 f2 d2 ty2,
  field_offset ce f1 ms = OK (d1, Full) -> field_type f1 ms = OK ty1 ->
  field_offset ce f2 ms = OK (d2, Full) -> field_type f2 ms = OK ty2 ->
  f1 <> f2 ->
  d1 + sizeof ce ty1 <= d2 \/ d2 + sizeof ce ty2 <= d1.
Proof.
  intros ce ms f1 d1 ty1 f2 d2 ty2 O1 T1 O2 T2 Hne.
  pose proof (field_offset_no_overlap _ _ _ _ _ _ _ _ _ _ O1 T1 O2 T2 Hne) as H.
  cbv [layout_start layout_width bitsizeof] in H. lia.
Qed.

(** A [Mint32] store outside the bytes of an object keeps its tree. *)
Lemma tree_at_store_other : forall ce, composite_env_consistent ce ->
  forall t ty m b ofs b' o v m',
  Mem.store Mint32 m b' o v = Some m' ->
  b' <> b \/ o + 4 <= ofs \/ ofs + sizeof ce ty <= o ->
  tree_at ce ty m b ofs t -> tree_at ce ty m' b ofs t.
Proof.
  intros ce Hc. induction t as [c | cells IH | flds IH | act t' IHt rest _];
    intros ty m b ofs b' o v m' Hst Hd H.
  - destruct (tree_at_leaf_inv _ _ _ _ _ _ H) as (a & w & -> & L & E).
    simpl. exists w. split; [| exact E]. rewrite <- L.
    eapply Mem.load_store_other; [exact Hst |]. simpl in Hd. simpl.
    destruct Hd as [Hd | [Hd | Hd]]; [left; congruence | right; right; lia | right; left; lia].
  - destruct ty as [ | sz sg a | sg a | fl a | t0 a | t0 n a | args res cc | id a | id a ];
      simpl in H; try contradiction.
    simpl. intros i Hi. eapply IH; [exact Hst | | apply H; exact Hi].
    simpl in Hd. pose proof (sizeof_pos ce t0) as Hp.
    destruct Hd as [Hd | [Hd | Hd]]; [left; exact Hd | right; left; nia | right; right; nia].
  - destruct ty as [ | sz sg a | sg a | fl a | t0 a | t0 n a | args res cc | id a | id a ];
      simpl in H; try contradiction.
    destruct H as (co & Hid & Hsu & Hall). simpl. exists co. split; [exact Hid |].
    split; [exact Hsu |]. intros f tyf delta Ht Ho.
    eapply IH; [exact Hst | | apply Hall; assumption].
    destruct (struct_field_range _ _ _ _ _ _ Hc Hid Hsu Ht Ho) as [A B].
    simpl in Hd. rewrite Hid in Hd.
    destruct Hd as [Hd | [Hd | Hd]]; [left; exact Hd | right; left; lia | right; right; lia].
  - destruct ty as [ | sz sg a | sg a | fl a | t0 a | t0 n a | args res cc | id a | id a ];
      simpl in H; try contradiction.
    destruct H as (co & f & tyf & Hid & Hsu & Hact & Ht & Ho & Hsub & Hres).
    pose proof (union_field_range _ _ _ _ _ Hc Hid Hsu Ht Ho) as Hr.
    pose proof (sizeof_pos ce tyf) as Hp.
    simpl in Hd. rewrite Hid in Hd.
    simpl. exists co, f, tyf. repeat (split; [assumption |]). split.
    + eapply IHt; [exact Hst | | exact Hsub].
      destruct Hd as [Hd | [Hd | Hd]]; [left; exact Hd | right; left; lia | right; right; lia].
    + destruct rest as [c | cells | flds | act2 t2 rest2]; simpl in Hres; try contradiction.
      simpl. intros k Hk. destruct (Hres k Hk) as (mv & L & E). exists mv. split; [| exact E].
      rewrite <- L. eapply Mem.loadbytes_store_other; [exact Hst |]. simpl.
      destruct Hd as [Hd | [Hd | Hd]]; [left; congruence | right; right; right; lia |
                                         right; right; left; lia].
Qed.

(** ========================================================================= *)
(** Section 3: access paths, stores and loads                                 *)
(** ========================================================================= *)

(** [path_at ce ty t p d]: in an object of type [ty] whose tree is [t], the
    path [p] leads to an [int] leaf at the relative offset [d].  A union
    step follows the active member only. *)
Inductive path_at (ce : composite_env) : type -> ctree -> list pstep -> Z -> Prop :=
| pa_nil : forall a c, path_at ce (Tint I32 Signed a) (CLeaf c) [] 0
| pa_idx : forall ty n a cells i p d,
    0 <= i < n -> path_at ce ty (cells i) p d ->
    path_at ce (Tarray ty n a) (CArr cells) (PIdx i :: p) (sizeof ce ty * i + d)
| pa_fld : forall id a co f tyf delta flds p d,
    ce ! id = Some co -> co_su co = Struct ->
    field_type f (co_members co) = OK tyf ->
    field_offset ce f (co_members co) = OK (delta, Full) ->
    path_at ce tyf (flds (Z.pos f)) p d ->
    path_at ce (Tstruct id a) (CStruct flds) (PFld (Z.pos f) :: p) (delta + d)
| pa_ufld : forall id a co f tyf t' rest p d,
    ce ! id = Some co -> co_su co = Union ->
    field_type f (co_members co) = OK tyf ->
    union_field_offset ce f (co_members co) = OK (0, Full) ->
    path_at ce tyf t' p d ->
    path_at ce (Tunion id a) (CUnion (Z.pos f) t' rest) (PUFld (Z.pos f) :: p) d.

Lemma path_at_range : forall ce, composite_env_consistent ce ->
  forall ty t p d, path_at ce ty t p d -> 0 <= d /\ d + 4 <= sizeof ce ty.
Proof.
  intros ce Hc ty t p d H. induction H as
    [a c | ty n a cells i p d Hi Hp IH | id a co f tyf delta flds p d Hid Hsu Ht Ho Hp IH
     | id a co f tyf t' rest p d Hid Hsu Ht Ho Hp IH].
  - simpl. lia.
  - simpl. nia.
  - destruct (struct_field_range _ _ _ _ _ _ Hc Hid Hsu Ht Ho) as [A B].
    simpl. rewrite Hid. lia.
  - pose proof (union_field_range _ _ _ _ _ Hc Hid Hsu Ht Ho) as B.
    simpl. rewrite Hid. lia.
Qed.

(** The relation of [cupd] for a store of the integer [n]. *)
Definition set_int (n : int) : ctree -> ctree -> Prop :=
  fun _ t' => t' = CLeaf (CInt (Int.signed n)).

(** Store at the end of a path: the new block decodes into the tree updated
    by [cupd] along the same path. *)
Theorem bridge_store_path : forall ce, composite_env_consistent ce ->
  forall ty t p d, path_at ce ty t p d ->
  forall m b ofs n m',
    tree_at ce ty m b ofs t ->
    Mem.store Mint32 m b (ofs + d) (Vint n) = Some m' ->
    exists t', cupd (set_int n) p t t' /\ tree_at ce ty m' b ofs t'.
Proof.
  intros ce Hc ty t p d H. induction H as
    [a c | ty n a cells i p d Hi Hp IH | id a co f tyf delta flds p d Hid Hsu Ht Ho Hp IH
     | id a co f tyf t' rest p d Hid Hsu Ht Ho Hp IH]; intros m b ofs x m' Htree Hst.
  - exists (CLeaf (CInt (Int.signed x))). split; [constructor; reflexivity |].
    simpl. exists (Vint x). split; [| reflexivity].
    rewrite Z.add_0_r in Hst. apply Mem.load_store_same in Hst. exact Hst.
  - simpl in Htree. rewrite Z.add_assoc in Hst.
    destruct (IH m b (ofs + sizeof ce ty * i) x m' (Htree i Hi) Hst) as (c' & Hup & Hc').
    exists (CArr (zupd cells i c')). split; [constructor; exact Hup |].
    simpl. intros j Hj. unfold zupd. destruct (Z.eqb j i) eqn:E.
    + apply Z.eqb_eq in E. subst j. exact Hc'.
    + apply Z.eqb_neq in E. eapply (tree_at_store_other ce Hc); [exact Hst | | apply Htree; exact Hj].
      destruct (path_at_range ce Hc _ _ _ _ Hp) as [A B]. right.
      destruct (Z_lt_dec i j); [left | right]; nia.
  - simpl in Htree. destruct Htree as (co' & Hid' & _ & Hall).
    rewrite Hid in Hid'. inversion Hid'; subst co'. rewrite Z.add_assoc in Hst.
    destruct (IH m b (ofs + delta) x m' (Hall f tyf delta Ht Ho) Hst) as (c' & Hup & Hc').
    exists (CStruct (fun fj => if Z.eqb fj (Z.pos f) then c' else flds fj)).
    split; [constructor; exact Hup |].
    simpl. exists co. split; [exact Hid |]. split; [exact Hsu |].
    intros f2 ty2 d2 Ht2 Ho2.
    change (tree_at ce ty2 m' b (ofs + d2)
              (if Z.eqb (Z.pos f2) (Z.pos f) then c' else flds (Z.pos f2))).
    destruct (Z.eqb (Z.pos f2) (Z.pos f)) eqn:E.
    + apply Z.eqb_eq in E. inversion E; subst f2.
      rewrite Ht in Ht2. inversion Ht2; subst ty2.
      rewrite Ho in Ho2. inversion Ho2; subst d2. exact Hc'.
    + apply Z.eqb_neq in E. assert (Hne : f <> f2) by congruence.
      eapply (tree_at_store_other ce Hc); [exact Hst | | apply Hall; assumption].
      destruct (path_at_range ce Hc _ _ _ _ Hp) as [A B].
      pose proof (struct_fields_disjoint _ _ _ _ _ _ _ _ Ho Ht Ho2 Ht2 Hne) as D.
      pose proof (sizeof_pos ce ty2) as P2. right. lia.
  - simpl in Htree. destruct Htree as (co' & f' & tyf' & Hid' & _ & Hact & Ht' & Ho' & Hsub & Hres).
    rewrite Hid in Hid'. inversion Hid'; subst co'. inversion Hact; subst f'.
    rewrite Ht in Ht'. inversion Ht'; subst tyf'.
    destruct (IH m b ofs x m' Hsub Hst) as (c' & Hup & Hc').
    exists (CUnion (Z.pos f) c' rest). split; [constructor; exact Hup |].
    simpl. exists co, f, tyf. split; [exact Hid |]. split; [exact Hsu |]. split; [reflexivity |].
    split; [exact Ht |]. split; [exact Ho |]. split; [exact Hc' |].
    destruct rest as [c | cells | flds | act2 t2 rest2]; simpl in Hres; try contradiction.
    simpl. intros k Hk. destruct (Hres k Hk) as (mv & L & E). exists mv. split; [| exact E].
    rewrite <- L. eapply Mem.loadbytes_store_other; [exact Hst |]. simpl.
    destruct (path_at_range ce Hc _ _ _ _ Hp) as [A B]. right. right. right. lia.
Qed.

(** Load at the end of a path: the loaded value is the leaf that [cread]
    finds along the same path. *)
Theorem bridge_load_path : forall ce ty t p d, path_at ce ty t p d ->
  forall m b ofs,
    tree_at ce ty m b ofs t ->
    exists v, Mem.load Mint32 m b (ofs + d) = Some v /\ cread p t (CLeaf (leaf_of_val v)).
Proof.
  intros ce ty t p d H. induction H as
    [a c | ty n a cells i p d Hi Hp IH | id a co f tyf delta flds p d Hid Hsu Ht Ho Hp IH
     | id a co f tyf t' rest p d Hid Hsu Ht Ho Hp IH]; intros m b ofs Htree.
  - simpl in Htree. destruct Htree as (v & L & E). exists v. rewrite Z.add_0_r.
    split; [exact L |]. subst c. constructor.
  - simpl in Htree. destruct (IH m b _ (Htree i Hi)) as (v & L & R). exists v.
    rewrite Z.add_assoc. split; [exact L | constructor; exact R].
  - simpl in Htree. destruct Htree as (co' & Hid' & _ & Hall).
    rewrite Hid in Hid'. inversion Hid'; subst co'.
    destruct (IH m b _ (Hall f tyf delta Ht Ho)) as (v & L & R). exists v.
    rewrite Z.add_assoc. split; [exact L | constructor; exact R].
  - simpl in Htree. destruct Htree as (co' & f' & tyf' & Hid' & _ & Hact & Ht' & Ho' & Hsub & Hres).
    rewrite Hid in Hid'. inversion Hid'; subst co'. inversion Hact; subst f'.
    rewrite Ht in Ht'. inversion Ht'; subst tyf'.
    destruct (IH m b ofs Hsub) as (v & L & R). exists v.
    split; [exact L | constructor; exact R].
Qed.

(** A load after a store at the same path returns the stored integer. *)
Theorem bridge_load_store_path : forall ce, composite_env_consistent ce ->
  forall ty t p d, path_at ce ty t p d ->
  forall m b ofs n m',
    tree_at ce ty m b ofs t ->
    Mem.store Mint32 m b (ofs + d) (Vint n) = Some m' ->
    Mem.load Mint32 m' b (ofs + d) = Some (Vint n) /\
    exists t', cupd (set_int n) p t t' /\ tree_at ce ty m' b ofs t' /\
               cread p t' (CLeaf (CInt (Int.signed n))).
Proof.
  intros ce Hc ty t p d Hp m b ofs n m' Htree Hst.
  assert (L : Mem.load Mint32 m' b (ofs + d) = Some (Vint n))
    by (apply Mem.load_store_same in Hst; exact Hst).
  split; [exact L |].
  destruct (bridge_store_path ce Hc ty t p d Hp m b ofs n m' Htree Hst) as (t' & Hup & Ht').
  exists t'. split; [exact Hup |]. split; [exact Ht' |].
  assert (Hp' : path_at ce ty t' p d).
  { clear - Hp Hup. revert t' Hup. induction Hp as
      [a c | ty k a cells i p d Hi Hp IH | id a co f tyf delta flds p d Hid Hsu Ht Ho Hp IH
       | id a co f tyf t0 rest p d Hid Hsu Ht Ho Hp IH]; intros t' Hup; inversion Hup; subst.
    - match goal with H : set_int _ _ _ |- _ => unfold set_int in H; subst end. constructor.
    - constructor; [exact Hi |]. unfold zupd. rewrite Z.eqb_refl. apply IH. assumption.
    - econstructor; try eassumption. rewrite Z.eqb_refl. apply IH. assumption.
    - econstructor; try eassumption. apply IH. assumption.
    - congruence. }
  destruct (bridge_load_path ce ty t' p d Hp' m' b ofs Ht') as (v & Lv & R).
  rewrite L in Lv. inversion Lv; subst v. exact R.
Qed.

(** ========================================================================= *)
(** Section 4: the named access paths                                         *)
(** ========================================================================= *)

Lemma path_int : forall ce a m b ofs t,
  tree_at ce (Tint I32 Signed a) m b ofs t -> path_at ce (Tint I32 Signed a) t [] 0.
Proof.
  intros ce a m b ofs t H. destruct (tree_at_int_inv _ _ _ _ _ _ H) as (v & -> & _). constructor.
Qed.

(** [a[i]] in [int a[n]]. *)
Lemma path_cell : forall ce n a m b ofs t i,
  tree_at ce (Tarray tint n a) m b ofs t -> 0 <= i < n ->
  path_at ce (Tarray tint n a) t [PIdx i] (4 * i).
Proof.
  intros ce n a m b ofs t i H Hi.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells & -> & Hall).
  replace (4 * i) with (sizeof ce tint * i + 0) by (change (sizeof ce tint) with 4; lia).
  constructor; [exact Hi |]. eapply path_int. apply Hall. exact Hi.
Qed.

(** [s.f] for an [int] member [f] of a struct. *)
Lemma path_field : forall ce id a co f af delta m b ofs t,
  tree_at ce (Tstruct id a) m b ofs t -> ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  path_at ce (Tstruct id a) t [PFld (Z.pos f)] delta.
Proof.
  intros ce id a co f af delta m b ofs t H Hid Ht Ho.
  destruct (tree_at_struct_inv _ _ _ _ _ _ _ H) as (flds & co' & -> & Hid' & Hsu & Hall).
  rewrite Hid in Hid'. inversion Hid'; subst co'.
  replace delta with (delta + 0) by lia.
  eapply pa_fld; try eassumption. eapply path_int. apply Hall; eassumption.
Qed.

(** [a[i].f] in an array of structs. *)
Lemma path_cell_field : forall ce id a n aa co f af delta m b ofs t i,
  tree_at ce (Tarray (Tstruct id a) n aa) m b ofs t -> 0 <= i < n ->
  ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  path_at ce (Tarray (Tstruct id a) n aa) t [PIdx i; PFld (Z.pos f)]
    (sizeof ce (Tstruct id a) * i + delta).
Proof.
  intros ce id a n aa co f af delta m b ofs t i H Hi Hid Ht Ho.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells & -> & Hall).
  constructor; [exact Hi |]. eapply path_field; try eassumption. apply Hall. exact Hi.
Qed.

(** [a[i][j]] in [int a[n1][n2]]. *)
Lemma path_cell_cell : forall ce n1 a1 n2 a2 m b ofs t i j,
  tree_at ce (Tarray (Tarray tint n2 a2) n1 a1) m b ofs t -> 0 <= i < n1 -> 0 <= j < n2 ->
  path_at ce (Tarray (Tarray tint n2 a2) n1 a1) t [PIdx i; PIdx j]
    (sizeof ce (Tarray tint n2 a2) * i + 4 * j).
Proof.
  intros ce n1 a1 n2 a2 m b ofs t i j H Hi Hj.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells & -> & Hall).
  constructor; [exact Hi |]. eapply path_cell; [apply Hall; exact Hi | exact Hj].
Qed.

(** [u.f] for the active [int] member [f] of a union. *)
Lemma path_union_member : forall ce id a co f af m b ofs t' rest,
  tree_at ce (Tunion id a) m b ofs (CUnion (Z.pos f) t' rest) -> ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  path_at ce (Tunion id a) (CUnion (Z.pos f) t' rest) [PUFld (Z.pos f)] 0.
Proof.
  intros ce id a co f af m b ofs t' rest H Hid Ht. simpl in H.
  destruct H as (co' & f' & tyf' & Hid' & Hsu & Hact & Ht' & Ho' & Hsub & Hres).
  rewrite Hid in Hid'. inversion Hid'; subst co'. inversion Hact; subst f'.
  rewrite Ht in Ht'. inversion Ht'; subst tyf'.
  eapply pa_ufld; try eassumption. eapply path_int. exact Hsub.
Qed.

(** *** Stores *)

(** [a[i] = v].  The tree after the store is explicit, and no premise on
    the composite environment is needed. *)
Lemma store_int_array_cell : forall ce n a m b ofs cells i v m',
  tree_at ce (Tarray tint n a) m b ofs (CArr cells) -> 0 <= i < n ->
  Mem.store Mint32 m b (ofs + 4 * i) (Vint v) = Some m' ->
  tree_at ce (Tarray tint n a) m' b ofs (CArr (zupd cells i (CLeaf (CInt (Int.signed v))))).
Proof.
  intros ce n a m b ofs cells i v m' H Hi Hst.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells' & E' & Hall).
  inversion E'; subst cells'. change (sizeof ce tint) with 4 in Hall.
  change (forall j, 0 <= j < n ->
            tree_at ce tint m' b (ofs + 4 * j) (zupd cells i (CLeaf (CInt (Int.signed v)))  j)).
  intros j Hj. unfold zupd. destruct (Z.eqb j i) eqn:E.
  - apply Z.eqb_eq in E. subst j. apply (tree_at_int_intro ce noattr m' b _ (Vint v)).
    apply Mem.load_store_same in Hst. exact Hst.
  - apply Z.eqb_neq in E.
    destruct (tree_at_int_inv _ _ _ _ _ _ (Hall j Hj)) as (w & Ew & L). rewrite Ew.
    apply tree_at_int_intro. rewrite <- L.
    eapply Mem.load_store_other; [exact Hst |]. change (size_chunk Mint32) with 4.
    right. lia.
Qed.

Theorem bridge_store_array_cell : forall ce n a m b ofs t i v m',
  tree_at ce (Tarray tint n a) m b ofs t -> 0 <= i < n ->
  Mem.store Mint32 m b (ofs + 4 * i) (Vint v) = Some m' ->
  exists t', cupd (set_int v) [PIdx i] t t' /\ tree_at ce (Tarray tint n a) m' b ofs t'.
Proof.
  intros ce n a m b ofs t i v m' H Hi Hst.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells & -> & _).
  exists (CArr (zupd cells i (CLeaf (CInt (Int.signed v))))). split.
  - constructor. constructor. reflexivity.
  - eapply store_int_array_cell; eassumption.
Qed.

Theorem bridge_store_struct_field : forall ce id a co f af delta m b ofs t v m',
  composite_env_consistent ce ->
  tree_at ce (Tstruct id a) m b ofs t -> ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  Mem.store Mint32 m b (ofs + delta) (Vint v) = Some m' ->
  exists t', cupd (set_int v) [PFld (Z.pos f)] t t' /\ tree_at ce (Tstruct id a) m' b ofs t'.
Proof.
  intros ce id a co f af delta m b ofs t v m' Hc H Hid Ht Ho Hst.
  eapply (bridge_store_path ce Hc); [eapply path_field; eassumption | exact H | exact Hst].
Qed.

Theorem bridge_store_array_struct_field : forall ce id a n aa co f af delta m b ofs t i v m',
  composite_env_consistent ce ->
  tree_at ce (Tarray (Tstruct id a) n aa) m b ofs t -> 0 <= i < n ->
  ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  Mem.store Mint32 m b (ofs + (sizeof ce (Tstruct id a) * i + delta)) (Vint v) = Some m' ->
  exists t', cupd (set_int v) [PIdx i; PFld (Z.pos f)] t t' /\
             tree_at ce (Tarray (Tstruct id a) n aa) m' b ofs t'.
Proof.
  intros ce id a n aa co f af delta m b ofs t i v m' Hc H Hi Hid Ht Ho Hst.
  eapply (bridge_store_path ce Hc); [eapply path_cell_field; eassumption | exact H | exact Hst].
Qed.

Theorem bridge_store_array2_cell : forall ce n1 a1 n2 a2 m b ofs t i j v m',
  composite_env_consistent ce ->
  tree_at ce (Tarray (Tarray tint n2 a2) n1 a1) m b ofs t -> 0 <= i < n1 -> 0 <= j < n2 ->
  Mem.store Mint32 m b (ofs + (sizeof ce (Tarray tint n2 a2) * i + 4 * j)) (Vint v) = Some m' ->
  exists t', cupd (set_int v) [PIdx i; PIdx j] t t' /\
             tree_at ce (Tarray (Tarray tint n2 a2) n1 a1) m' b ofs t'.
Proof.
  intros ce n1 a1 n2 a2 m b ofs t i j v m' Hc H Hi Hj Hst.
  eapply (bridge_store_path ce Hc); [eapply path_cell_cell; eassumption | exact H | exact Hst].
Qed.

Theorem bridge_store_union_member : forall ce id a co f af m b ofs t' rest v m',
  composite_env_consistent ce ->
  tree_at ce (Tunion id a) m b ofs (CUnion (Z.pos f) t' rest) -> ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  Mem.store Mint32 m b ofs (Vint v) = Some m' ->
  cupd (set_int v) [PUFld (Z.pos f)] (CUnion (Z.pos f) t' rest)
    (CUnion (Z.pos f) (CLeaf (CInt (Int.signed v))) rest) /\
  tree_at ce (Tunion id a) m' b ofs (CUnion (Z.pos f) (CLeaf (CInt (Int.signed v))) rest).
Proof.
  intros ce id a co f af m b ofs t' rest v m' Hc H Hid Ht Hst.
  assert (Hst' : Mem.store Mint32 m b (ofs + 0) (Vint v) = Some m')
    by (rewrite Z.add_0_r; exact Hst).
  destruct (bridge_store_path ce Hc _ _ _ _ (path_union_member _ _ _ _ _ _ _ _ _ _ _ H Hid Ht)
              m b ofs v m' H Hst') as (t2 & Hup & Ht2).
  assert (E : t2 = CUnion (Z.pos f) (CLeaf (CInt (Int.signed v))) rest).
  { inversion Hup; subst.
    - match goal with H1 : cupd _ [] _ _ |- _ => inversion H1; subst end.
      match goal with H1 : set_int _ _ _ |- _ => unfold set_int in H1; subst end. reflexivity.
    - congruence. }
  subst t2. split; assumption.
Qed.

(** *** Loads *)

Theorem bridge_load_array_cell : forall ce n a m b ofs t i,
  tree_at ce (Tarray tint n a) m b ofs t -> 0 <= i < n ->
  exists v, Mem.load Mint32 m b (ofs + 4 * i) = Some v /\
            cread [PIdx i] t (CLeaf (leaf_of_val v)).
Proof.
  intros ce n a m b ofs t i H Hi.
  eapply bridge_load_path; [eapply path_cell; eassumption | exact H].
Qed.

Theorem bridge_load_struct_field : forall ce id a co f af delta m b ofs t,
  tree_at ce (Tstruct id a) m b ofs t -> ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  exists v, Mem.load Mint32 m b (ofs + delta) = Some v /\
            cread [PFld (Z.pos f)] t (CLeaf (leaf_of_val v)).
Proof.
  intros ce id a co f af delta m b ofs t H Hid Ht Ho.
  eapply bridge_load_path; [eapply path_field; eassumption | exact H].
Qed.

Theorem bridge_load_array_struct_field : forall ce id a n aa co f af delta m b ofs t i,
  tree_at ce (Tarray (Tstruct id a) n aa) m b ofs t -> 0 <= i < n ->
  ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  exists v, Mem.load Mint32 m b (ofs + (sizeof ce (Tstruct id a) * i + delta)) = Some v /\
            cread [PIdx i; PFld (Z.pos f)] t (CLeaf (leaf_of_val v)).
Proof.
  intros ce id a n aa co f af delta m b ofs t i H Hi Hid Ht Ho.
  eapply bridge_load_path; [eapply path_cell_field; eassumption | exact H].
Qed.

Theorem bridge_load_array2_cell : forall ce n1 a1 n2 a2 m b ofs t i j,
  tree_at ce (Tarray (Tarray tint n2 a2) n1 a1) m b ofs t -> 0 <= i < n1 -> 0 <= j < n2 ->
  exists v, Mem.load Mint32 m b (ofs + (sizeof ce (Tarray tint n2 a2) * i + 4 * j)) = Some v /\
            cread [PIdx i; PIdx j] t (CLeaf (leaf_of_val v)).
Proof.
  intros ce n1 a1 n2 a2 m b ofs t i j H Hi Hj.
  eapply bridge_load_path; [eapply path_cell_cell; eassumption | exact H].
Qed.

Theorem bridge_load_union_member : forall ce id a co f af m b ofs t' rest,
  tree_at ce (Tunion id a) m b ofs (CUnion (Z.pos f) t' rest) -> ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  exists v, Mem.load Mint32 m b ofs = Some v /\
            cread [PUFld (Z.pos f)] (CUnion (Z.pos f) t' rest) (CLeaf (leaf_of_val v)).
Proof.
  intros ce id a co f af m b ofs t' rest H Hid Ht.
  destruct (bridge_load_path ce _ _ _ _ (path_union_member _ _ _ _ _ _ _ _ _ _ _ H Hid Ht)
              m b ofs H) as (v & L & R).
  rewrite Z.add_0_r in L. exists v. auto.
Qed.

(** Reading a union whose active member is an [int]: the value loaded at the
    address of the union is the active leaf, and [cread] gives that leaf for
    every member [g], the active one ([cread_ufld_same]) or another one
    ([cread_ufld_other] with the active content as reinterpretation).  This
    is the byte-level reading of any other [int] member, since every member
    of a union is at offset 0. *)
Theorem bridge_union_int_read : forall ce id a m b ofs act c rest,
  tree_at ce (Tunion id a) m b ofs (CUnion act (CLeaf c) rest) ->
  exists v, Mem.load Mint32 m b ofs = Some v /\ c = leaf_of_val v /\
    forall g, cread [PUFld g] (CUnion act (CLeaf c) rest) (CLeaf (leaf_of_val v)).
Proof.
  intros ce id a m b ofs act c rest H. simpl in H.
  destruct H as (co & f & tyf & Hid & Hsu & Hact & Ht & Ho & Hsub & Hres).
  destruct (tree_at_leaf_inv ce tyf m b ofs c Hsub) as (af & v & _ & L & E).
  exists v. split; [exact L |]. split; [exact E |]. intros g. rewrite <- E.
  destruct (Z.eq_dec act g) as [-> | Hne].
  - apply cread_ufld_same. constructor.
  - eapply cread_ufld_other; [exact Hne | apply pun_self_l | constructor].
Qed.

(** ========================================================================= *)
(** Section 5: abstract containment at the level of loads                     *)
(** ========================================================================= *)

(** The array memory whose segmentation is [seg_single pad l u sub]. *)
Definition marray_single (cty : mtyp) (pad : bit) (l u : mbound) (sub : MultidimTypes.mem) :
    MultidimTypes.mem :=
  MArray cty (sg_start (seg_single pad l u sub)) (sg_segs (seg_single pad l u sub))
    (sg_pad (seg_single pad l u sub)).

Lemma gamma_single_cell : forall e cty pad l u sub cells i,
  gamma e (marray_single cty pad l u sub) (CArr cells) ->
  (eval_bound e l <= i < eval_bound e u -> gamma e sub (cells i)) /\
  (i < eval_bound e l \/ eval_bound e u <= i -> leaves_sat (gamma_bit pad) (cells i)).
Proof.
  intros e cty pad l u sub cells i H.
  unfold marray_single, seg_single in H. cbn [gamma as_arr sg_start sg_segs sg_pad] in H.
  unfold seg_sat, ab_birth in H. cbn [segs_sat segs_last fst snd] in H.
  destruct H as [[_ [Hin _]] Hpad]. split; intros Hi; [apply Hin | apply Hpad]; exact Hi.
Qed.

(** Loading cell [i] of an array abstracted by a single segment: inside the
    segment the loaded value is in the concretization of the content,
    outside it is in the concretization of the padding. *)
Theorem bridge_array_cell_in_gamma : forall ce n a m b ofs t e cty pad l u sub i,
  tree_at ce (Tarray tint n a) m b ofs t ->
  gamma e (marray_single cty pad l u sub) t -> 0 <= i < n ->
  exists v, Mem.load Mint32 m b (ofs + 4 * i) = Some v /\
    (eval_bound e l <= i < eval_bound e u -> gamma e sub (CLeaf (leaf_of_val v))) /\
    (i < eval_bound e l \/ eval_bound e u <= i -> gamma_bit pad (leaf_of_val v)).
Proof.
  intros ce n a m b ofs t e cty pad l u sub i H Hg Hi.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells & -> & Hall).
  destruct (tree_at_int_inv _ _ _ _ _ _ (Hall i Hi)) as (v & Ev & L).
  change (sizeof ce tint) with 4 in L. exists v. split; [exact L |].
  destruct (gamma_single_cell e cty pad l u sub cells i Hg) as [Hin Hout]. rewrite Ev in Hin, Hout.
  split; [exact Hin | exact Hout].
Qed.

Theorem bridge_array_cell_scalar : forall ce n a m b ofs t e cty pad l u mv sty i,
  tree_at ce (Tarray tint n a) m b ofs t ->
  gamma e (marray_single cty pad l u (MScalar mv sty)) t ->
  0 <= i < n -> eval_bound e l <= i < eval_bound e u ->
  exists v, Mem.load Mint32 m b (ofs + 4 * i) = Some v /\ gamma_mval mv (leaf_of_val v).
Proof.
  intros ce n a m b ofs t e cty pad l u mv sty i H Hg Hi Hr.
  destruct (bridge_array_cell_in_gamma _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hg Hi) as (v & L & Hin & _).
  exists v. split; [exact L | exact (Hin Hr)].
Qed.

Theorem bridge_array_cell_raw : forall ce n a m b ofs t e cty pad l u bt i,
  tree_at ce (Tarray tint n a) m b ofs t ->
  gamma e (marray_single cty pad l u (MRaw bt)) t ->
  0 <= i < n -> eval_bound e l <= i < eval_bound e u ->
  exists v, Mem.load Mint32 m b (ofs + 4 * i) = Some v /\ gamma_bit bt (leaf_of_val v).
Proof.
  intros ce n a m b ofs t e cty pad l u bt i H Hg Hi Hr.
  destruct (bridge_array_cell_in_gamma _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hg Hi) as (v & L & Hin & _).
  exists v. split; [exact L | exact (Hin Hr)].
Qed.

(** A surely initialized interval: the load returns an integer of the
    interval. *)
Lemma gamma_mval_itv_val : forall itv v,
  gamma_mval (mv_of_itv itv) (leaf_of_val v) ->
  exists x, v = Vint x /\ IvalSpec.gamma itv (Int.signed x).
Proof.
  intros itv v H. destruct v; simpl in H; try discriminate H. eexists. split; [reflexivity | exact H].
Qed.

Theorem bridge_array_cell_itv : forall ce n a m b ofs t e cty pad l u itv sty i,
  tree_at ce (Tarray tint n a) m b ofs t ->
  gamma e (marray_single cty pad l u (MScalar (mv_of_itv itv) sty)) t ->
  0 <= i < n -> eval_bound e l <= i < eval_bound e u ->
  exists x, Mem.load Mint32 m b (ofs + 4 * i) = Some (Vint x) /\
            IvalSpec.gamma itv (Int.signed x).
Proof.
  intros ce n a m b ofs t e cty pad l u itv sty i H Hg Hi Hr.
  destruct (bridge_array_cell_scalar ce n a m b ofs t e cty pad l u _ sty i H Hg Hi Hr)
    as (v & L & G).
  destruct (gamma_mval_itv_val _ _ G) as (x & -> & Gx). exists x. auto.
Qed.

(** Loading an [int] member of a struct: the value is in the concretization
    of the binding of the field, or of the padding when the field has no
    binding. *)
Theorem bridge_struct_field_in_gamma : forall ce id a co f af delta m b ofs t e ci pad flds,
  tree_at ce (Tstruct id a) m b ofs t -> gamma e (MStruct ci pad flds) t ->
  ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  exists v, Mem.load Mint32 m b (ofs + delta) = Some v /\
    match fld_find (Z.pos f) flds with
    | Some sub => gamma e sub (CLeaf (leaf_of_val v))
    | None => gamma_bit pad (leaf_of_val v)
    end.
Proof.
  intros ce id a co f af delta m b ofs t e ci pad flds H Hg Hid Ht Ho.
  destruct (tree_at_struct_inv _ _ _ _ _ _ _ H) as (cf & co' & -> & Hid' & Hsu & Hall).
  rewrite Hid in Hid'. inversion Hid'; subst co'.
  destruct (tree_at_int_inv _ _ _ _ _ _ (Hall f _ delta Ht Ho)) as (v & Ev & L).
  exists v. split; [exact L |]. cbn [gamma as_str] in Hg. specialize (Hg (Z.pos f)).
  apply flds_sat_find in Hg. rewrite Ev in Hg.
  destruct (fld_find (Z.pos f) flds); exact Hg.
Qed.

Theorem bridge_struct_field_itv : forall ce id a co f af delta m b ofs t e ci pad flds itv sty,
  tree_at ce (Tstruct id a) m b ofs t -> gamma e (MStruct ci pad flds) t ->
  ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  fld_find (Z.pos f) flds = Some (MScalar (mv_of_itv itv) sty) ->
  exists x, Mem.load Mint32 m b (ofs + delta) = Some (Vint x) /\
            IvalSpec.gamma itv (Int.signed x).
Proof.
  intros ce id a co f af delta m b ofs t e ci pad flds itv sty H Hg Hid Ht Ho Hf.
  destruct (bridge_struct_field_in_gamma _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hg Hid Ht Ho)
    as (v & L & G).
  rewrite Hf in G. destruct (gamma_mval_itv_val _ _ G) as (x & -> & Gx). exists x. auto.
Qed.

(** [a[i].f]: an array of structs abstracted by a single segment whose
    content is a struct memory. *)
Theorem bridge_array_struct_field_in_gamma :
  forall ce id a n aa co f af delta m b ofs t e cty apad l u ci pad flds i,
  tree_at ce (Tarray (Tstruct id a) n aa) m b ofs t ->
  gamma e (marray_single cty apad l u (MStruct ci pad flds)) t ->
  0 <= i < n -> eval_bound e l <= i < eval_bound e u ->
  ce ! id = Some co ->
  field_type f (co_members co) = OK (Tint I32 Signed af) ->
  field_offset ce f (co_members co) = OK (delta, Full) ->
  exists v, Mem.load Mint32 m b (ofs + (sizeof ce (Tstruct id a) * i + delta)) = Some v /\
    match fld_find (Z.pos f) flds with
    | Some sub => gamma e sub (CLeaf (leaf_of_val v))
    | None => gamma_bit pad (leaf_of_val v)
    end.
Proof.
  intros ce id a n aa co f af delta m b ofs t e cty apad l u ci pad flds i H Hg Hi Hr Hid Ht Ho.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells & -> & Hall).
  destruct (gamma_single_cell e cty apad l u _ cells i Hg) as [Hin _].
  rewrite Z.add_assoc.
  eapply bridge_struct_field_in_gamma; [apply Hall; exact Hi | exact (Hin Hr) | eassumption ..].
Qed.

(** [a[i][j]]: an array of arrays, both abstracted by a single segment. *)
Theorem bridge_array2_cell_in_gamma :
  forall ce n1 a1 n2 a2 m b ofs t e cty1 pad1 l1 u1 cty2 pad2 l2 u2 sub i j,
  tree_at ce (Tarray (Tarray tint n2 a2) n1 a1) m b ofs t ->
  gamma e (marray_single cty1 pad1 l1 u1 (marray_single cty2 pad2 l2 u2 sub)) t ->
  0 <= i < n1 -> eval_bound e l1 <= i < eval_bound e u1 ->
  0 <= j < n2 -> eval_bound e l2 <= j < eval_bound e u2 ->
  exists v,
    Mem.load Mint32 m b (ofs + (sizeof ce (Tarray tint n2 a2) * i + 4 * j)) = Some v /\
    gamma e sub (CLeaf (leaf_of_val v)).
Proof.
  intros ce n1 a1 n2 a2 m b ofs t e cty1 pad1 l1 u1 cty2 pad2 l2 u2 sub i j H Hg Hi Hri Hj Hrj.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (cells & -> & Hall).
  destruct (gamma_single_cell e cty1 pad1 l1 u1 _ cells i Hg) as [Hin _].
  destruct (bridge_array_cell_in_gamma _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hall i Hi) (Hin Hri) Hj)
    as (v & L & Gin & _).
  exists v. rewrite Z.add_assoc. split; [exact L | exact (Gin Hrj)].
Qed.

(** ========================================================================= *)
(** Section 6: the discriminated struct update                                *)
(** ========================================================================= *)

(** [struct { int tag; int val; }]. *)
Definition tagged_members (tag val : ident) : members :=
  [Member_plain tag tint; Member_plain val tint].

Lemma tagged_layout : forall ce tag val, tag <> val ->
  field_type tag (tagged_members tag val) = OK tint /\
  field_type val (tagged_members tag val) = OK tint /\
  field_offset ce tag (tagged_members tag val) = OK (0, Full) /\
  field_offset ce val (tagged_members tag val) = OK (4, Full).
Proof.
  intros ce tag val Hne. unfold tagged_members, field_offset.
  cbn [field_type field_offset_rec name_member type_member].
  destruct (ident_eq tag tag) as [_ | Hx]; [| congruence].
  destruct (ident_eq val tag) as [Hx | _]; [congruence |].
  destruct (ident_eq val val) as [_ | Hx]; [| congruence].
  repeat split; reflexivity.
Qed.

(** The struct memory of the two fields, both singletons. *)
Definition tagged_mem (ci : comp_id) (pad : bit) (tag val : ident) (c w : int) :
    MultidimTypes.mem :=
  MStruct ci pad
    [(Z.pos tag, MScalar (mv_of_int (Int.signed c)) (TInt 32 true));
     (Z.pos val, MScalar (mv_of_int (Int.signed w)) (TInt 32 true))].

(** The tree after [s.tag = c; s.val = w]. *)
Definition tagged_flds (flds : field_id -> ctree) (tag val : ident) (c w : int) :
    field_id -> ctree :=
  fun fj =>
    if Z.eqb fj (Z.pos val) then CLeaf (CInt (Int.signed w))
    else if Z.eqb fj (Z.pos tag) then CLeaf (CInt (Int.signed c))
    else flds fj.

Lemma tagged_flds_gamma : forall e ci pad flds tag val c w,
  tag <> val ->
  (forall fi, fi <> Z.pos tag -> fi <> Z.pos val -> leaves_sat (gamma_bit pad) (flds fi)) ->
  gamma e (tagged_mem ci pad tag val c w) (CStruct (tagged_flds flds tag val c w)).
Proof.
  intros e ci pad flds tag val c w Hne Hpad. unfold tagged_mem.
  cbn [gamma as_str flds_sat fst snd]. intros fi. unfold tagged_flds.
  destruct (Z.eqb (Z.pos tag) fi) eqn:E1.
  - apply Z.eqb_eq in E1. subst fi.
    replace (Z.eqb (Z.pos tag) (Z.pos val)) with false
      by (symmetry; apply Z.eqb_neq; congruence).
    rewrite Z.eqb_refl. cbn [gamma leaves_sat]. unfold mv_of_int, mv_of_itv, gamma_mval.
    cbn [mv_v]. apply IvalSpec.inject_singleton_sound. reflexivity.
  - destruct (Z.eqb (Z.pos val) fi) eqn:E2.
    + apply Z.eqb_eq in E2. subst fi. rewrite Z.eqb_refl.
      cbn [gamma leaves_sat]. unfold mv_of_int, mv_of_itv, gamma_mval.
      cbn [mv_v]. apply IvalSpec.inject_singleton_sound. reflexivity.
    + apply Z.eqb_neq in E1. apply Z.eqb_neq in E2.
      replace (Z.eqb fi (Z.pos val)) with false by (symmetry; apply Z.eqb_neq; congruence).
      replace (Z.eqb fi (Z.pos tag)) with false by (symmetry; apply Z.eqb_neq; congruence).
      apply Hpad; congruence.
Qed.

(** Storing the tag then the value.  The final block decodes into a tree of
    the struct memory with both fields singletons, and of the one-case
    disjunction whose valuation is [[(tag, c)]].  [gamma] does not read the
    valuation of a case, so the tag is also stated on the tree: the key
    field read by [cread] is the integer of the valuation. *)
Theorem bridge_tagged_struct_update : forall ce sid a co tag val m b ofs flds c w m1 m2,
  composite_env_consistent ce ->
  ce ! sid = Some co -> co_members co = tagged_members tag val -> tag <> val ->
  tree_at ce (Tstruct sid a) m b ofs (CStruct flds) ->
  Mem.store Mint32 m b ofs (Vint c) = Some m1 ->
  Mem.store Mint32 m1 b (ofs + 4) (Vint w) = Some m2 ->
  let t2 := CStruct (tagged_flds flds tag val c w) in
  tree_at ce (Tstruct sid a) m2 b ofs t2 /\
  (exists t1, cupd (set_int c) [PFld (Z.pos tag)] (CStruct flds) t1 /\
              cupd (set_int w) [PFld (Z.pos val)] t1 t2) /\
  cread [PFld (Z.pos tag)] t2 (CLeaf (CInt (Int.signed c))) /\
  cread [PFld (Z.pos val)] t2 (CLeaf (CInt (Int.signed w))) /\
  forall e ci pad,
    (forall fi, fi <> Z.pos tag -> fi <> Z.pos val -> leaves_sat (gamma_bit pad) (flds fi)) ->
    gamma e (tagged_mem ci pad tag val c w) t2 /\
    gamma e (MDisj ci [([(Z.pos tag, Int.signed c)], tagged_mem ci pad tag val c w)]) t2.
Proof.
  intros ce sid a co tag val m b ofs flds c w m1 m2 Hc Hid Hms Hne Htree Hs1 Hs2 t2.
  destruct (tagged_layout ce tag val Hne) as (Tt & Tv & Ot & Ov). rewrite <- Hms in Tt, Tv, Ot, Ov.
  assert (Hs1' : Mem.store Mint32 m b (ofs + 0) (Vint c) = Some m1)
    by (rewrite Z.add_0_r; exact Hs1).
  destruct (bridge_store_struct_field _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Htree Hid Tt Ot Hs1')
    as (t1 & Hup1 & Ht1).
  destruct (bridge_store_struct_field _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ht1 Hid Tv Ov Hs2)
    as (t2' & Hup2 & Ht2).
  assert (E1 : t1 = CStruct (fun fj => if Z.eqb fj (Z.pos tag)
                                       then CLeaf (CInt (Int.signed c)) else flds fj)).
  { inversion Hup1; subst.
    match goal with H1 : cupd _ [] _ _ |- _ => inversion H1; subst end.
    match goal with H1 : set_int _ _ _ |- _ => unfold set_int in H1; subst end. reflexivity. }
  subst t1.
  assert (E2 : t2' = t2).
  { inversion Hup2; subst.
    match goal with H1 : cupd _ [] _ _ |- _ => inversion H1; subst end.
    match goal with H1 : set_int _ _ _ |- _ => unfold set_int in H1; subst end. reflexivity. }
  subst t2'.
  split; [exact Ht2 |]. split; [eexists; split; [exact Hup1 | exact Hup2] |].
  assert (Rt : cread [PFld (Z.pos tag)] t2 (CLeaf (CInt (Int.signed c)))).
  { unfold t2. apply cread_fld.
    replace (tagged_flds flds tag val c w (Z.pos tag)) with (CLeaf (CInt (Int.signed c))).
    - constructor.
    - unfold tagged_flds.
      replace (Z.eqb (Z.pos tag) (Z.pos val)) with false
        by (symmetry; apply Z.eqb_neq; congruence).
      rewrite Z.eqb_refl. reflexivity. }
  assert (Rv : cread [PFld (Z.pos val)] t2 (CLeaf (CInt (Int.signed w)))).
  { unfold t2. apply cread_fld.
    replace (tagged_flds flds tag val c w (Z.pos val)) with (CLeaf (CInt (Int.signed w))).
    - constructor.
    - unfold tagged_flds. rewrite Z.eqb_refl. reflexivity. }
  split; [exact Rt |]. split; [exact Rv |].
  intros e ci pad Hpad.
  pose proof (tagged_flds_gamma e ci pad flds tag val c w Hne Hpad) as G.
  split; [exact G |]. cbn [gamma cases_sat snd]. left. exact G.
Qed.

(** ========================================================================= *)
(** Section 7: the loop-indexed array initialisation in Clight                *)
(** ========================================================================= *)

Lemma int_max_signed_val : Int.max_signed = 2147483647.
Proof. vm_compute. reflexivity. Qed.

Lemma ptrofs_max_unsigned_val : Ptrofs.max_unsigned = 18446744073709551615.
Proof. vm_compute. reflexivity. Qed.

Lemma int_signed_repr_small : forall k N,
  0 <= k <= N -> N <= Int.max_signed -> Int.signed (Int.repr k) = k.
Proof.
  intros k N Hk HN. apply Int.signed_repr. pose proof Int.min_signed_neg. lia.
Qed.

(** The address of [a[k]] as Clight computes it. *)
Lemma cell_address : forall k N,
  0 <= k <= N -> N <= Int.max_signed ->
  Ptrofs.unsigned
    (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr k)))) = 4 * k.
Proof.
  intros k N Hk HN. pose proof int_max_signed_val as E1. pose proof ptrofs_max_unsigned_val as E2.
  rewrite Ptrofs.add_zero_l. unfold Ptrofs.of_ints. rewrite (int_signed_repr_small k N Hk HN).
  unfold Ptrofs.mul. rewrite (Ptrofs.unsigned_repr 4) by lia.
  rewrite (Ptrofs.unsigned_repr k) by lia. apply Ptrofs.unsigned_repr. lia.
Qed.

(** [for (i = 0; i < N; i++) a[i] = v;] with [i] a temporary and [a] a
    local or global of type [int[N]]. *)
Definition init_cond (i : ident) (N : Z) : expr :=
  Ebinop Olt (Etempvar i tint) (Econst_int (Int.repr N) tint) tint.

Definition init_cell (a i : ident) (N : Z) : expr :=
  Ederef (Ebinop Oadd (Evar a (Tarray tint N noattr)) (Etempvar i tint) (Tpointer tint noattr))
    tint.

Definition init_body (a i : ident) (N : Z) (v : int) : statement :=
  Sassign (init_cell a i N) (Econst_int v tint).

Definition init_incr (i : ident) : statement :=
  Sset i (Ebinop Oadd (Etempvar i tint) (Econst_int (Int.repr 1) tint) tint).

Definition init_guarded (a i : ident) (N : Z) (v : int) : statement :=
  Ssequence (Sifthenelse (init_cond i N) Sskip Sbreak) (init_body a i N v).

Definition init_loop (a i : ident) (N : Z) (v : int) : statement :=
  Sloop (init_guarded a i N v) (init_incr i).

Definition init_for (a i : ident) (N : Z) (v : int) : statement :=
  Sfor (Sset i (Econst_int (Int.repr 0) tint)) (init_cond i N) (init_body a i N v) (init_incr i).

Lemma init_for_unfold : forall a i N v,
  init_for a i N v = Ssequence (Sset i (Econst_int (Int.repr 0) tint)) (init_loop a i N v).
Proof. reflexivity. Qed.

(** [a] is the block [b]: a local of the function, or a global that no local
    hides. *)
Definition var_block (ge : genv) (e : Clight.env) (a : ident) (ty : type) (b : block) : Prop :=
  e ! a = Some (b, ty) \/ (e ! a = None /\ Genv.find_symbol ge a = Some b).

(** *** Inversion of the evaluation of the expressions of the loop *)

Lemma eval_tempvar_inv : forall ge e le m i ty v,
  eval_expr ge e le m (Etempvar i ty) v -> le ! i = Some v.
Proof.
  intros ge e le m i ty v H. inversion H; subst.
  - assumption.
  - match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end.
Qed.

Lemma eval_const_inv : forall ge e le m n ty v,
  eval_expr ge e le m (Econst_int n ty) v -> v = Vint n.
Proof.
  intros ge e le m n ty v H. inversion H; subst.
  - reflexivity.
  - match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end.
Qed.

Lemma eval_binop_inv : forall ge e le m op a1 a2 ty v,
  eval_expr ge e le m (Ebinop op a1 a2 ty) v ->
  exists v1 v2, eval_expr ge e le m a1 v1 /\ eval_expr ge e le m a2 v2 /\
    sem_binary_operation (genv_cenv ge) op v1 (typeof a1) v2 (typeof a2) m = Some v.
Proof.
  intros ge e le m op a1 a2 ty v H. inversion H; subst.
  - eexists _, _. split; [eassumption |]. split; eassumption.
  - match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end.
Qed.

Lemma eval_var_array_inv : forall ge e le m a ty n att b v,
  var_block ge e a (Tarray ty n att) b ->
  eval_expr ge e le m (Evar a (Tarray ty n att)) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m a ty n att b v Hv H. inversion H; subst.
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L; subst end;
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inversion D; subst end;
    try match goal with A : access_mode _ = _ |- _ => cbn in A; discriminate A end;
    destruct Hv as [Hv | [Hv Hs]]; congruence.
Qed.

Lemma eval_var_block : forall ge e le m a ty b,
  var_block ge e a ty b -> eval_lvalue ge e le m (Evar a ty) b Ptrofs.zero Full.
Proof.
  intros ge e le m a ty b [H | [H1 H2]].
  - apply eval_Evar_local. exact H.
  - apply eval_Evar_global; assumption.
Qed.

Lemma sem_lt_int : forall ce x y m,
  sem_binary_operation ce Olt (Vint x) tint (Vint y) tint m = Some (Val.of_bool (Int.lt x y)).
Proof. reflexivity. Qed.

Lemma sem_add_int : forall ce x y m,
  sem_binary_operation ce Oadd (Vint x) tint (Vint y) tint m = Some (Vint (Int.add x y)).
Proof. reflexivity. Qed.

Lemma sem_add_ptr_int_cell : forall ce N b o x m,
  sem_binary_operation ce Oadd (Vptr b o) (Tarray tint N noattr) (Vint x) tint m =
  Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints x)))).
Proof. reflexivity. Qed.

Lemma sem_cast_int : forall x m, sem_cast (Vint x) tint tint m = Some (Vint x).
Proof. reflexivity. Qed.

Lemma bool_val_of_bool : forall x m, bool_val (Val.of_bool x) tint m = Some x.
Proof. intros [|] m; reflexivity. Qed.

Lemma int_lt_small : forall k N,
  0 <= k <= N -> N <= Int.max_signed ->
  Int.lt (Int.repr k) (Int.repr N) = if zlt k N then true else false.
Proof.
  intros k N Hk HN. unfold Int.lt.
  rewrite (int_signed_repr_small k N Hk HN). rewrite (int_signed_repr_small N N) by lia.
  reflexivity.
Qed.

Lemma int_add_one : forall k, Int.add (Int.repr k) (Int.repr 1) = Int.repr (k + 1).
Proof.
  intros k. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym; apply Int.eqm_unsigned_repr.
Qed.

(** *** Inversion of the executions of the pieces of the loop *)

Lemma exec_init_guard_inv : forall fe ge e le m i N k t le1 m1 out,
  le ! i = Some (Vint (Int.repr k)) -> 0 <= k <= N -> N <= Int.max_signed ->
  exec_stmt fe ge e le m (Sifthenelse (init_cond i N) Sskip Sbreak) t le1 m1 out ->
  le1 = le /\ m1 = m /\ ((k < N /\ out = Out_normal) \/ (k = N /\ out = Out_break)).
Proof.
  intros fe ge e le m i N k t le1 m1 out Hi Hk HN Hex. inversion Hex; subst. clear Hex.
  match goal with Hc : eval_expr _ _ _ _ (init_cond _ _) _ |- _ =>
    unfold init_cond in Hc;
    destruct (eval_binop_inv _ _ _ _ _ _ _ _ _ Hc) as (w1 & w2 & E1 & E2 & Hsem)
  end.
  apply eval_tempvar_inv in E1. rewrite Hi in E1. inversion E1; subst w1.
  apply eval_const_inv in E2. subst w2.
  cbn [typeof] in Hsem. rewrite sem_lt_int in Hsem. inversion Hsem; subst.
  match goal with B : bool_val _ _ _ = Some _ |- _ =>
    cbn [typeof init_cond] in B; rewrite bool_val_of_bool in B; inversion B; subst
  end.
  match goal with X : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
    rewrite (int_lt_small k N Hk HN) in X; destruct (zlt k N); cbv iota in X; inversion X; subst
  end.
  - split; [reflexivity |]. split; [reflexivity |]. left. split; [assumption | reflexivity].
  - split; [reflexivity |]. split; [reflexivity |]. right. split; [lia | reflexivity].
Qed.

Lemma exec_init_body_inv : forall fe ge e le m a i N v b k t le1 m1 out,
  var_block ge e a (Tarray tint N noattr) b ->
  le ! i = Some (Vint (Int.repr k)) -> 0 <= k < N -> N <= Int.max_signed ->
  exec_stmt fe ge e le m (init_body a i N v) t le1 m1 out ->
  out = Out_normal /\ le1 = le /\ Mem.store Mint32 m b (4 * k) (Vint v) = Some m1.
Proof.
  intros fe ge e le m a i N v b k t le1 m1 out Hv Hi Hk HN Hex.
  unfold init_body, init_cell in Hex. inversion Hex; subst. clear Hex.
  match goal with L : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion L; subst end.
  match goal with P : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    destruct (eval_binop_inv _ _ _ _ _ _ _ _ _ P) as (w1 & w2 & E1 & E2 & Hsem)
  end.
  apply (eval_var_array_inv _ _ _ _ _ _ _ _ _ _ Hv) in E1. subst w1.
  apply eval_tempvar_inv in E2. rewrite Hi in E2. inversion E2; subst w2.
  cbn [typeof] in Hsem. rewrite sem_add_ptr_int_cell in Hsem. inversion Hsem; subst.
  match goal with C : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply eval_const_inv in C; subst
  end.
  match goal with C : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in C; rewrite sem_cast_int in C; inversion C; subst
  end.
  match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in A; inversion A; subst
  end.
  match goal with A : access_mode _ = By_value _ |- _ => cbn in A; inversion A; subst end.
  match goal with W : Mem.storev _ _ _ _ = Some _ |- _ =>
    unfold Mem.storev in W; rewrite (cell_address k N) in W by lia
  end.
  match goal with W : (if ?c then _ else _) = Some _ |- _ => destruct c; [| discriminate W] end.
  split; [reflexivity |]. split; [reflexivity | assumption].
Qed.

Lemma exec_init_incr_inv : forall fe ge e le m i k t le1 m1 out,
  le ! i = Some (Vint (Int.repr k)) ->
  exec_stmt fe ge e le m (init_incr i) t le1 m1 out ->
  out = Out_normal /\ m1 = m /\ le1 = PTree.set i (Vint (Int.repr (k + 1))) le.
Proof.
  intros fe ge e le m i k t le1 m1 out Hi Hex.
  unfold init_incr in Hex. inversion Hex; subst. clear Hex.
  match goal with P : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    destruct (eval_binop_inv _ _ _ _ _ _ _ _ _ P) as (w1 & w2 & E1 & E2 & Hsem)
  end.
  apply eval_tempvar_inv in E1. rewrite Hi in E1. inversion E1; subst w1.
  apply eval_const_inv in E2. subst w2.
  cbn [typeof] in Hsem. rewrite sem_add_int in Hsem. inversion Hsem; subst.
  rewrite int_add_one. split; [reflexivity |]. split; reflexivity.
Qed.

(** *** The cells after [k] iterations *)

Definition init_cells (cells0 : Z -> ctree) (v : int) (k : Z) : Z -> ctree :=
  fun j => if (0 <=? j) && (j <? k) then CLeaf (CInt (Int.signed v)) else cells0 j.

Lemma init_cells_in : forall cells0 v k j,
  0 <= j < k -> init_cells cells0 v k j = CLeaf (CInt (Int.signed v)).
Proof.
  intros cells0 v k j H. unfold init_cells.
  replace ((0 <=? j) && (j <? k)) with true; [reflexivity |].
  symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma init_cells_out : forall cells0 v k j,
  j < 0 \/ k <= j -> init_cells cells0 v k j = cells0 j.
Proof.
  intros cells0 v k j H. unfold init_cells.
  destruct (0 <=? j) eqn:A; destruct (j <? k) eqn:B; cbn [andb]; try reflexivity.
  apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.

Lemma init_cells_succ : forall cells0 v k j,
  0 <= k ->
  zupd (init_cells cells0 v k) k (CLeaf (CInt (Int.signed v))) j = init_cells cells0 v (k + 1) j.
Proof.
  intros cells0 v k j Hk. unfold zupd. destruct (Z.eqb j k) eqn:E.
  - apply Z.eqb_eq in E. subst j. symmetry. apply init_cells_in. lia.
  - apply Z.eqb_neq in E. destruct (Z_lt_dec j 0) as [A | A].
    + rewrite (init_cells_out cells0 v k j), (init_cells_out cells0 v (k + 1) j) by lia.
      reflexivity.
    + destruct (Z_lt_dec j k) as [B | B].
      * rewrite (init_cells_in cells0 v k j), (init_cells_in cells0 v (k + 1) j) by lia.
        reflexivity.
      * rewrite (init_cells_out cells0 v k j), (init_cells_out cells0 v (k + 1) j) by lia.
        reflexivity.
Qed.

Lemma tree_at_array_ext : forall ce ty n a m b ofs c1 c2,
  (forall j, 0 <= j < n -> c1 j = c2 j) ->
  tree_at ce (Tarray ty n a) m b ofs (CArr c1) -> tree_at ce (Tarray ty n a) m b ofs (CArr c2).
Proof.
  intros ce ty n a m b ofs c1 c2 He H.
  destruct (tree_at_array_inv _ _ _ _ _ _ _ _ H) as (c & E & Hall). inversion E; subst c.
  change (forall i, 0 <= i < n -> tree_at ce ty m b (ofs + sizeof ce ty * i) (c2 i)).
  intros i Hi. rewrite <- (He i Hi). apply Hall. exact Hi.
Qed.

(** The invariant after [k] iterations: the counter is [k], the cells
    [0 .. k-1] hold [v] and the others are those of the initial tree. *)
Definition init_inv (ge : genv) (N : Z) (v : int) (i : ident) (b : block)
    (cells0 : Z -> ctree) (k : Z) (le : temp_env) (m : Mem.mem) : Prop :=
  0 <= k <= N /\ le ! i = Some (Vint (Int.repr k)) /\
  tree_at (genv_cenv ge) (Tarray tint N noattr) m b 0 (CArr (init_cells cells0 v k)).

Lemma init_inv_step : forall ge N v i b cells0 k le m m1,
  init_inv ge N v i b cells0 k le m -> k < N ->
  Mem.store Mint32 m b (4 * k) (Vint v) = Some m1 ->
  init_inv ge N v i b cells0 (k + 1) (PTree.set i (Vint (Int.repr (k + 1))) le) m1.
Proof.
  intros ge N v i b cells0 k le m m1 (Hk & Hi & Htree) Hlt Hst.
  split; [lia |]. split; [apply PTree.gss |].
  eapply tree_at_array_ext;
    [| eapply store_int_array_cell; [exact Htree | split; [apply Hk | exact Hlt] | exact Hst]].
  intros j Hj. apply init_cells_succ. lia.
Qed.

Lemma exec_init_guarded_inv : forall fe ge e le m a i N v b cells0 k t le1 m1 out,
  var_block ge e a (Tarray tint N noattr) b -> N <= Int.max_signed ->
  init_inv ge N v i b cells0 k le m ->
  exec_stmt fe ge e le m (init_guarded a i N v) t le1 m1 out ->
  (k < N /\ out = Out_normal /\ le1 = le /\ Mem.store Mint32 m b (4 * k) (Vint v) = Some m1) \/
  (k = N /\ out = Out_break /\ le1 = le /\ m1 = m).
Proof.
  intros fe ge e le m a i N v b cells0 k t le1 m1 out Hv HN (Hk & Hi & Htree) Hex.
  unfold init_guarded in Hex. inversion Hex; subst; clear Hex.
  - match goal with G : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      destruct (exec_init_guard_inv _ _ _ _ _ _ _ _ _ _ _ _ Hi Hk HN G)
        as (E1 & E2 & [[Hlt _] | [_ Hbr]]); [subst | discriminate Hbr]
    end.
    match goal with B : exec_stmt _ _ _ _ _ (init_body _ _ _ _) _ _ _ _ |- _ =>
      destruct (exec_init_body_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hi (conj (proj1 Hk) Hlt) HN B)
        as (E3 & E4 & Hst)
    end.
    left. auto.
  - match goal with G : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      destruct (exec_init_guard_inv _ _ _ _ _ _ _ _ _ _ _ _ Hi Hk HN G)
        as (E1 & E2 & [[_ Ho] | [Heq Ho]]); [congruence |]
    end.
    right. auto.
Qed.

(** One iteration: from the invariant at [k], the guarded body ending
    normally and the increment give the invariant at [k + 1]. *)
Theorem bridge_init_iteration :
  forall fe ge e a i N v b cells0 k le m t1 le1 m1 t2 le2 m2 out2,
  var_block ge e a (Tarray tint N noattr) b -> N <= Int.max_signed ->
  init_inv ge N v i b cells0 k le m ->
  exec_stmt fe ge e le m (init_guarded a i N v) t1 le1 m1 Out_normal ->
  exec_stmt fe ge e le1 m1 (init_incr i) t2 le2 m2 out2 ->
  out2 = Out_normal /\ k < N /\ init_inv ge N v i b cells0 (k + 1) le2 m2.
Proof.
  intros fe ge e a i N v b cells0 k le m t1 le1 m1 t2 le2 m2 out2 Hv HN Hinv H1 H2.
  destruct (exec_init_guarded_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv HN Hinv H1)
    as [(Hlt & _ & E1 & Hst) | (_ & Hbr & _)]; [| discriminate Hbr].
  subst le1. pose proof (init_inv_step _ _ _ _ _ _ _ _ _ _ Hinv Hlt Hst) as Hinv'.
  destruct Hinv as (Hk & Hi & Htree).
  destruct (exec_init_incr_inv _ _ _ _ _ _ _ _ _ _ _ Hi H2) as (E2 & E3 & E4). subst.
  split; [reflexivity |]. split; [exact Hlt | exact Hinv'].
Qed.

(** The loop from the invariant at any [k]: it ends normally, in the
    invariant at [N]. *)
Theorem bridge_init_loop_sound : forall fe ge e a i N v b cells0,
  var_block ge e a (Tarray tint N noattr) b -> N <= Int.max_signed ->
  forall le m t le' m' out,
    exec_stmt fe ge e le m (init_loop a i N v) t le' m' out ->
    forall k, init_inv ge N v i b cells0 k le m ->
      out = Out_normal /\ init_inv ge N v i b cells0 N le' m'.
Proof.
  intros fe ge e a i N v b cells0 Hv HN le m t le' m' out Hex.
  remember (init_loop a i N v) as st eqn:Est. unfold init_loop in Est.
  induction Hex; try discriminate Est; inversion Est; subst; intros k Hinv.
  - match goal with
    | G : exec_stmt _ _ _ _ _ (init_guarded _ _ _ _) _ _ _ _, B : out_break_or_return _ _ |- _ =>
        destruct (exec_init_guarded_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv HN Hinv G)
          as [(Hlt & E1 & E2 & Hst) | (E1 & E2 & E3 & E4)]; subst; inversion B; subst
    end.
    split; [reflexivity | exact Hinv].
  - match goal with
    | G : exec_stmt _ _ _ _ _ (init_guarded _ _ _ _) _ _ _ _, Nc : out_normal_or_continue _,
      I : exec_stmt _ _ _ _ _ (init_incr _) _ _ _ _, B : out_break_or_return _ _ |- _ =>
        destruct (exec_init_guarded_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv HN Hinv G)
          as [(Hlt & E1 & E2 & Hst) | (E1 & E2 & E3 & E4)]; subst; [| inversion Nc];
        destruct Hinv as (Hk & Hi & Htree);
        destruct (exec_init_incr_inv _ _ _ _ _ _ _ _ _ _ _ Hi I) as (E3 & _ & _); subst;
        inversion B
    end.
  - match goal with
    | G : exec_stmt _ _ _ _ _ (init_guarded _ _ _ _) _ _ _ _, Nc : out_normal_or_continue _,
      I : exec_stmt _ _ _ _ _ (init_incr _) _ _ _ _ |- _ =>
        destruct (exec_init_guarded_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv HN Hinv G)
          as [(Hlt & E1 & E2 & Hst) | (E1 & E2 & E3 & E4)]; subst; [| inversion Nc];
        pose proof (init_inv_step _ _ _ _ _ _ _ _ _ _ Hinv Hlt Hst) as Hinv';
        destruct Hinv as (Hk & Hi & Htree);
        destruct (exec_init_incr_inv _ _ _ _ _ _ _ _ _ _ _ Hi I) as (_ & E3 & E4); subst
    end.
    eapply IHHex3; [exact Hv | reflexivity | exact Hinv'].
Qed.

(** *** The invariant in the shape of a segmentation *)

Lemma gamma_mval_singleton : forall z, gamma_mval (mv_of_int z) (CInt z).
Proof.
  intros z. unfold mv_of_int, mv_of_itv, gamma_mval. cbn [mv_v].
  apply IvalSpec.inject_singleton_sound. reflexivity.
Qed.

(** Cells [0 .. i-1] hold [v], cells [i .. N-1] are raw with the bit [rb],
    and [pad] is outside; the bound [i] is the symbol [Z.pos i]. *)
Definition init_seg (i : ident) (N : Z) (v : int) (rb pad : bit) : MultidimTypes.mem :=
  MArray (TInt 32 true) (BConst 0, 0)
    [(MScalar (mv_of_int (Int.signed v)) (TInt 32 true), (BVar (Z.pos i) 0, 0));
     (MRaw rb, (BConst N, 0))]
    pad.

Lemma init_cells_gamma : forall ev i N v rb pad cells0 k,
  0 <= k <= N -> ev (Z.pos i) = k ->
  (forall j, 0 <= j < N -> leaves_sat (gamma_bit rb) (cells0 j)) ->
  (forall j, j < 0 \/ N <= j -> leaves_sat (gamma_bit pad) (cells0 j)) ->
  gamma ev (init_seg i N v rb pad) (CArr (init_cells cells0 v k)).
Proof.
  intros ev i N v rb pad cells0 k Hk Hev Hrb Hpad. unfold init_seg.
  cbn [gamma as_arr]. unfold seg_sat. cbn [segs_sat segs_last eval_bound fst snd]. rewrite Hev.
  split.
  - split; [lia |]. split.
    + intros j Hj. rewrite init_cells_in by lia. cbn [gamma leaves_sat].
      apply gamma_mval_singleton.
    + split; [lia |]. split; [| exact I].
      intros j Hj. rewrite init_cells_out by lia. cbn [gamma]. apply Hrb. lia.
  - intros j Hj. rewrite init_cells_out by lia. apply Hpad. lia.
Qed.

(** The invariant after [k] iterations is in the concretization of the
    two-segment array memory, for every environment that gives the bound
    symbol the value of the counter. *)
Theorem bridge_init_inv_gamma : forall ge N v i b cells0 k le m rb pad ev x,
  N <= Int.max_signed ->
  init_inv ge N v i b cells0 k le m ->
  (forall j, 0 <= j < N -> leaves_sat (gamma_bit rb) (cells0 j)) ->
  (forall j, j < 0 \/ N <= j -> leaves_sat (gamma_bit pad) (cells0 j)) ->
  le ! i = Some (Vint x) -> ev (Z.pos i) = Int.signed x ->
  tree_at (genv_cenv ge) (Tarray tint N noattr) m b 0 (CArr (init_cells cells0 v k)) /\
  gamma ev (init_seg i N v rb pad) (CArr (init_cells cells0 v k)).
Proof.
  intros ge N v i b cells0 k le m rb pad ev x HN (Hk & Hi & Htree) Hrb Hpad Hx Hev.
  split; [exact Htree |]. rewrite Hi in Hx. inversion Hx; subst x.
  rewrite (int_signed_repr_small k N Hk HN) in Hev.
  apply init_cells_gamma; assumption.
Qed.

Lemma leaf_int_val : forall v w, CInt (Int.signed v) = leaf_of_val w -> w = Vint v.
Proof.
  intros v w H. destruct w; cbn [leaf_of_val] in H; try discriminate H.
  inversion H as [E]. f_equal. rewrite <- (Int.repr_signed i), <- E. apply Int.repr_signed.
Qed.

(** The whole loop: every execution ends normally with the counter at [N]
    and a block that decodes into the tree whose cells [0 .. N-1] hold
    [v]; each of these cells loads [Vint v]; and the tree is in the
    concretization of the single-segment array memory [0 .. N) -> {v}. *)
Theorem bridge_init_for_sound : forall fe ge e a i N v b cells0 le m t le' m' out,
  var_block ge e a (Tarray tint N noattr) b -> 0 <= N <= Int.max_signed ->
  tree_at (genv_cenv ge) (Tarray tint N noattr) m b 0 (CArr cells0) ->
  exec_stmt fe ge e le m (init_for a i N v) t le' m' out ->
  out = Out_normal /\ init_inv ge N v i b cells0 N le' m' /\
  (forall j, 0 <= j < N -> init_cells cells0 v N j = CLeaf (CInt (Int.signed v))) /\
  (forall j, j < 0 \/ N <= j -> init_cells cells0 v N j = cells0 j) /\
  (forall j, 0 <= j < N -> Mem.load Mint32 m' b (4 * j) = Some (Vint v)) /\
  forall ev pad,
    (forall j, j < 0 \/ N <= j -> leaves_sat (gamma_bit pad) (cells0 j)) ->
    gamma ev
      (marray_single (TInt 32 true) pad (BConst 0) (BConst N)
         (MScalar (mv_of_int (Int.signed v)) (TInt 32 true)))
      (CArr (init_cells cells0 v N)).
Proof.
  intros fe ge e a i N v b cells0 le m t le' m' out Hv [HN0 HN] Htree Hex.
  rewrite init_for_unfold in Hex. inversion Hex; subst; clear Hex.
  2: { match goal with S : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inversion S; subst end.
       congruence. }
  match goal with S : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inversion S; subst end.
  match goal with C : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply eval_const_inv in C; subst
  end.
  match goal with L : exec_stmt _ _ _ _ _ (init_loop _ _ _ _) _ _ _ _ |- _ =>
    destruct (bridge_init_loop_sound fe ge e a i N v b cells0 Hv HN _ _ _ _ _ _ L 0)
      as (Eo & Hinv)
  end.
  { split; [lia |]. split; [apply PTree.gss |].
    eapply tree_at_array_ext; [| exact Htree].
    intros j Hj. symmetry. apply init_cells_out. lia. }
  split; [exact Eo |]. split; [exact Hinv |].
  split; [intros j Hj; apply init_cells_in; exact Hj |].
  split; [intros j Hj; apply init_cells_out; exact Hj |].
  destruct Hinv as (_ & _ & Hfin). split.
  - intros j Hj.
    destruct (tree_at_array_inv _ _ _ _ _ _ _ _ Hfin) as (c & E & Hall). inversion E; subst c.
    specialize (Hall j Hj). change (sizeof (genv_cenv ge) tint) with 4 in Hall.
    rewrite init_cells_in in Hall by exact Hj.
    destruct (tree_at_leaf_inv _ _ _ _ _ _ Hall) as (af & w & _ & L & Ew).
    apply leaf_int_val in Ew. subst w. exact L.
  - intros ev pad Hpad. unfold marray_single, seg_single.
    cbn [gamma as_arr sg_start sg_segs sg_pad]. unfold seg_sat, ab_birth.
    cbn [segs_sat segs_last eval_bound fst snd]. split.
    + split; [lia |]. split; [| exact I].
      intros j Hj. rewrite init_cells_in by lia. cbn [gamma leaves_sat].
      apply gamma_mval_singleton.
    + intros j Hj. rewrite init_cells_out by lia. apply Hpad. lia.
Qed.

(** *** The premises hold: an execution of the loop exists *)

Lemma exec_init_guard_run : forall fe ge e le m i N k,
  le ! i = Some (Vint (Int.repr k)) -> 0 <= k <= N -> N <= Int.max_signed ->
  exec_stmt fe ge e le m (Sifthenelse (init_cond i N) Sskip Sbreak) E0 le m
    (if zlt k N then Out_normal else Out_break).
Proof.
  intros fe ge e le m i N k Hi Hk HN.
  eapply exec_Sifthenelse with (v1 := Val.of_bool (Int.lt (Int.repr k) (Int.repr N)))
                               (b := Int.lt (Int.repr k) (Int.repr N)).
  - unfold init_cond.
    eapply eval_Ebinop; [apply eval_Etempvar; exact Hi | apply eval_Econst_int | apply sem_lt_int].
  - apply bool_val_of_bool.
  - rewrite (int_lt_small k N Hk HN). destruct (zlt k N); constructor.
Qed.

Lemma exec_init_body_run : forall fe ge e le m a i N v b k,
  var_block ge e a (Tarray tint N noattr) b ->
  le ! i = Some (Vint (Int.repr k)) -> 0 <= k < N -> N <= Int.max_signed ->
  Mem.range_perm m b 0 (4 * N) Cur Writable ->
  exists m1, Mem.store Mint32 m b (4 * k) (Vint v) = Some m1 /\
             exec_stmt fe ge e le m (init_body a i N v) E0 le m1 Out_normal.
Proof.
  intros fe ge e le m a i N v b k Hv Hi Hk HN Hp.
  assert (Hva : Mem.valid_access m Mint32 b (4 * k) Writable).
  { split.
    - intros o Ho. apply Hp. change (size_chunk Mint32) with 4 in Ho. lia.
    - change (align_chunk Mint32) with 4. exists k. lia. }
  destruct (Mem.valid_access_store m Mint32 b (4 * k) (Vint v) Hva) as [m1 Hst].
  exists m1. split; [exact Hst |].
  unfold init_body, init_cell. eapply exec_Sassign with (v2 := Vint v) (v := Vint v).
  - apply eval_Ederef.
    eapply eval_Ebinop;
      [eapply eval_Elvalue; [apply eval_var_block; exact Hv | apply deref_loc_reference; reflexivity]
      | apply eval_Etempvar; exact Hi
      | apply sem_add_ptr_int_cell].
  - apply eval_Econst_int.
  - apply sem_cast_int.
  - eapply assign_loc_value; [reflexivity |]. unfold Mem.storev.
    rewrite (cell_address k N) by lia.
    destruct (zle (4 * k + size_chunk Mint32) Ptrofs.modulus) as [Hle | Hgt]; [exact Hst |].
    exfalso. pose proof int_max_signed_val as E1. pose proof ptrofs_max_unsigned_val as E2.
    unfold Ptrofs.max_unsigned in E2. change (size_chunk Mint32) with 4 in Hgt. lia.
Qed.

Lemma exec_init_incr_run : forall fe ge e le m i k,
  le ! i = Some (Vint (Int.repr k)) ->
  exec_stmt fe ge e le m (init_incr i) E0 (PTree.set i (Vint (Int.repr (k + 1))) le) m Out_normal.
Proof.
  intros fe ge e le m i k Hi. rewrite <- int_add_one. unfold init_incr. apply exec_Sset.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hi | apply eval_Econst_int | apply sem_add_int].
Qed.

Lemma init_loop_runs : forall fe ge e a i N v b,
  var_block ge e a (Tarray tint N noattr) b -> N <= Int.max_signed ->
  forall (n : nat) k le m,
    k = N - Z.of_nat n -> 0 <= k -> le ! i = Some (Vint (Int.repr k)) ->
    Mem.range_perm m b 0 (4 * N) Cur Writable ->
    exists le' m', exec_stmt fe ge e le m (init_loop a i N v) E0 le' m' Out_normal.
Proof.
  intros fe ge e a i N v b Hv HN. induction n as [| n IH]; intros k le m Hkn Hk0 Hi Hp.
  - assert (Ek : k = N) by lia. clear Hkn. subst k. exists le, m. unfold init_loop.
    eapply exec_Sloop_stop1; [| apply Out_break_or_return_B].
    unfold init_guarded. apply exec_Sseq_2; [| discriminate].
    pose proof (exec_init_guard_run fe ge e le m i N N Hi (conj Hk0 (Z.le_refl N)) HN) as G.
    destruct (zlt N N); [lia | exact G].
  - assert (Hlt : k < N) by lia.
    destruct (exec_init_body_run fe ge e le m a i N v b k Hv Hi (conj Hk0 Hlt) HN Hp)
      as (m1 & Hst & Hb).
    destruct (IH (k + 1) (PTree.set i (Vint (Int.repr (k + 1))) le) m1) as (le' & m' & Hl).
    + lia.
    + lia.
    + apply PTree.gss.
    + intros o Ho. eapply Mem.perm_store_1; [exact Hst | apply Hp; exact Ho].
    + exists le', m'.
      assert (X : exec_stmt fe ge e le m (init_guarded a i N v) (E0 ** E0) le m1 Out_normal).
      { unfold init_guarded. eapply exec_Sseq_1; [| exact Hb].
        pose proof (exec_init_guard_run fe ge e le m i N k Hi (conj Hk0 (Z.lt_le_incl _ _ Hlt)) HN)
          as G.
        destruct (zlt k N); [exact G | lia]. }
      assert (R : exec_stmt fe ge e le m (Sloop (init_guarded a i N v) (init_incr i))
                    ((E0 ** E0) ** E0 ** E0) le' m' Out_normal).
      { eapply exec_Sloop_loop;
          [exact X | constructor | apply exec_init_incr_run; exact Hi | exact Hl]. }
      exact R.
Qed.

(** With a writable block of [4 * N] bytes the loop runs to completion. *)
Theorem bridge_init_for_exec : forall fe ge e a i N v b le m,
  var_block ge e a (Tarray tint N noattr) b -> 0 <= N <= Int.max_signed ->
  Mem.range_perm m b 0 (4 * N) Cur Writable ->
  exists le' m', exec_stmt fe ge e le m (init_for a i N v) E0 le' m' Out_normal.
Proof.
  intros fe ge e a i N v b le m Hv [HN0 HN] Hp.
  destruct (init_loop_runs fe ge e a i N v b Hv HN (Z.to_nat N) 0
              (PTree.set i (Vint (Int.repr 0)) le) m) as (le' & m' & Hl).
  - rewrite Z2Nat.id by lia. lia.
  - lia.
  - apply PTree.gss.
  - exact Hp.
  - exists le', m'. rewrite init_for_unfold.
    assert (R : exec_stmt fe ge e le m
                  (Ssequence (Sset i (Econst_int (Int.repr 0) tint)) (init_loop a i N v))
                  (E0 ** E0) le' m' Out_normal).
    { eapply exec_Sseq_1; [apply exec_Sset; apply eval_Econst_int | exact Hl]. }
    exact R.
Qed.

(** ========================================================================= *)
(** Section 8: the discriminated update in Clight                             *)
(** ========================================================================= *)

Lemma eval_var_struct_inv : forall ge e le m s sid att b v,
  var_block ge e s (Tstruct sid att) b ->
  eval_expr ge e le m (Evar s (Tstruct sid att)) v -> v = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m s sid att b v Hv H. inversion H; subst.
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L; subst end;
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inversion D; subst end;
    try match goal with A : access_mode _ = _ |- _ => cbn in A; discriminate A end;
    destruct Hv as [Hv | [Hv Hs]]; congruence.
Qed.

(** [s.f = c] for an [int] member [f] of the struct object [s]. *)
Lemma exec_field_assign_inv : forall fe ge e le m s sid co f delta c b t le1 m1 out,
  var_block ge e s (Tstruct sid noattr) b ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset (genv_cenv ge) f (co_members co) = OK (delta, Full) ->
  0 <= delta <= Ptrofs.max_unsigned ->
  exec_stmt fe ge e le m
    (Sassign (Efield (Evar s (Tstruct sid noattr)) f tint) (Econst_int c tint)) t le1 m1 out ->
  out = Out_normal /\ le1 = le /\ Mem.store Mint32 m b delta (Vint c) = Some m1.
Proof.
  intros fe ge e le m s sid co f delta c b t le1 m1 out Hv Hid Ho Hd Hex.
  assert (Ea : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr delta)) = delta)
    by (rewrite Ptrofs.add_zero_l; apply Ptrofs.unsigned_repr; exact Hd).
  inversion Hex; subst. clear Hex.
  match goal with L : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inversion L; subst end;
    match goal with T : typeof _ = _ |- _ => cbn [typeof] in T; inversion T; subst end.
  match goal with P : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
    apply (eval_var_struct_inv _ _ _ _ _ _ _ _ _ Hv) in P; inversion P; subst
  end.
  match goal with I : (genv_cenv ge) ! _ = Some _ |- _ => rewrite Hid in I; inversion I; subst end.
  match goal with O : field_offset _ _ _ = OK _ |- _ => rewrite Ho in O; inversion O; subst end.
  match goal with C : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    apply eval_const_inv in C; subst
  end.
  match goal with C : sem_cast _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in C; rewrite sem_cast_int in C; inversion C; subst
  end.
  match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in A; inversion A; subst
  end.
  match goal with A : access_mode _ = By_value _ |- _ => cbn in A; inversion A; subst end.
  match goal with W : Mem.storev _ _ _ _ = Some _ |- _ =>
    unfold Mem.storev in W; rewrite Ea in W
  end.
  match goal with W : (if ?c then _ else _) = Some _ |- _ => destruct c; [| discriminate W] end.
  split; [reflexivity |]. split; [reflexivity | assumption].
Qed.

(** [s.tag = c; s.val = w;] on an object [s] of type
    [struct { int tag; int val; }]: every execution ends normally in a
    block that decodes into the updated tree, which is in the
    concretization of the struct memory and of the one-case disjunction,
    and whose key field holds the integer of the valuation. *)
Theorem bridge_tagged_update_exec :
  forall fe ge e le m s sid co tag val c w b flds t le' m' out,
  composite_env_consistent (genv_cenv ge) ->
  var_block ge e s (Tstruct sid noattr) b ->
  (genv_cenv ge) ! sid = Some co -> co_members co = tagged_members tag val -> tag <> val ->
  tree_at (genv_cenv ge) (Tstruct sid noattr) m b 0 (CStruct flds) ->
  exec_stmt fe ge e le m
    (Ssequence
       (Sassign (Efield (Evar s (Tstruct sid noattr)) tag tint) (Econst_int c tint))
       (Sassign (Efield (Evar s (Tstruct sid noattr)) val tint) (Econst_int w tint)))
    t le' m' out ->
  out = Out_normal /\
  tree_at (genv_cenv ge) (Tstruct sid noattr) m' b 0 (CStruct (tagged_flds flds tag val c w)) /\
  cread [PFld (Z.pos tag)] (CStruct (tagged_flds flds tag val c w))
    (CLeaf (CInt (Int.signed c))) /\
  forall ev ci pad,
    (forall fi, fi <> Z.pos tag -> fi <> Z.pos val -> leaves_sat (gamma_bit pad) (flds fi)) ->
    gamma ev (tagged_mem ci pad tag val c w) (CStruct (tagged_flds flds tag val c w)) /\
    gamma ev (MDisj ci [([(Z.pos tag, Int.signed c)], tagged_mem ci pad tag val c w)])
      (CStruct (tagged_flds flds tag val c w)).
Proof.
  intros fe ge e le m s sid co tag val c w b flds t le' m' out Hc Hv Hid Hms Hne Htree Hex.
  destruct (tagged_layout (genv_cenv ge) tag val Hne) as (Tt & Tv & Ot & Ov).
  rewrite <- Hms in Ot, Ov.
  assert (Hr0 : 0 <= 0 <= Ptrofs.max_unsigned)
    by (pose proof ptrofs_max_unsigned_val; lia).
  assert (Hr4 : 0 <= 4 <= Ptrofs.max_unsigned)
    by (pose proof ptrofs_max_unsigned_val; lia).
  inversion Hex; subst; clear Hex.
  2: { match goal with A : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
         destruct (exec_field_assign_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hid Ot
                     Hr0 A) as (Eo & _ & _)
       end. congruence. }
  match goal with
  | A1 : exec_stmt _ _ _ _ _ (Sassign (Efield _ tag _) _) _ _ _ _,
    A2 : exec_stmt _ _ _ _ _ (Sassign (Efield _ val _) _) _ _ _ _ |- _ =>
      destruct (exec_field_assign_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hid Ot Hr0 A1)
        as (_ & E1 & Hs1); subst;
      destruct (exec_field_assign_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hid Ov Hr4 A2)
        as (Eo & E2 & Hs2); subst
  end.
  destruct (bridge_tagged_struct_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hid Hms Hne Htree Hs1 Hs2)
    as (Ht2 & _ & Rt & _ & Hg).
  split; [reflexivity |]. split; [exact Ht2 |]. split; [exact Rt |]. exact Hg.
Qed.

(** ========================================================================= *)
(** Section 9: the premises on [tree_at] are satisfiable                      *)
(** ========================================================================= *)

(** A freshly allocated [int[N]] decodes into the array of uninitialized
    leaves. *)
Lemma tree_at_alloc_array : forall ce N m m' b,
  Mem.alloc m 0 (4 * N) = (m', b) ->
  tree_at ce (Tarray tint N noattr) m' b 0 (CArr (fun _ => CLeaf CUninit)).
Proof.
  intros ce N m m' b Ha.
  change (forall j, 0 <= j < N ->
            tree_at ce tint m' b (0 + sizeof ce tint * j) (CLeaf (leaf_of_val Vundef))).
  intros j Hj. apply tree_at_int_intro. change (sizeof ce tint) with 4.
  eapply Mem.load_alloc_same'; [exact Ha | lia | change (size_chunk Mint32) with 4; lia |].
  change (align_chunk Mint32) with 4. exists j. lia.
Qed.

(** A freshly allocated [struct { int tag; int val; }]. *)
Lemma tree_at_alloc_tagged : forall ce sid a co tag val m m' b,
  ce ! sid = Some co -> co_su co = Struct -> co_members co = tagged_members tag val ->
  tag <> val -> Mem.alloc m 0 8 = (m', b) ->
  tree_at ce (Tstruct sid a) m' b 0 (CStruct (fun _ => CLeaf CUninit)).
Proof.
  intros ce sid a co tag val m m' b Hid Hsu Hms Hne Ha.
  destruct (tagged_layout ce tag val Hne) as (Tt & Tv & Ot & Ov).
  cbn [tree_at]. exists co. split; [exact Hid |]. split; [exact Hsu |].
  intros f tyf delta Ht Ho. rewrite Hms in Ht, Ho.
  assert (Hcase : (tyf = tint /\ delta = 0) \/ (tyf = tint /\ delta = 4)).
  { destruct (ident_eq f tag) as [-> | N1].
    - left. split; congruence.
    - destruct (ident_eq f val) as [-> | N2].
      + right. split; congruence.
      + exfalso. unfold tagged_members in Ht. cbn [field_type name_member] in Ht.
        destruct (ident_eq f tag); [congruence |]. destruct (ident_eq f val); [congruence |].
        discriminate Ht. }
  destruct Hcase as [[-> ->] | [-> ->]]; apply (tree_at_int_intro ce noattr m' b _ Vundef);
    (eapply Mem.load_alloc_same'; [exact Ha | lia | change (size_chunk Mint32) with 4; lia |]);
    change (align_chunk Mint32) with 4.
  - exists 0. lia.
  - exists 1. lia.
Qed.

(** A freshly allocated union with an [int] member [f]: [f] is active and
    uninitialized, and so is every byte of the residue. *)
Lemma tree_at_alloc_union : forall ce id a co f m m' b,
  ce ! id = Some co -> co_su co = Union ->
  field_type f (co_members co) = OK tint ->
  union_field_offset ce f (co_members co) = OK (0, Full) ->
  4 <= co_sizeof co -> Mem.alloc m 0 (co_sizeof co) = (m', b) ->
  tree_at ce (Tunion id a) m' b 0
    (CUnion (Z.pos f) (CLeaf CUninit) (CArr (fun _ => CLeaf CUninit))).
Proof.
  intros ce id a co f m m' b Hid Hsu Ht Ho Hsz Ha.
  cbn [tree_at]. exists co, f, tint.
  split; [exact Hid |]. split; [exact Hsu |]. split; [reflexivity |].
  split; [exact Ht |]. split; [exact Ho |]. split.
  - apply (tree_at_int_intro ce noattr m' b 0 Vundef).
    eapply Mem.load_alloc_same'; [exact Ha | lia | change (size_chunk Mint32) with 4; lia |].
    change (align_chunk Mint32) with 4. exists 0. lia.
  - change (sizeof ce tint) with 4. cbn [residue_at]. intros k Hk.
    destruct (Mem.range_perm_loadbytes m' b (0 + k) 1) as [bytes Hb].
    { intros o Hoo. eapply Mem.perm_implies; [| apply perm_F_any].
      eapply Mem.perm_alloc_2; [exact Ha | lia]. }
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hb) as Hlen.
    destruct bytes as [| mv [| mv2 rest]]; try discriminate Hlen.
    assert (mv = Undef)
      by (eapply Mem.loadbytes_alloc_same; [exact Ha | exact Hb | left; reflexivity]).
    subst mv. exists Undef. split; [exact Hb | reflexivity].
Qed.
