(** * SimpleMemory: verified model of Frama-C 34.0~beta [Simple_memory]
    (plugins/eva/src/domains/simple_memory.ml) and of the [Simpler_domains]
    contract it implements for non-relational leaf values.

    The memory maps bases (variables) to abstract values of a leaf lattice
    [V]; an absent base is top.  The functor is generic: [V] comes with an
    operation record [vops] and a concretization [g : V -> Z -> Prop]
    satisfying [vsound].  The concrete state is the value of each whole
    variable read at its declared type ([cm b = Some x]).  [Simple_memory]
    is instantiated with the sign lattice at the end of the file
    ([Sign_domain] = [Make_Domain (Sign_value)]). *)

From Stdlib Require Import ZArith Bool Lia List.
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeEx.
From InoutSignVerified Require Import SignValue.

Import ListNotations.
Open Scope Z_scope.

(** Balanced binary search trees keyed by bases (Stdlib [FMapAVL], verified
    in the Stdlib), with their derived facts. *)
Module ZM := FMapAVL.Make(Z_as_OT).
Module ZMF := FMapFacts.Facts ZM.

(** ========================================================================= *)
(** Section 1: Association lists keyed by bases                               *)
(** ========================================================================= *)

Fixpoint sm_find {V : Type} (k : Z) (l : list (Z * V)) : option V :=
  match l with
  | [] => None
  | (k', v) :: tl => if k' =? k then Some v else sm_find k tl
  end.

Definition sm_remove {V : Type} (k : Z) (l : list (Z * V)) : list (Z * V) :=
  filter (fun kv => negb (fst kv =? k)) l.

Definition sm_bind {V : Type} (k : Z) (v : V) (l : list (Z * V)) : list (Z * V) :=
  (k, v) :: sm_remove k l.

Lemma sm_find_remove : forall V k k' (l : list (Z * V)),
  sm_find k' (sm_remove k l) = if k' =? k then None else sm_find k' l.
Proof.
  intros V k k' l. induction l as [| [a v] tl IH]; simpl.
  - destruct (k' =? k); reflexivity.
  - destruct (Z.eqb_spec a k) as [E|E]; simpl.
    + subst. rewrite IH. destruct (Z.eqb_spec k' k), (Z.eqb_spec k k'); subst; try reflexivity; lia.
    + destruct (Z.eqb_spec a k'); subst.
      * destruct (Z.eqb_spec k' k); [lia | reflexivity].
      * exact IH.
Qed.

Lemma sm_find_bind : forall V k k' (v : V) l,
  sm_find k' (sm_bind k v l) = if k =? k' then Some v else sm_find k' l.
Proof.
  intros V k k' v l. unfold sm_bind. simpl. destruct (Z.eqb_spec k k'); [reflexivity |].
  rewrite sm_find_remove. destruct (Z.eqb_spec k' k); [lia | reflexivity].
Qed.

Lemma sm_find_in : forall V k (v : V) l, sm_find k l = Some v -> In (k, v) l.
Proof.
  intros V k v l. induction l as [| [a w] tl IH]; simpl; [discriminate |].
  destruct (Z.eqb_spec a k); [intros H; inversion H; subst; left; reflexivity | right; auto].
Qed.

(** ========================================================================= *)
(** Section 2: Leaf value lattices                                            *)
(** ========================================================================= *)

Record vops (V : Type) : Type := mk_vops {
  v_top : V;
  v_join : V -> V -> V;
  v_narrow : V -> V -> option V;
  v_is_included : V -> V -> bool;
  v_eqb : V -> V -> bool
}.

Arguments mk_vops {V} _ _ _ _ _.
Arguments v_top {V} _.
Arguments v_join {V} _ _ _.
Arguments v_narrow {V} _ _ _.
Arguments v_is_included {V} _ _ _.
Arguments v_eqb {V} _ _ _.

Record vsound {V : Type} (o : vops V) (g : V -> Z -> Prop) : Prop := mk_vsound {
  vs_top : forall z, g (v_top o) z;
  vs_join_l : forall a b z, g a z -> g (v_join o a b) z;
  vs_join_r : forall a b z, g b z -> g (v_join o a b) z;
  vs_narrow : forall a b z, g a z -> g b z -> exists r, v_narrow o a b = Some r /\ g r z;
  vs_is_included : forall a b, v_is_included o a b = true -> forall z, g a z -> g b z
}.

(** ========================================================================= *)
(** Section 3: Variables, locations and the concrete memory                   *)
(** ========================================================================= *)

(** Information on a "standard" varinfo base ([Base.Var (vi, Known (_, max))]):
    size in bits ([max + 1]), declared type, [Value.track_variable vi], and
    volatility.  Bases without information are not standard. *)
Record var_info : Type := mk_var_info {
  vi_size : Z;
  vi_typ : Z;
  vi_tracked : bool;
  vi_volatile : bool
}.

Definition env : Type := list (Z * var_info).

(** Offsets of a base: [None] is any offset (garbled or Top ival). *)
Definition offsets : Type := option (list Z).

(** [Addresses.Bits]: [ATopAll] makes [fold_topset_ok] raise
    [Abstract_interp.Error_Top]; [ATopBases bs] is a garbled mix over
    [bs]; [AMap m] is a map from bases to offsets. *)
Inductive addr : Type :=
| ATopAll
| ATopBases (bs : list Z)
| AMap (m : list (Z * offsets)).

Record sloc : Type := mk_sloc {
  sl_addr : addr;
  sl_size : option Z
}.

Definition offsets_mem (o : Z) (os : offsets) : Prop :=
  match os with None => True | Some l => In o l end.

Definition loc_contains (l : sloc) (b o : Z) : Prop :=
  match sl_addr l with
  | ATopAll => True
  | ATopBases bs => In b bs
  | AMap m => exists os, In (b, os) m /\ offsets_mem o os
  end.

(** [Precise_locs.cardinal_zero_or_one] on standard variables. *)
Definition exact_addr (a : addr) : bool :=
  match a with
  | AMap [] => true
  | AMap [(_, Some [_])] => true
  | _ => false
  end.

Definition is_zero_offsets (os : offsets) : bool :=
  match os with Some [o] => o =? 0 | _ => false end.

Definition size_eqb (s : option Z) (n : Z) : bool :=
  match s with Some s' => s' =? n | None => false end.

(** [covers_base]: [Precise] is [true]. *)
Definition covers_base (e : env) (b : Z) (os : offsets) (size : option Z) (typ : Z) : bool :=
  match sm_find b e with
  | Some vi =>
      negb (vi_volatile vi) && vi_tracked vi && (typ =? vi_typ vi) && is_zero_offsets os
      && size_eqb size (vi_size vi)
  | None => false
  end.

(** An access to bit [o] of [b] with [size] bits at type [typ] reads or
    writes the whole variable [b] at its declared type. *)
Definition precise_access (e : env) (b o : Z) (size : option Z) (typ : Z) : Prop :=
  exists vi, sm_find b e = Some vi /\ vi_volatile vi = false /\ vi_tracked vi = true /\
             typ = vi_typ vi /\ o = 0 /\ size = Some (vi_size vi).

Lemma covers_base_precise : forall e b os o size typ,
  covers_base e b os size typ = true -> offsets_mem o os -> precise_access e b o size typ.
Proof.
  intros e b os o size typ H Ho. unfold covers_base in H.
  destruct (sm_find b e) as [vi|] eqn:F; [| discriminate].
  apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  exists vi. split; [exact F |].
  split; [destruct (vi_volatile vi); [discriminate | reflexivity] |].
  split; [exact H2 |]. split; [apply Z.eqb_eq; exact H3 |].
  split.
  - destruct os as [[| x [| y tl]]|]; simpl in H4; try discriminate.
    apply Z.eqb_eq in H4. simpl in Ho. destruct Ho as [Ho|[]]. lia.
  - destruct size; simpl in H5; [apply Z.eqb_eq in H5; subst; reflexivity | discriminate].
Qed.

(** Concrete memory: the integer value of each whole variable. *)
Definition cmem : Type := Z -> option Z.

Definition cm_update (cm : cmem) (b : Z) (x : option Z) : cmem :=
  fun b' => if b' =? b then x else cm b'.

(** Concrete write of [x] at bit [o] of [b]: a precise write sets the
    variable to [x]; an imprecise one leaves it with any content. *)
Definition write_rel (e : env) (b o : Z) (size : option Z) (typ : Z) (x : Z) (cm cm' : cmem) : Prop :=
  (forall b', b' <> b -> cm' b' = cm b') /\
  (precise_access e b o size typ -> cm' b = Some x).

(** Concrete read of [x] at bit [o] of [b]. *)
Definition read_rel (e : env) (b o : Z) (size : option Z) (typ : Z) (x : Z) (cm : cmem) : Prop :=
  precise_access e b o size typ -> cm b = Some x.

(** ========================================================================= *)
(** Section 4: The memory ([Make_Memory])                                     *)
(** ========================================================================= *)

(** The memory is a balanced binary search tree (Stdlib [FMapAVL] over
    [Z_as_OT]) from bases to values: find, add and remove are logarithmic,
    and the two-map operations ([join], [narrow], [is_included]) are
    O(n log n), where the association list of the first version made [join]
    quadratic.  [ZM.t] carries its search-tree invariant, so no
    well-formedness hypothesis appears below.  Its bindings are enumerated
    in increasing base order ([sm_bindings]). *)
Definition state (V : Type) : Type := ZM.t V.

Definition gamma_sm {V : Type} (g : V -> Z -> Prop) (st : state V) (cm : cmem) : Prop :=
  forall b v x, ZM.find b st = Some v -> cm b = Some x -> g v x.

Definition sm_top {V : Type} : state V := ZM.empty V.

(** The bindings, in increasing base order (canonical: two states with the
    same bindings have the same [sm_bindings]). *)
Definition sm_bindings {V : Type} (st : state V) : list (Z * V) := ZM.elements st.

(** A state from an association list; the first binding of a base wins, as
    for [sm_find]. *)
Definition sm_of_list {V : Type} (l : list (Z * V)) : state V :=
  fold_right (fun kv acc => ZM.add (fst kv) (snd kv) acc) sm_top l.

(** Adds the bindings of [l], renaming their bases by [r]. *)
Definition add_renamed {V : Type} (r : Z -> Z) (l : list (Z * V)) (acc : state V) : state V :=
  fold_left (fun a kv => ZM.add (r (fst kv)) (snd kv) a) l acc.

Definition find_or_top {V : Type} (o : vops V) (b : Z) (st : state V) : V :=
  match ZM.find b st with Some v => v | None => v_top o end.

(** Stores [v] for [b] unless it is top (canonicity). *)
Definition store_canon {V : Type} (o : vops V) (b : Z) (v : V) (st : state V) : state V :=
  if v_eqb o v (v_top o) then ZM.remove b st else ZM.add b v st.

Definition add_base {V : Type} (o : vops V) (e : env) (size : option Z) (typ : Z) (exact : bool)
  (v : V) (st : state V) (bo : Z * offsets) : state V :=
  let (b, os) := bo in
  if covers_base e b os size typ then
    let v' := if exact then v else v_join o v (find_or_top o b st) in
    store_canon o b v' st
  else ZM.remove b st.

Definition remove_bases {V : Type} (bs : list Z) (st : state V) : state V :=
  fold_left (fun acc b => ZM.remove b acc) bs st.

(** [Make_Memory.add]. *)
Definition sm_add {V : Type} (o : vops V) (e : env) (l : sloc) (typ : Z) (v : V) (st : state V) : state V :=
  match sl_addr l with
  | ATopAll => sm_top
  | ATopBases bs => remove_bases bs st
  | AMap m => fold_left (add_base o e (sl_size l) typ (exact_addr (sl_addr l)) v) m st
  end.

(** [Make_Memory.find]: [None] stands for [`Bottom] in the fold. *)
Definition find_base {V : Type} (o : vops V) (e : env) (size : option Z) (typ : Z) (st : state V)
  (acc : option V) (bo : Z * offsets) : option V :=
  let (b, os) := bo in
  if covers_base e b os size typ then
    match acc with
    | None => Some (find_or_top o b st)
    | Some a => Some (v_join o a (find_or_top o b st))
    end
  else Some (v_top o).

Definition sm_find_loc {V : Type} (o : vops V) (e : env) (l : sloc) (typ : Z) (st : state V) : V :=
  match sl_addr l with
  | ATopAll => v_top o
  | ATopBases _ => v_top o
  | AMap m =>
      match fold_left (find_base o e (sl_size l) typ st) m None with
      | None => v_top o
      | Some v => v
      end
  end.

(** [Make_Memory.remove]: [Locations.Addresses.Bits.fold_bases] raises
    [Error_Top] on a location with top bases, which [remove] does not catch
    ([None]).  [sm_remove_loc_fixed] returns the top state instead. *)
Definition sm_remove_loc {V : Type} (l : sloc) (st : state V) : option (state V) :=
  match sl_addr l with
  | ATopAll => None
  | ATopBases bs => Some (remove_bases bs st)
  | AMap m => Some (remove_bases (map fst m) st)
  end.

Definition sm_remove_loc_fixed {V : Type} (l : sloc) (st : state V) : state V :=
  match sm_remove_loc l st with Some s => s | None => sm_top end.

Definition sm_remove_variables {V : Type} (vars : list Z) (st : state V) : state V :=
  remove_bases vars st.

(** [join]: [inter] keeping the non-top joins (a structural merge of the two
    trees, [ZM.map2]). *)
Definition join_opt {V : Type} (o : vops V) (a b : option V) : option V :=
  match a, b with
  | Some v1, Some v2 =>
      let r := v_join o v1 v2 in
      if v_eqb o r (v_top o) then None else Some r
  | _, _ => None
  end.

Definition sm_join {V : Type} (o : vops V) (s1 s2 : state V) : state V :=
  ZM.map2 (join_opt o) s1 s2.

(** [is_included]: universal predicate; a base bound in [s2] only fails. *)
Definition sm_is_included {V : Type} (o : vops V) (s1 s2 : state V) : bool :=
  forallb (fun kv =>
    match ZM.find (fst kv) s1 with
    | Some v1 => v_is_included o v1 (snd kv)
    | None => false
    end) (ZM.elements s2).

(** [narrow]: union of the bindings; [None] for [`Bottom]. *)
Definition narrow_step {V : Type} (o : vops V) (s2 : state V) (acc : option (state V)) (kv : Z * V)
  : option (state V) :=
  match acc with
  | None => None
  | Some r =>
      match ZM.find (fst kv) s2 with
      | None => Some (ZM.add (fst kv) (snd kv) r)
      | Some v2 =>
          match v_narrow o (snd kv) v2 with
          | None => None
          | Some w => Some (ZM.add (fst kv) w r)
          end
      end
  end.

Definition sm_narrow {V : Type} (o : vops V) (s1 s2 : state V) : option (state V) :=
  fold_left (narrow_step o s2) (ZM.elements s1) (Some s2).

(** [Make_Memory.widen] is [inter] with [Value.widen]; for signs, widening
    is the join. *)
Definition sm_widen {V : Type} (o : vops V) (s1 s2 : state V) : state V := sm_join o s1 s2.

(** ========================================================================= *)
(** Section 5: Soundness of the memory operations                            *)
(** ========================================================================= *)

(** Search-tree lemmas, stated on [Z.eqb] and lists. *)
Lemma zfind_add : forall V k (v : V) m b,
  ZM.find b (ZM.add k v m) = if b =? k then Some v else ZM.find b m.
Proof.
  intros V k v m b. rewrite ZMF.add_o.
  destruct (ZM.E.eq_dec k b) as [E|E]; destruct (Z.eqb_spec b k) as [E'|E'];
    try reflexivity; exfalso; [apply E'; symmetry; exact E | apply E; symmetry; exact E'].
Qed.

Lemma zfind_remove : forall V k (m : ZM.t V) b,
  ZM.find b (ZM.remove k m) = if b =? k then None else ZM.find b m.
Proof.
  intros V k m b. rewrite ZMF.remove_o.
  destruct (ZM.E.eq_dec k b) as [E|E]; destruct (Z.eqb_spec b k) as [E'|E'];
    try reflexivity; exfalso; [apply E'; symmetry; exact E | apply E; symmetry; exact E'].
Qed.

Lemma zfind_empty : forall V b, ZM.find b (ZM.empty V) = None.
Proof. intros. apply ZMF.empty_o. Qed.

Lemma zfind_elements : forall V k (v : V) m, ZM.find k m = Some v <-> In (k, v) (ZM.elements m).
Proof.
  intros V k v m. rewrite <- ZMF.find_mapsto_iff, ZMF.elements_mapsto_iff, InA_alt.
  split.
  - intros [[k' v'] [[E1 E2] I]]. simpl in E1, E2. subst. exact I.
  - intros I. exists (k, v). split; [split; reflexivity | exact I].
Qed.

Lemma zfind_map2 : forall V V' V'' (f : option V -> option V' -> option V'') m m' x,
  f None None = None -> ZM.find x (ZM.map2 f m m') = f (ZM.find x m) (ZM.find x m').
Proof. intros. apply ZMF.map2_1bis. assumption. Qed.

Lemma find_sm_of_list : forall V (l : list (Z * V)) b, ZM.find b (sm_of_list l) = sm_find b l.
Proof.
  intros V l b. induction l as [| [k v] tl IH]; simpl.
  - apply zfind_empty.
  - rewrite zfind_add. destruct (Z.eqb_spec b k), (Z.eqb_spec k b); subst; try lia; auto.
Qed.

Lemma find_add_renamed : forall V (r : Z -> Z) (l : list (Z * V)) acc b w,
  ZM.find b (add_renamed r l acc) = Some w ->
  (exists k, r k = b /\ In (k, w) l) \/ ZM.find b acc = Some w.
Proof.
  intros V r l. unfold add_renamed. induction l as [| [k v] tl IH]; simpl; intros acc b w F.
  - right. exact F.
  - destruct (IH _ b w F) as [[k' [E I]]|F'].
    + left. exists k'. split; [exact E | right; exact I].
    + rewrite zfind_add in F'. destruct (Z.eqb_spec b (r k)) as [E|E].
      * left. exists k. inversion F'; subst. split; [reflexivity | left; reflexivity].
      * right. exact F'.
Qed.

Lemma find_add_renamed_none : forall V (r : Z -> Z) (l : list (Z * V)) acc b,
  (forall k v, In (k, v) l -> r k <> b) ->
  ZM.find b (add_renamed r l acc) = ZM.find b acc.
Proof.
  intros V r l. unfold add_renamed. induction l as [| [k v] tl IH]; simpl; intros acc b H; [reflexivity |].
  rewrite IH by (intros k' v' I; apply (H k' v'); right; exact I).
  rewrite zfind_add. destruct (Z.eqb_spec b (r k)) as [E|E]; [| reflexivity].
  exfalso. apply (H k v); [left; reflexivity | symmetry; exact E].
Qed.

Lemma find_remove_bases : forall V bs b (v : V) st,
  ZM.find b (remove_bases bs st) = Some v <-> ZM.find b st = Some v /\ ~ In b bs.
Proof.
  intros V bs. unfold remove_bases. induction bs as [| a tl IH]; simpl; intros b v st.
  - tauto.
  - rewrite IH, zfind_remove. destruct (Z.eqb_spec b a) as [E|E].
    + split; [intros [H _]; discriminate | intros [_ H]; exfalso; apply H; left; symmetry; exact E].
    + split; [intros [H1 H2]; split; [exact H1 | intros [E2|E2]; [congruence | tauto]]
             | intros [H1 H2]; split; [exact H1 | intros I; apply H2; right; exact I]].
Qed.

Theorem gamma_sm_top : forall V (g : V -> Z -> Prop) cm, gamma_sm g sm_top cm.
Proof. intros V g cm b v x H. unfold sm_top in H. rewrite zfind_empty in H. discriminate. Qed.

Theorem sm_find_sound : forall V (g : V -> Z -> Prop) st cm b v x,
  gamma_sm g st cm -> ZM.find b st = Some v -> cm b = Some x -> g v x.
Proof. intros V g st cm b v x G F C. exact (G b v x F C). Qed.

Lemma find_or_top_sound : forall V o g (Hv : @vsound V o g) st cm b x,
  gamma_sm g st cm -> cm b = Some x -> g (find_or_top o b st) x.
Proof.
  intros V o g Hv st cm b x G C. unfold find_or_top.
  destruct (ZM.find b st) eqn:F; [exact (G b v x F C) | apply (vs_top o g Hv)].
Qed.

Lemma gamma_sm_remove : forall V (g : V -> Z -> Prop) b st cm cm',
  gamma_sm g st cm -> (forall b', b' <> b -> cm' b' = cm b') -> gamma_sm g (ZM.remove b st) cm'.
Proof.
  intros V g b st cm cm' G Hcm b' v x F C. rewrite zfind_remove in F.
  destruct (Z.eqb_spec b' b) as [E|N]; [discriminate |].
  rewrite Hcm in C by exact N. exact (G b' v x F C).
Qed.

Theorem gamma_sm_remove_bases : forall V (g : V -> Z -> Prop) bs st cm cm',
  gamma_sm g st cm -> (forall b', ~ In b' bs -> cm' b' = cm b') ->
  gamma_sm g (remove_bases bs st) cm'.
Proof.
  intros V g bs st cm cm' G H b v x F C. apply find_remove_bases in F as [F N].
  rewrite H in C by exact N. exact (G b v x F C).
Qed.

Lemma gamma_sm_store_canon : forall V o g b v st cm cm',
  gamma_sm g st cm -> (forall b', b' <> b -> cm' b' = cm b') ->
  (forall x, cm' b = Some x -> g v x) ->
  @gamma_sm V g (store_canon o b v st) cm'.
Proof.
  intros V o g b v st cm cm' G Hcm Hb. unfold store_canon.
  destruct (v_eqb o v (v_top o)).
  - exact (gamma_sm_remove V g b st cm cm' G Hcm).
  - intros b' w x F C. rewrite zfind_add in F. destruct (Z.eqb_spec b' b) as [E|N].
    + subst. inversion F; subst. exact (Hb x C).
    + rewrite Hcm in C by exact N. exact (G b' w x F C).
Qed.

(** A non-exact step of the [add] fold keeps any concretization. *)
Lemma add_base_weak : forall V o g (Hv : @vsound V o g) e size typ v st cm bo,
  gamma_sm g st cm -> gamma_sm g (add_base o e size typ false v st bo) cm.
Proof.
  intros V o g Hv e size typ v st cm [b os] G. unfold add_base.
  destruct (covers_base e b os size typ).
  - apply (gamma_sm_store_canon V o g b _ st cm cm G (fun _ _ => eq_refl)).
    intros x C. apply (vs_join_r o g Hv). exact (find_or_top_sound V o g Hv st cm b x G C).
  - exact (gamma_sm_remove V g b st cm cm G (fun _ _ => eq_refl)).
Qed.

Lemma fold_add_weak : forall V o g (Hv : @vsound V o g) e size typ v m st cm,
  gamma_sm g st cm -> gamma_sm g (fold_left (add_base o e size typ false v) m st) cm.
Proof.
  intros V o g Hv e size typ v m. induction m as [| bo tl IH]; simpl; intros st cm G; [exact G |].
  apply IH. apply add_base_weak; assumption.
Qed.

(** The step of the [add] fold on the written base. *)
Lemma add_base_write : forall V o g (Hv : @vsound V o g) e size typ exact v st cm cm' b0 o0 os x,
  gamma_sm g st cm -> write_rel e b0 o0 size typ x cm cm' -> g v x -> offsets_mem o0 os ->
  gamma_sm g (add_base o e size typ exact v st (b0, os)) cm'.
Proof.
  intros V o g Hv e size typ exact v st cm cm' b0 o0 os x G [Hoth Hprec] Gv Ho. unfold add_base.
  destruct (covers_base e b0 os size typ) eqn:Cov.
  - apply (gamma_sm_store_canon V o g b0 _ st cm cm' G Hoth).
    intros y C. rewrite (Hprec (covers_base_precise e b0 os o0 size typ Cov Ho)) in C.
    inversion C; subst. destruct exact; [exact Gv | apply (vs_join_l o g Hv); exact Gv].
  - exact (gamma_sm_remove V g b0 st cm cm' G Hoth).
Qed.

Lemma exact_addr_single : forall m b os, exact_addr (AMap m) = true -> In (b, os) m ->
  exists o1, m = [(b, Some [o1])] /\ os = Some [o1].
Proof.
  intros m b os E I. destruct m as [| [b1 os1] tl]; [destruct I |].
  destruct tl as [| y tl]; [| destruct os1 as [[| ? [| ? ?]]|]; discriminate].
  destruct os1 as [l|]; [| discriminate]. destruct l as [| o1 [| y tl']]; try discriminate.
  destruct I as [I|[]]. inversion I; subst. exists o1. split; reflexivity.
Qed.

(** [Make_Memory.add] is sound for a concrete write of [x] at bit [o0] of
    base [b0] in the location (strong update when exact, weak otherwise). *)
Theorem sm_add_sound : forall V o g (Hv : @vsound V o g) e l typ v st cm cm' b0 o0 x,
  gamma_sm g st cm -> loc_contains l b0 o0 -> g v x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' ->
  gamma_sm g (sm_add o e l typ v st) cm'.
Proof.
  intros V o g Hv e [a size] typ v st cm cm' b0 o0 x G Hl Gv W. unfold sm_add, loc_contains in *; simpl in *.
  destruct a as [| bs | m].
  - apply gamma_sm_top.
  - apply (gamma_sm_remove_bases V g bs st cm cm' G). intros b' N. apply (proj1 W). intros E. subst. contradiction.
  - destruct Hl as [os [I Ho]].
    destruct (exact_addr (AMap m)) eqn:Ex.
    + destruct (exact_addr_single m b0 os Ex I) as [o1 [Em Eo]]. subst m. simpl.
      apply (add_base_write V o g Hv e size typ true v st cm cm' b0 o0 (Some [o1]) x G W Gv). subst os. exact Ho.
    + destruct (in_split _ _ I) as [pre [post Em]]. subst m.
      rewrite fold_left_app. simpl.
      apply fold_add_weak; [exact Hv |].
      apply (add_base_write V o g Hv e size typ false v _ cm cm' b0 o0 os x); [| exact W | exact Gv | exact Ho].
      apply fold_add_weak; assumption.
Qed.

(** A read whose value is already in memory is a write of the same value:
    [assume_valuation] binds the precise lvalues of the valuation. *)
Theorem sm_add_read_sound : forall V o g (Hv : @vsound V o g) e l typ v st cm b0 o0 x,
  gamma_sm g st cm -> loc_contains l b0 o0 -> g v x ->
  read_rel e b0 o0 (sl_size l) typ x cm ->
  gamma_sm g (sm_add o e l typ v st) cm.
Proof.
  intros V o g Hv e l typ v st cm b0 o0 x G Hl Gv R.
  apply (sm_add_sound V o g Hv e l typ v st cm cm b0 o0 x G Hl Gv). split; [reflexivity | exact R].
Qed.


Lemma fold_find_keep : forall V o g (Hv : @vsound V o g) e size typ st x m a,
  g a x -> exists r, fold_left (find_base o e size typ st) m (Some a) = Some r /\ g r x.
Proof.
  intros V o g Hv e size typ st x m. induction m as [| [b os] tl IH]; simpl; intros a Ga.
  - exists a. split; [reflexivity | exact Ga].
  - destruct (covers_base e b os size typ).
    + apply IH. apply (vs_join_l o g Hv). exact Ga.
    + apply IH. apply (vs_top o g Hv).
Qed.

Lemma fold_find_some : forall V o e size typ st m acc,
  acc <> None -> exists r, @fold_left (option V) (Z * offsets) (find_base o e size typ st) m acc = Some r.
Proof.
  intros V o e size typ st m. induction m as [| [b os] tl IH]; simpl; intros acc N.
  - destruct acc as [a|]; [exists a; reflexivity | congruence].
  - apply IH. unfold find_base. destruct (covers_base e b os size typ); [destruct acc |]; discriminate.
Qed.

(** [Make_Memory.find] is sound for a concrete read of [x] at bit [o0] of
    base [b0] in the location. *)
Theorem sm_find_loc_sound : forall V o g (Hv : @vsound V o g) e l typ st cm b0 o0 x,
  gamma_sm g st cm -> loc_contains l b0 o0 ->
  read_rel e b0 o0 (sl_size l) typ x cm ->
  g (sm_find_loc o e l typ st) x.
Proof.
  intros V o g Hv e [a size] typ st cm b0 o0 x G Hl R. unfold sm_find_loc, loc_contains in *; simpl in *.
  destruct a as [| bs | m]; [apply (vs_top o g Hv) | apply (vs_top o g Hv) |].
  destruct Hl as [os [I Ho]]. destruct (in_split _ _ I) as [pre [post Em]]. subst m.
  rewrite fold_left_app. cbn [fold_left].
  set (acc0 := fold_left (find_base o e size typ st) pre None).
  assert (exists a1, find_base o e size typ st acc0 (b0, os) = Some a1 /\ g a1 x) as [a1 [E1 G1]].
  { unfold find_base. destruct (covers_base e b0 os size typ) eqn:Cov.
    - pose proof (R (covers_base_precise e b0 os o0 size typ Cov Ho)) as C.
      pose proof (find_or_top_sound V o g Hv st cm b0 x G C) as F.
      destruct acc0 as [a0|]; eexists; split; try reflexivity;
        [apply (vs_join_r o g Hv); exact F | exact F].
    - eexists; split; [reflexivity | apply (vs_top o g Hv)]. }
  rewrite E1. destruct (fold_find_keep V o g Hv e size typ st x post a1 G1) as [r [Er Gr]].
  rewrite Er. exact Gr.
Qed.

(** [Make_Memory.remove] and [remove_variables]. *)
Definition loc_bases (l : sloc) : list Z :=
  match sl_addr l with
  | ATopAll => []
  | ATopBases bs => bs
  | AMap m => map fst m
  end.

Theorem sm_remove_loc_sound : forall V (g : V -> Z -> Prop) l st s cm cm',
  sm_remove_loc l st = Some s -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) -> gamma_sm g s cm'.
Proof.
  intros V g [a size] st s cm cm' E G H. unfold sm_remove_loc, loc_bases in *; simpl in *.
  destruct a; inversion E; subst; apply (gamma_sm_remove_bases V g _ st cm cm' G H).
Qed.

Theorem sm_remove_loc_top_raises : forall V size (st : state V),
  sm_remove_loc (mk_sloc ATopAll size) st = None.
Proof. reflexivity. Qed.

Theorem sm_remove_loc_fixed_sound : forall V (g : V -> Z -> Prop) l st cm cm',
  gamma_sm g st cm -> (forall b, ~ In b (loc_bases l) -> cm' b = cm b) ->
  gamma_sm g (sm_remove_loc_fixed l st) cm'.
Proof.
  intros V g l st cm cm' G H. unfold sm_remove_loc_fixed.
  destruct (sm_remove_loc l st) eqn:E.
  - exact (sm_remove_loc_sound V g l st s cm cm' E G H).
  - apply gamma_sm_top.
Qed.

Theorem sm_remove_variables_sound : forall V (g : V -> Z -> Prop) vars st cm cm',
  gamma_sm g st cm -> (forall b, ~ In b vars -> cm' b = cm b) ->
  gamma_sm g (sm_remove_variables vars st) cm'.
Proof. intros. apply (gamma_sm_remove_bases V g vars st cm cm'); assumption. Qed.

(** Lattice. *)
Lemma find_join : forall V o (s1 s2 : state V) b r, ZM.find b (sm_join o s1 s2) = Some r ->
  exists v1 v2, ZM.find b s1 = Some v1 /\ ZM.find b s2 = Some v2 /\ r = v_join o v1 v2.
Proof.
  intros V o s1 s2 b r F. unfold sm_join in F. rewrite zfind_map2 in F by reflexivity.
  unfold join_opt in F.
  destruct (ZM.find b s1) as [v1|]; destruct (ZM.find b s2) as [v2|]; try discriminate.
  destruct (v_eqb o (v_join o v1 v2) (v_top o)); [discriminate |].
  inversion F; subst. exists v1, v2. auto.
Qed.

Theorem sm_join_sound_l : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  gamma_sm g s1 cm -> gamma_sm g (sm_join o s1 s2) cm.
Proof.
  intros V o g Hv s1 s2 cm G b r x F C. destruct (find_join V o s1 s2 b r F) as [v1 [v2 [A [_ E]]]].
  subst. apply (vs_join_l o g Hv). exact (G b v1 x A C).
Qed.

Theorem sm_join_sound_r : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  gamma_sm g s2 cm -> gamma_sm g (sm_join o s1 s2) cm.
Proof.
  intros V o g Hv s1 s2 cm G b r x F C. destruct (find_join V o s1 s2 b r F) as [v1 [v2 [_ [B E]]]].
  subst. apply (vs_join_r o g Hv). exact (G b v2 x B C).
Qed.

Theorem sm_widen_sound_l : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  gamma_sm g s1 cm -> gamma_sm g (sm_widen o s1 s2) cm.
Proof. intros. apply sm_join_sound_l; assumption. Qed.

Theorem sm_widen_sound_r : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  gamma_sm g s2 cm -> gamma_sm g (sm_widen o s1 s2) cm.
Proof. intros. apply sm_join_sound_r; assumption. Qed.

Theorem sm_is_included_sound : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  sm_is_included o s1 s2 = true -> gamma_sm g s1 cm -> gamma_sm g s2 cm.
Proof.
  intros V o g Hv s1 s2 cm H G b v2 x F C. unfold sm_is_included in H.
  rewrite forallb_forall in H. specialize (H (b, v2) (proj1 (zfind_elements V b v2 s2) F)). simpl in H.
  destruct (ZM.find b s1) as [v1|] eqn:F1; [| discriminate].
  exact (vs_is_included o g Hv v1 v2 H x (G b v1 x F1 C)).
Qed.

Theorem sm_is_included_top : forall V o (s : state V), sm_is_included o s sm_top = true.
Proof. reflexivity. Qed.

(** Every binding of a narrowed state comes from [s2], from [s1], or is the
    narrowing of the two. *)
Definition narrow_inv {V : Type} (o : vops V) (s1 s2 r : state V) : Prop :=
  forall b w, ZM.find b r = Some w ->
    ZM.find b s2 = Some w \/ ZM.find b s1 = Some w \/
    (exists v1 v2, ZM.find b s1 = Some v1 /\ ZM.find b s2 = Some v2 /\ v_narrow o v1 v2 = Some w).

Lemma fold_narrow_inv : forall V o (s1 s2 : state V) l acc r,
  (forall k v, In (k, v) l -> ZM.find k s1 = Some v) ->
  (forall a, acc = Some a -> narrow_inv o s1 s2 a) ->
  fold_left (narrow_step o s2) l acc = Some r -> narrow_inv o s1 s2 r.
Proof.
  intros V o s1 s2 l. induction l as [| [k v1] tl IH]; simpl; intros acc r Hl Hacc E.
  - exact (Hacc r E).
  - apply (IH (narrow_step o s2 acc (k, v1)) r); [intros k' v' I; apply Hl; right; exact I | | exact E].
    intros a Ea. unfold narrow_step in Ea. simpl in Ea.
    destruct acc as [a0|]; [| discriminate].
    pose proof (Hl k v1 (or_introl eq_refl)) as F1.
    assert (Hadd : forall w', (w' = v1 \/ exists v2, ZM.find k s2 = Some v2 /\ v_narrow o v1 v2 = Some w') ->
              narrow_inv o s1 s2 (ZM.add k w' a0)).
    { intros w' Hw b w F. rewrite zfind_add in F. destruct (Z.eqb_spec b k) as [Eb|Eb].
      - subst. inversion F; subst. destruct Hw as [Hw|[v2 [F2 N]]].
        + subst. right; left. exact F1.
        + right; right. exists v1, v2. auto.
      - exact (Hacc a0 eq_refl b w F). }
    destruct (ZM.find k s2) as [v2|] eqn:F2.
    + destruct (v_narrow o v1 v2) as [w'|] eqn:N; [| discriminate].
      inversion Ea; subst. apply Hadd. right. exists v2. auto.
    + inversion Ea; subst. apply Hadd. left. reflexivity.
Qed.

Theorem sm_narrow_sound : forall V o g (Hv : @vsound V o g) s1 s2 r cm,
  (forall a b c x, v_narrow o a b = Some c -> g a x -> g b x -> g c x) ->
  sm_narrow o s1 s2 = Some r -> gamma_sm g s1 cm -> gamma_sm g s2 cm -> gamma_sm g r cm.
Proof.
  intros V o g Hv s1 s2 r cm Hn E G1 G2 b w x F C.
  assert (Hi : narrow_inv o s1 s2 r).
  { apply (fold_narrow_inv V o s1 s2 (ZM.elements s1) (Some s2) r); [| | exact E].
    - intros k v I. apply zfind_elements. exact I.
    - intros a Ea. inversion Ea; subst. intros b' w' F'. left. exact F'. }
  destruct (Hi b w F) as [A|[A|[v1 [v2 [A [B N]]]]]].
  - exact (G2 b w x A C).
  - exact (G1 b w x A C).
  - exact (Hn v1 v2 w x N (G1 b v1 x A C) (G2 b v2 x B C)).
Qed.

(** ========================================================================= *)
(** Section 6: Recursion, calls and Mem_exec                                  *)
(** ========================================================================= *)

(** A substitution maps the variables of the current instance to their
    copies ([Base.substitution]). *)
Definition subst : Type := list (Z * Z).

Definition subst_key (sub : subst) (k : Z) : Z :=
  match sm_find k sub with Some c => c | None => k end.

Definition in_dom (k : Z) (sub : subst) : bool := existsb (fun p => fst p =? k) sub.

(** [Hptmap.replace_key ~decide:(assert false)]: [None] when a renamed key
    meets an existing binding that is not itself renamed. *)
Definition replace_key {V : Type} (sub : subst) (st : state V) : option (state V) :=
  let l := ZM.elements st in
  let collision := existsb (fun kv =>
      match sm_find (fst kv) sub with
      | Some c => match ZM.find c st with Some _ => negb (in_dom c sub) | None => false end
      | None => false
      end) l in
  if collision then None else Some (add_renamed (subst_key sub) l sm_top).

Definition revert_subst (sub : subst) : subst := map (fun p => (snd p, fst p)) sub.

(** [start_recursive_call]. *)
Definition sm_start_recursive_call {V : Type} (withdrawal : list Z) (sub : subst) (st : state V)
  : option (state V) :=
  replace_key sub (remove_bases withdrawal st).

(** [finalize_recursive_call]: [inter_with_shape base_withdrawal pre], then
    [disjoint_union] (assert false on a common key), then the reverted
    substitution. *)
Definition inter_step {V : Type} (st : state V) (acc : state V) (b : Z) : state V :=
  match ZM.find b st with Some v => ZM.add b v acc | None => acc end.

Definition sm_inter_with_shape {V : Type} (bases : list Z) (st : state V) : state V :=
  fold_left (inter_step st) bases sm_top.

Definition sm_disjoint_union {V : Type} (s1 s2 : state V) : option (state V) :=
  let l := ZM.elements s2 in
  if existsb (fun kv => match ZM.find (fst kv) s1 with Some _ => true | None => false end) l
  then None else Some (add_renamed (fun k => k) l s1).

Definition sm_finalize_recursive_call {V : Type} (withdrawal : list Z) (sub : subst)
  (pre post : state V) : option (state V) :=
  match sm_disjoint_union post (sm_inter_with_shape withdrawal pre) with
  | None => None
  | Some s => replace_key (revert_subst sub) s
  end.

(** Well-formed substitution: origins and copies are distinct, and no copy
    is an origin. *)
Definition wf_subst (sub : subst) : Prop :=
  NoDup (map fst sub) /\ NoDup (map snd sub) /\
  (forall a b, In a (map fst sub) -> In b (map snd sub) -> a <> b).

Lemma sm_find_subst_in : forall (sub : subst) k c, sm_find k sub = Some c -> In (k, c) sub.
Proof. intros. apply sm_find_in. exact H. Qed.

Lemma find_rename : forall V (r : Z -> Z) (st : state V) b w,
  ZM.find b (add_renamed r (ZM.elements st) sm_top) = Some w ->
  exists k, r k = b /\ ZM.find k st = Some w.
Proof.
  intros V r st b w F. destruct (find_add_renamed V r (ZM.elements st) sm_top b w F) as [[k [E I]]|F'].
  - exists k. split; [exact E | apply zfind_elements; exact I].
  - unfold sm_top in F'. rewrite zfind_empty in F'. discriminate.
Qed.

Lemma replace_key_ok : forall V (sub : subst) (st : state V),
  (forall c, In c (map snd sub) -> ZM.find c st = None) ->
  replace_key sub st = Some (add_renamed (subst_key sub) (ZM.elements st) sm_top).
Proof.
  intros V sub st H. unfold replace_key. cbv zeta.
  match goal with |- context [existsb ?f (ZM.elements st)] => destruct (existsb f (ZM.elements st)) eqn:T end;
    [| reflexivity].
  exfalso. apply existsb_exists in T as [[k v] [I T]]. cbn [fst snd] in T.
  destruct (sm_find k sub) as [c|] eqn:F; [| discriminate].
  destruct (ZM.find c st) as [w|] eqn:F2; [| discriminate].
  rewrite (H c) in F2; [discriminate |].
  apply in_map_iff; exists (k, c); split; [reflexivity | apply sm_find_in; exact F].
Qed.

Lemma origin_has_copy : forall (sub : subst) k, In k (map fst sub) -> exists c, sm_find k sub = Some c.
Proof.
  intros sub k Ik. induction sub as [| [a b] tl IH]; simpl in *; [destruct Ik |].
  destruct (Z.eqb_spec a k); [eexists; reflexivity |].
  destruct Ik as [Ik|Ik]; [congruence | apply IH; exact Ik].
Qed.

(** Entering a recursive call: the callee memory [cm'] holds the values of
    the renamed variables in their copies, the withdrawn variables are
    unconstrained, every other variable is unchanged. *)
Theorem sm_start_recursive_call_sound : forall V (g : V -> Z -> Prop) withdrawal sub st cm cm',
  wf_subst sub -> gamma_sm g st cm ->
  (forall c, In c (map snd sub) -> ZM.find c st = None) ->
  (forall o c, In (o, c) sub -> cm' c = cm o) ->
  (forall b, ~ In b (map fst sub) -> ~ In b (map snd sub) -> ~ In b withdrawal -> cm' b = cm b) ->
  exists s, sm_start_recursive_call withdrawal sub st = Some s /\ gamma_sm g s cm'.
Proof.
  intros V g withdrawal sub st cm cm' [N1 [N2 Dj]] G Hc Hsub Hoth.
  unfold sm_start_recursive_call.
  rewrite replace_key_ok.
  2:{ intros c I. destruct (ZM.find c (remove_bases withdrawal st)) as [v|] eqn:F; [| reflexivity].
      apply find_remove_bases in F as [F _]. rewrite (Hc c I) in F. discriminate. }
  eexists; split; [reflexivity |].
  intros b w x F C. apply find_rename in F as [k [Ek F]]. apply find_remove_bases in F as [F Nw].
  unfold subst_key in Ek. destruct (sm_find k sub) as [c|] eqn:Fs.
  - subst b. rewrite (Hsub k c (sm_find_in Z k c sub Fs)) in C. exact (G k w x F C).
  - subst b. rewrite Hoth in C.
    + exact (G k w x F C).
    + intros Ik. destruct (origin_has_copy sub k Ik) as [c0 F0]. congruence.
    + intros Ik. rewrite (Hc k Ik) in F. discriminate.
    + exact Nw.
Qed.

Lemma revert_subst_find : forall sub c o, wf_subst sub -> sm_find c (revert_subst sub) = Some o -> In (o, c) sub.
Proof.
  intros sub c o _ F. apply sm_find_in in F. unfold revert_subst in F.
  apply in_map_iff in F as [[a b] [E I]]. simpl in E. inversion E; subst. exact I.
Qed.

Lemma revert_subst_snd : forall sub, map snd (revert_subst sub) = map fst sub.
Proof. intros sub. unfold revert_subst. rewrite map_map. reflexivity. Qed.

Lemma revert_subst_fst : forall sub, map fst (revert_subst sub) = map snd sub.
Proof. intros sub. unfold revert_subst. rewrite map_map. reflexivity. Qed.


Lemma inter_fold_sound : forall V (st : state V) bases acc b v,
  ZM.find b (fold_left (inter_step st) bases acc) = Some v ->
  (ZM.find b st = Some v /\ In b bases) \/ ZM.find b acc = Some v.
Proof.
  intros V st bases. induction bases as [| a tl IH]; simpl; intros acc b v F; [right; exact F |].
  destruct (IH _ b v F) as [[F1 I]|F2]; [left; split; [exact F1 | right; exact I] |].
  unfold inter_step in F2. destruct (ZM.find a st) as [va|] eqn:Fa; [| right; exact F2].
  rewrite zfind_add in F2. destruct (Z.eqb_spec b a) as [E|E]; [| right; exact F2].
  subst. inversion F2; subst. left. split; [exact Fa | left; reflexivity].
Qed.

Lemma inter_fold_keep : forall V (st : state V) bases acc b v,
  ZM.find b st = Some v -> ZM.find b acc = Some v ->
  ZM.find b (fold_left (inter_step st) bases acc) = Some v.
Proof.
  intros V st bases. induction bases as [| a tl IH]; simpl; intros acc b v Fs Fa; [exact Fa |].
  apply IH; [exact Fs |]. unfold inter_step. destruct (ZM.find a st) as [va|] eqn:Fa'; [| exact Fa].
  rewrite zfind_add. destruct (Z.eqb_spec b a) as [E|E]; [subst; congruence | exact Fa].
Qed.

Lemma inter_fold_complete : forall V (st : state V) bases acc b v,
  In b bases -> ZM.find b st = Some v ->
  ZM.find b (fold_left (inter_step st) bases acc) = Some v.
Proof.
  intros V st bases. induction bases as [| a tl IH]; simpl; intros acc b v I Fs; [destruct I |].
  destruct I as [E|I]; [| apply IH; assumption].
  subst a. apply inter_fold_keep; [exact Fs |]. unfold inter_step. rewrite Fs.
  rewrite zfind_add, Z.eqb_refl. reflexivity.
Qed.

Lemma find_inter_with_shape : forall V bases (st : state V) b v,
  ZM.find b (sm_inter_with_shape bases st) = Some v -> ZM.find b st = Some v /\ In b bases.
Proof.
  intros V bases st b v F. destruct (inter_fold_sound V st bases sm_top b v F) as [H|H]; [exact H |].
  unfold sm_top in H. rewrite zfind_empty in H. discriminate.
Qed.

Lemma find_add_all : forall V (l : list (Z * V)) acc b w,
  ZM.find b (add_renamed (fun k => k) l acc) = Some w -> In (b, w) l \/ ZM.find b acc = Some w.
Proof.
  intros V l acc b w F. destruct (find_add_renamed V (fun k => k) l acc b w F) as [[k [E I]]|F'].
  - left. subst. exact I.
  - right. exact F'.
Qed.

(** Leaving a recursive call: [post] has no binding for the origins and the
    withdrawn variables (they left scope), the final caller memory [cmF]
    takes the substituted variables back from their copies, the withdrawn
    ones from the caller's memory [cmp], and every other variable from
    the callee's final memory [cmq]. *)
Theorem sm_finalize_recursive_call_sound : forall V (g : V -> Z -> Prop) withdrawal sub pre post cmp cmq cmF,
  wf_subst sub ->
  (forall a b, In a withdrawal -> In b (map fst sub) \/ In b (map snd sub) -> a <> b) ->
  gamma_sm g pre cmp -> gamma_sm g post cmq ->
  (forall b, In b withdrawal \/ In b (map fst sub) -> ZM.find b post = None) ->
  (forall o c, In (o, c) sub -> cmF o = cmq c) ->
  (forall w, In w withdrawal -> cmF w = cmp w) ->
  (forall b, ~ In b (map fst sub) -> ~ In b (map snd sub) -> ~ In b withdrawal -> cmF b = cmq b) ->
  exists s, sm_finalize_recursive_call withdrawal sub pre post = Some s /\ gamma_sm g s cmF.
Proof.
  intros V g withdrawal sub pre post cmp cmq cmF Wf DjW Gp Gq Hpost Hsub Hw Hoth.
  destruct Wf as [N1 [N2 Dj]].
  unfold sm_finalize_recursive_call, sm_disjoint_union. cbv zeta.
  assert (Hinter : forall b v, ZM.find b (sm_inter_with_shape withdrawal pre) = Some v ->
                     ZM.find b pre = Some v /\ In b withdrawal)
    by (intros b v F; exact (find_inter_with_shape V withdrawal pre b v F)).
  match goal with |- context [existsb ?f (ZM.elements (sm_inter_with_shape withdrawal pre))] =>
    destruct (existsb f (ZM.elements (sm_inter_with_shape withdrawal pre))) eqn:E end.
  { exfalso. apply existsb_exists in E as [[b v] [I T]]. cbn [fst snd] in T.
    apply zfind_elements in I. apply Hinter in I as [_ Iw].
    rewrite (Hpost b (or_introl Iw)) in T. discriminate. }
  set (inter := sm_inter_with_shape withdrawal pre) in *.
  set (s := add_renamed (fun k => k) (ZM.elements inter) post).
  assert (Hs : forall b w, ZM.find b s = Some w -> ZM.find b inter = Some w \/ ZM.find b post = Some w).
  { intros b w F. destruct (find_add_all V _ post b w F) as [I|F'].
    - left. apply zfind_elements. exact I.
    - right. exact F'. }
  rewrite replace_key_ok.
  2:{ intros c I. rewrite revert_subst_snd in I.
      destruct (ZM.find c s) as [w|] eqn:F; [| reflexivity].
      destruct (Hs c w F) as [Fi|Fp].
      - apply Hinter in Fi as [_ Iw]. exfalso. exact (DjW c c Iw (or_introl I) eq_refl).
      - rewrite (Hpost c (or_intror I)) in Fp. discriminate. }
  eexists; split; [reflexivity |].
  intros b w x F C. apply find_rename in F as [k [Ek F]].
  unfold subst_key in Ek. destruct (sm_find k (revert_subst sub)) as [o|] eqn:Fr.
  - subst b. pose proof (revert_subst_find sub k o (conj N1 (conj N2 Dj)) Fr) as Ik.
    rewrite (Hsub o k Ik) in C. destruct (Hs k w F) as [Fi|Fp].
    + exfalso. apply Hinter in Fi as [_ Iw].
      apply (DjW k k Iw); [right; apply in_map_iff; exists (o, k); split; [reflexivity | exact Ik] | reflexivity].
    + exact (Gq k w x Fp C).
  - subst b. assert (~ In k (map snd sub)) as Nk.
    { intros Ik. rewrite <- revert_subst_fst in Ik.
      destruct (origin_has_copy (revert_subst sub) k Ik) as [c0 F0]. congruence. }
    destruct (Hs k w F) as [Fi|Fp].
    + apply Hinter in Fi as [Fi Iw]. rewrite (Hw k Iw) in C. exact (Gp k w x Fi C).
    + assert (~ In k (map fst sub)) as Nf.
      { intros If. rewrite (Hpost k (or_intror If)) in Fp. discriminate. }
      assert (~ In k withdrawal) as Nw.
      { intros Iw. rewrite (Hpost k (or_introl Iw)) in Fp. discriminate. }
      rewrite (Hoth k Nf Nk Nw) in C. exact (Gq k w x Fp C).
Qed.

(** The [disjoint_union] of [finalize_recursive_call] aborts (assert false)
    when [post] still binds a withdrawn variable; this cannot happen when the
    callee's formals and locals have left scope. *)
Theorem sm_finalize_recursive_collision_aborts : forall V withdrawal sub (pre post : state V) w v v',
  In w withdrawal -> ZM.find w pre = Some v -> ZM.find w post = Some v' ->
  sm_finalize_recursive_call withdrawal sub pre post = None.
Proof.
  intros V withdrawal sub pre post w v v' Iw Fp F. unfold sm_finalize_recursive_call, sm_disjoint_union. cbv zeta.
  match goal with |- context [existsb ?f (ZM.elements (sm_inter_with_shape withdrawal pre))] =>
    destruct (existsb f (ZM.elements (sm_inter_with_shape withdrawal pre))) eqn:T end; [reflexivity |].
  exfalso. apply not_true_iff_false in T. apply T. apply existsb_exists. exists (w, v). split.
  - apply zfind_elements. unfold sm_inter_with_shape. apply inter_fold_complete; assumption.
  - cbn [fst snd]. rewrite F. reflexivity.
Qed.

(** [Make_Domain.overwrite] / [reuse] (Mem_exec): the bindings of [by_],
    then those of [on] outside [bases]. *)
Definition sm_overwrite {V : Type} (bases : list Z) (on by_ : state V) : state V :=
  add_renamed (fun k => k) (ZM.elements by_) (remove_bases bases on).

Definition sm_reuse {V : Type} (bases : list Z) (current_input previous_output : state V) : state V :=
  sm_overwrite bases current_input previous_output.

(** Mem_exec replay: [cm_out] differs from [cm_in] only on the written
    bases, and [previous_output] describes [cm_out]. *)
Theorem sm_reuse_sound : forall V (g : V -> Z -> Prop) bases cur prev cm_in cm_out,
  gamma_sm g cur cm_in -> gamma_sm g prev cm_out ->
  (forall b, ~ In b bases -> cm_out b = cm_in b) ->
  gamma_sm g (sm_reuse bases cur prev) cm_out.
Proof.
  intros V g bases cur prev cm_in cm_out Gc Gp H b w x F C. unfold sm_reuse, sm_overwrite in F.
  destruct (find_add_all V _ _ b w F) as [I|F'].
  - exact (Gp b w x (proj2 (zfind_elements V b w prev) I) C).
  - apply find_remove_bases in F' as [F' N]. rewrite H in C by exact N. exact (Gc b w x F' C).
Qed.

(** ========================================================================= *)
(** Section 7: The domain transfer functions ([Make_Domain])                  *)
(** ========================================================================= *)

(** [bind_loc]: a determinate value is stored, an indeterminate one
    ([`Bottom]) removes the location (which can raise [Error_Top]). *)
Definition sd_bind_loc {V : Type} (o : vops V) (e : env) (l : sloc) (typ : Z) (v : option V)
  (st : state V) : option (state V) :=
  match v with
  | Some w => Some (sm_add o e l typ w st)
  | None => sm_remove_loc l st
  end.

(** [start_call]: recursion, then the formals bound to the arguments.  A
    formal is a precise location of its own base. *)
Definition formal_loc (e : env) (f : Z) : sloc :=
  mk_sloc (AMap [(f, Some [0])]) (match sm_find f e with Some vi => Some (vi_size vi) | None => None end).

Definition sd_bind_formals {V : Type} (o : vops V) (e : env) (args : list (Z * Z * option V))
  (st : state V) : state V :=
  fold_left (fun acc a =>
    let '(f, typ, v) := a in
    match sd_bind_loc o e (formal_loc e f) typ v acc with Some s => s | None => acc end) args st.

Definition sd_leave_scope {V : Type} (vars : list Z) (st : state V) : state V :=
  sm_remove_variables vars st.

Definition sd_logic_assign {V : Type} (l : sloc) (st : state V) : option (state V) :=
  sm_remove_loc l st.

Theorem sd_bind_loc_value_sound : forall V o g (Hv : @vsound V o g) e l typ w st cm cm' b0 o0 x,
  gamma_sm g st cm -> loc_contains l b0 o0 -> g w x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' ->
  exists s, sd_bind_loc o e l typ (Some w) st = Some s /\ gamma_sm g s cm'.
Proof.
  intros. eexists; split; [reflexivity |]. eapply sm_add_sound; eauto.
Qed.

Theorem sd_bind_loc_indeterminate_sound : forall V o (g : V -> Z -> Prop) e l typ st s cm cm',
  sd_bind_loc o e l typ None st = Some s -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) -> gamma_sm g s cm'.
Proof. intros V o g e l typ st s cm cm' E G H. exact (sm_remove_loc_sound V g l st s cm cm' E G H). Qed.

Theorem sd_leave_scope_sound : forall V (g : V -> Z -> Prop) vars st cm cm',
  gamma_sm g st cm -> (forall b, ~ In b vars -> cm' b = cm b) ->
  gamma_sm g (sd_leave_scope vars st) cm'.
Proof. intros. apply sm_remove_variables_sound with cm; assumption. Qed.

Theorem sd_logic_assign_sound : forall V (g : V -> Z -> Prop) l st s cm cm',
  sd_logic_assign l st = Some s -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) -> gamma_sm g s cm'.
Proof. intros. eapply sm_remove_loc_sound; eauto. Qed.

(** ========================================================================= *)
(** Section 8: The sign domain ([Sign_domain] = [Make_Domain (Sign_value)])   *)
(** ========================================================================= *)

Definition sign_vops : vops sign :=
  mk_vops s_top s_join s_narrow s_is_included sign_eqb.

Theorem sign_vsound : vsound sign_vops gamma.
Proof.
  constructor; simpl.
  - apply gamma_top.
  - apply s_join_sound_l.
  - apply s_join_sound_r.
  - apply s_narrow_sound.
  - apply s_is_included_sound.
Qed.

Theorem sign_narrow_refines : forall a b c x, s_narrow a b = Some c -> gamma a x -> gamma b x -> gamma c x.
Proof.
  intros a b c x E Ga Gb. destruct (s_narrow_sound a b x Ga Gb) as [r [E' G]]. congruence.
Qed.

Definition sign_state : Type := state sign.

Definition sign_add (e : env) (l : sloc) (typ : Z) (v : sign) (st : sign_state) : sign_state :=
  sm_add sign_vops e l typ v st.
Definition sign_find (e : env) (l : sloc) (typ : Z) (st : sign_state) : sign :=
  sm_find_loc sign_vops e l typ st.
Definition sign_join (s1 s2 : sign_state) : sign_state := sm_join sign_vops s1 s2.
Definition sign_is_included (s1 s2 : sign_state) : bool := sm_is_included sign_vops s1 s2.
Definition sign_narrow (s1 s2 : sign_state) : option sign_state := sm_narrow sign_vops s1 s2.

Theorem sign_add_sound : forall e l typ v st cm cm' b0 o0 x,
  gamma_sm gamma st cm -> loc_contains l b0 o0 -> gamma v x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' ->
  gamma_sm gamma (sign_add e l typ v st) cm'.
Proof. intros. eapply sm_add_sound; eauto. exact sign_vsound. Qed.

Theorem sign_find_sound : forall e l typ st cm b0 o0 x,
  gamma_sm gamma st cm -> loc_contains l b0 o0 ->
  read_rel e b0 o0 (sl_size l) typ x cm -> gamma (sign_find e l typ st) x.
Proof. intros. eapply sm_find_loc_sound; eauto. exact sign_vsound. Qed.

Theorem sign_join_sound : forall s1 s2 cm,
  gamma_sm gamma s1 cm \/ gamma_sm gamma s2 cm -> gamma_sm gamma (sign_join s1 s2) cm.
Proof.
  intros s1 s2 cm [G|G]; [apply sm_join_sound_l | apply sm_join_sound_r]; try exact sign_vsound; exact G.
Qed.

Theorem sign_narrow_sound : forall s1 s2 r cm,
  sign_narrow s1 s2 = Some r -> gamma_sm gamma s1 cm -> gamma_sm gamma s2 cm -> gamma_sm gamma r cm.
Proof. intros. eapply sm_narrow_sound; eauto. exact sign_vsound. exact sign_narrow_refines. Qed.

(** Only integral variables are tracked by the sign domain. *)
Definition sign_track_variable (is_integral : bool) : bool := is_integral.

(** A strong update on an exact location: the stored sign is exactly the
    one assigned. *)
Theorem sign_add_exact : forall e b typ size v st,
  covers_base e b (Some [0]) (Some size) typ = true -> sign_eqb v s_top = false ->
  ZM.find b (sign_add e (mk_sloc (AMap [(b, Some [0])]) (Some size)) typ v st) = Some v.
Proof.
  intros e b typ size v st Cov T. unfold sign_add, sm_add. simpl. rewrite Cov. simpl.
  unfold store_canon. simpl. rewrite T. rewrite zfind_add, Z.eqb_refl. reflexivity.
Qed.
