(** * SimpleMemory: verified model of Frama-C 34.0~beta [Simple_memory]
    (plugins/eva/src/domains/simple_memory.ml) and of the [Simpler_domains]
    contract it implements for non-relational leaf values.

    The memory maps bases (variables) to abstract values of a leaf lattice
    [V]; an absent base is top.  Backed by [HptmapVerified] canonical
    big-endian Patricia trees ([ptree V]) with parametric O(1) subtree-sharing
    callbacks ([fast_eq], [val_fast_eq]) and pure node-interning hooks
    ([intern]).  [Simple_memory] is instantiated with the sign lattice at the
    end of the file ([Sign_domain]). *)

From Stdlib Require Import ZArith Bool Lia List.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From InoutSignVerified Require Import SignValue.

Import ListNotations.
Open Scope Z_scope.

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
    + destruct (Z.eqb_spec a k'); subst; [destruct (Z.eqb_spec k' k); [lia | reflexivity] | exact IH].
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

Lemma assoc_find_sm_find : forall V k (l : list (Z * V)), assoc_find k l = sm_find k l.
Proof.
  intros V k l. induction l as [| [a v] tl IH]; simpl; [reflexivity |].
  destruct (Z.eqb_spec k a), (Z.eqb_spec a k); try lia; [reflexivity | exact IH].
Qed.

Lemma ps_find_of_list : forall l k, pt_find k (ps_of_list l) = Some tt <-> In k l.
Proof.
  intros l k. rewrite <- ps_mem_find_iff. induction l as [| a tl IH].
  - unfold ps_of_list. simpl. rewrite ps_mem_empty. split; [discriminate | intros []].
  - change (ps_of_list (a :: tl)) with (ps_add a (ps_of_list tl)).
    rewrite ps_mem_add by apply wf_ps_of_list.
    rewrite orb_true_iff, Z.eqb_eq, IH.
    split; intros [H|H]; [left; symmetry; exact H | right; exact H | left; symmetry; exact H | right; exact H].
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

Record var_info : Type := mk_var_info {
  vi_size : Z;
  vi_typ : Z;
  vi_tracked : bool;
  vi_volatile : bool
}.

Definition env : Type := list (Z * var_info).
Definition offsets : Type := option (list Z).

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

Definition covers_base (e : env) (b : Z) (os : offsets) (size : option Z) (typ : Z) : bool :=
  match sm_find b e with
  | Some vi =>
      negb (vi_volatile vi) && vi_tracked vi && (typ =? vi_typ vi) && is_zero_offsets os
      && size_eqb size (vi_size vi)
  | None => false
  end.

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

Definition cmem : Type := Z -> option Z.

Definition cm_update (cm : cmem) (b : Z) (x : option Z) : cmem :=
  fun b' => if b' =? b then x else cm b'.

Definition write_rel (e : env) (b o : Z) (size : option Z) (typ : Z) (x : Z) (cm cm' : cmem) : Prop :=
  (forall b', b' <> b -> cm' b' = cm b') /\ (precise_access e b o size typ -> cm' b = Some x).

Definition read_rel (e : env) (b o : Z) (size : option Z) (typ : Z) (x : Z) (cm : cmem) : Prop :=
  precise_access e b o size typ -> cm b = Some x.

(** ========================================================================= *)
(** Section 4: The memory ([Make_Memory]) on [HptmapVerified]                 *)
(** ========================================================================= *)

Definition state (V : Type) : Type := ptree V.
Definition wf_state {V : Type} (st : state V) : Prop := wf_ptree st.

Definition intern_ok {V : Type} (intern : state V -> state V) : Prop :=
  forall t, intern t = t.
Definition feq_ok {V : Type} (fast_eq : state V -> state V -> bool) : Prop :=
  forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b.
Definition vfeq_ok {V : Type} (val_fast_eq : V -> V -> bool) : Prop :=
  forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2.
Definition veqb_ok {V : Type} (o : vops V) : Prop :=
  forall v1 v2, v_eqb o v1 v2 = true <-> v1 = v2.

Definition gamma_sm {V : Type} (g : V -> Z -> Prop) (st : state V) (cm : cmem) : Prop :=
  forall b v x, pt_find b st = Some v -> cm b = Some x -> g v x.

Definition sm_top {V : Type} : state V := pt_empty.
Definition sm_bindings {V : Type} (st : state V) : list (Z * V) := pt_to_list st.

Definition sm_of_list_hc {V : Type} (intern : state V -> state V) (l : list (Z * V)) : state V :=
  pt_of_list_hc intern l.
Definition sm_of_list {V : Type} (l : list (Z * V)) : state V := sm_of_list_hc (fun x => x) l.

Definition add_renamed_hc {V : Type} (intern : state V -> state V) (r : Z -> Z)
    (l : list (Z * V)) (acc : state V) : state V :=
  fold_left (fun a kv => pt_add_hc intern (r (fst kv)) (snd kv) a) l acc.
Definition add_renamed {V : Type} (r : Z -> Z) (l : list (Z * V)) (acc : state V) : state V :=
  add_renamed_hc (fun x => x) r l acc.

Definition find_or_top {V : Type} (o : vops V) (b : Z) (st : state V) : V :=
  match pt_find b st with Some v => v | None => v_top o end.

Definition store_canon_hc {V : Type} (intern : state V -> state V) (o : vops V)
    (b : Z) (v : V) (st : state V) : state V :=
  if v_eqb o v (v_top o) then pt_remove_hc intern b st else pt_add_hc intern b v st.
Definition store_canon {V : Type} (o : vops V) (b : Z) (v : V) (st : state V) : state V :=
  store_canon_hc (fun x => x) o b v st.

Definition add_base_hc {V : Type} (intern : state V -> state V) (o : vops V) (e : env)
    (size : option Z) (typ : Z) (exact : bool) (v : V) (st : state V) (bo : Z * offsets) : state V :=
  let (b, os) := bo in
  if covers_base e b os size typ then
    let v' := if exact then v else v_join o v (find_or_top o b st) in
    store_canon_hc intern o b v' st
  else pt_remove_hc intern b st.

Definition add_base {V : Type} (o : vops V) (e : env) (size : option Z) (typ : Z) (exact : bool)
    (v : V) (st : state V) (bo : Z * offsets) : state V :=
  add_base_hc (fun x => x) o e size typ exact v st bo.

Definition remove_bases_hc {V : Type} (intern : state V -> state V) (bs : list Z) (st : state V)
    : state V :=
  fold_left (fun acc b => pt_remove_hc intern b acc) bs st.
Definition remove_bases {V : Type} (bs : list Z) (st : state V) : state V :=
  remove_bases_hc (fun x => x) bs st.

Definition sm_add_hc {V : Type} (intern : state V -> state V) (o : vops V) (e : env)
    (l : sloc) (typ : Z) (v : V) (st : state V) : state V :=
  match sl_addr l with
  | ATopAll => sm_top
  | ATopBases bs => remove_bases_hc intern bs st
  | AMap m => fold_left (add_base_hc intern o e (sl_size l) typ (exact_addr (sl_addr l)) v) m st
  end.
Definition sm_add {V : Type} (o : vops V) (e : env) (l : sloc) (typ : Z) (v : V) (st : state V)
    : state V := sm_add_hc (fun x => x) o e l typ v st.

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

Definition sm_remove_loc_hc {V : Type} (intern : state V -> state V) (l : sloc) (st : state V)
    : option (state V) :=
  match sl_addr l with
  | ATopAll => None
  | ATopBases bs => Some (remove_bases_hc intern bs st)
  | AMap m => Some (remove_bases_hc intern (map fst m) st)
  end.
Definition sm_remove_loc {V : Type} (l : sloc) (st : state V) : option (state V) :=
  sm_remove_loc_hc (fun x => x) l st.

Definition sm_remove_loc_fixed_hc {V : Type} (intern : state V -> state V) (l : sloc)
    (st : state V) : state V :=
  match sm_remove_loc_hc intern l st with Some s => s | None => sm_top end.
Definition sm_remove_loc_fixed {V : Type} (l : sloc) (st : state V) : state V :=
  sm_remove_loc_fixed_hc (fun x => x) l st.

Definition sm_remove_variables_hc {V : Type} (intern : state V -> state V) (vars : list Z)
    (st : state V) : state V := remove_bases_hc intern vars st.
Definition sm_remove_variables {V : Type} (vars : list Z) (st : state V) : state V :=
  sm_remove_variables_hc (fun x => x) vars st.

(** Lattice operations with O(1) [fast_eq] and [val_fast_eq] short-circuits. *)
Definition join_decide_hc {V : Type} (o : vops V) (_ : Z) (v1 v2 : V) : option V :=
  if v_eqb o v1 v2 then Some v1
  else
    let r := v_join o v1 v2 in
    if v_eqb o r (v_top o) then None else Some r.

Definition sm_join_hc {V : Type} (intern : state V -> state V)
    (fast_eq : state V -> state V -> bool) (val_fast_eq : V -> V -> bool)
    (o : vops V) (s1 s2 : state V) : state V :=
  pt_inter_hc intern fast_eq val_fast_eq (join_decide_hc o) s1 s2.

Definition sm_widen_hc {V : Type} (intern : state V -> state V)
    (fast_eq : state V -> state V -> bool) (val_fast_eq : V -> V -> bool)
    (o : vops V) (s1 s2 : state V) : state V :=
  sm_join_hc intern fast_eq val_fast_eq o s1 s2.

Definition sm_join {V : Type} (o : vops V) (s1 s2 : state V) : state V :=
  pt_generic_merge_hc (fun x => x) (fun _ _ => None) (fun _ => Empty) (fun _ => Empty)
    (fun _ v1 v2 =>
       let r := v_join o v1 v2 in
       if v_eqb o r (v_top o) then None else Some r)
    s1 s2.

Definition sm_widen {V : Type} (o : vops V) (s1 s2 : state V) : state V := sm_join o s1 s2.

Definition sm_is_included_hc {V : Type} (fast_eq : state V -> state V -> bool)
    (val_fast_eq : V -> V -> bool) (o : vops V) (s1 s2 : state V) : bool :=
  pt_is_included fast_eq val_fast_eq (fun v2 v1 => v_is_included o v1 v2) s2 s1.

Definition sm_is_included {V : Type} (o : vops V) (s1 s2 : state V) : bool :=
  sm_is_included_hc (fun _ _ => false) (fun _ _ => false) o s1 s2.

Definition sm_narrow_compat_hc {V : Type} (fast_eq : state V -> state V -> bool)
    (val_fast_eq : V -> V -> bool) (o : vops V) (s1 s2 : state V) : bool :=
  pt_binary_predicate Pred_Universal
    (fun a b => if fast_eq a b then FD_True else FD_Unknown)
    (fun _ v1 v2 =>
       if val_fast_eq v1 v2 then true
       else if v_eqb o v1 v2 then true
       else match v_narrow o v1 v2 with Some _ => true | None => false end)
    (fun _ => true) (fun _ => true) s1 s2.

Definition narrow_decide_hc {V : Type} (o : vops V) (_ : Z) (v1 v2 : V) : V :=
  if v_eqb o v1 v2 then v1
  else match v_narrow o v1 v2 with Some w => w | None => v1 end.

Definition sm_narrow_hc {V : Type} (intern : state V -> state V)
    (fast_eq : state V -> state V -> bool) (val_fast_eq : V -> V -> bool)
    (o : vops V) (s1 s2 : state V) : option (state V) :=
  if sm_narrow_compat_hc fast_eq val_fast_eq o s1 s2 then
    Some (pt_join_hc intern fast_eq val_fast_eq (narrow_decide_hc o) s1 s2)
  else None.

Definition sm_narrow_compat_plain {V : Type} (o : vops V) (s1 s2 : state V) : bool :=
  pt_binary_predicate Pred_Universal (fun _ _ => FD_Unknown)
    (fun _ v1 v2 => match v_narrow o v1 v2 with Some _ => true | None => false end)
    (fun _ => true) (fun _ => true) s1 s2.

Definition sm_narrow {V : Type} (o : vops V) (s1 s2 : state V) : option (state V) :=
  if sm_narrow_compat_plain o s1 s2 then
    Some (pt_merge (fun _ _ => false) false
            (fun _ v1 v2 => match v_narrow o v1 v2 with Some w => Some w | None => Some v1 end)
            HEA_Neutral HEA_Neutral s1 s2)
  else None.

(** ========================================================================= *)
(** Section 5: Well-formedness and soundness of the memory operations         *)
(** ========================================================================= *)

Theorem sm_top_wf : forall V, wf_state (@sm_top V).
Proof. intros V. exact wf_pt_empty. Qed.

Theorem sm_of_list_hc_wf : forall V (intern : state V -> state V) (l : list (Z * V)),
  intern_ok intern -> wf_state (sm_of_list_hc intern l).
Proof. intros V intern l Hi. apply wf_pt_of_list_hc. exact Hi. Qed.

Lemma find_sm_of_list_hc : forall V (intern : state V -> state V) (l : list (Z * V)) b,
  intern_ok intern -> pt_find b (sm_of_list_hc intern l) = sm_find b l.
Proof.
  intros V intern l b Hi. unfold sm_of_list_hc.
  rewrite pt_find_of_list_hc by exact Hi. apply assoc_find_sm_find.
Qed.

Lemma intern_ok_id : forall V, intern_ok (fun t : state V => t).
Proof. intros V t. reflexivity. Qed.

Lemma find_sm_of_list : forall V (l : list (Z * V)) b, pt_find b (sm_of_list l) = sm_find b l.
Proof. intros V l b. apply find_sm_of_list_hc, intern_ok_id. Qed.

Lemma wf_add_renamed_hc : forall V (intern : state V -> state V) (r : Z -> Z)
    (l : list (Z * V)) acc,
  intern_ok intern -> wf_state acc -> wf_state (add_renamed_hc intern r l acc).
Proof.
  intros V intern r l. unfold add_renamed_hc. induction l as [| [k v] tl IH]; simpl; intros acc Hi Ha.
  - exact Ha.
  - apply IH; [exact Hi | apply wf_pt_add_hc; assumption].
Qed.

Lemma find_add_renamed_hc : forall V (intern : state V -> state V) (r : Z -> Z)
    (l : list (Z * V)) acc b w,
  intern_ok intern -> wf_state acc ->
  pt_find b (add_renamed_hc intern r l acc) = Some w ->
  (exists k, r k = b /\ In (k, w) l) \/ pt_find b acc = Some w.
Proof.
  intros V intern r l. unfold add_renamed_hc. induction l as [| [k v] tl IH]; simpl; intros acc b w Hi Ha F.
  - right. exact F.
  - assert (Ha' : wf_state (pt_add_hc intern (r k) v acc)) by (apply wf_pt_add_hc; assumption).
    destruct (IH _ b w Hi Ha' F) as [[k' [E I]]|F'].
    + left. exists k'. split; [exact E | right; exact I].
    + rewrite pt_find_add_hc in F' by assumption. destruct (Z.eqb_spec b (r k)) as [E|E].
      * left. exists k. inversion F'; subst. split; [reflexivity | left; reflexivity].
      * right. exact F'.
Qed.

Lemma wf_remove_bases_hc : forall V (intern : state V -> state V) bs st,
  intern_ok intern -> wf_state st -> wf_state (remove_bases_hc intern bs st).
Proof.
  intros V intern bs. unfold remove_bases_hc. induction bs as [| a tl IH]; simpl; intros st Hi Hs.
  - exact Hs.
  - apply IH; [exact Hi | apply wf_pt_remove_hc; assumption].
Qed.

Lemma find_remove_bases_hc : forall V (intern : state V -> state V) bs b (v : V) st,
  intern_ok intern -> wf_state st ->
  pt_find b (remove_bases_hc intern bs st) = Some v <-> pt_find b st = Some v /\ ~ In b bs.
Proof.
  intros V intern bs. unfold remove_bases_hc. induction bs as [| a tl IH]; simpl; intros b v st Hi Hs.
  - tauto.
  - rewrite IH by (exact Hi || apply wf_pt_remove_hc; assumption).
    rewrite pt_find_remove_hc by assumption. destruct (Z.eqb_spec b a) as [E|E].
    + split; [intros [H _]; discriminate | intros [_ H]; exfalso; apply H; left; symmetry; exact E].
    + split; [intros [H1 H2]; split; [exact H1 | intros [E2|E2]; [congruence | tauto]]
             | intros [H1 H2]; split; [exact H1 | intros I; apply H2; right; exact I]].
Qed.

Theorem gamma_sm_top : forall V (g : V -> Z -> Prop) cm, gamma_sm g sm_top cm.
Proof. intros V g cm b v x H. unfold sm_top in H. rewrite pt_find_empty in H. discriminate. Qed.

Theorem sm_find_sound : forall V (g : V -> Z -> Prop) st cm b v x,
  gamma_sm g st cm -> pt_find b st = Some v -> cm b = Some x -> g v x.
Proof. intros V g st cm b v x G F C. exact (G b v x F C). Qed.

Lemma find_or_top_sound : forall V o g (Hv : @vsound V o g) st cm b x,
  gamma_sm g st cm -> cm b = Some x -> g (find_or_top o b st) x.
Proof.
  intros V o g Hv st cm b x G C. unfold find_or_top.
  destruct (pt_find b st) eqn:F; [exact (G b v x F C) | apply (vs_top o g Hv)].
Qed.

Lemma gamma_sm_remove_hc : forall V (intern : state V -> state V) (g : V -> Z -> Prop) b st cm cm',
  intern_ok intern -> wf_state st ->
  gamma_sm g st cm -> (forall b', b' <> b -> cm' b' = cm b') ->
  gamma_sm g (pt_remove_hc intern b st) cm'.
Proof.
  intros V intern g b st cm cm' Hi Hs G Hcm b' v x F C. rewrite pt_find_remove_hc in F by assumption.
  destruct (Z.eqb_spec b' b) as [E|N]; [discriminate |].
  rewrite Hcm in C by exact N. exact (G b' v x F C).
Qed.

Lemma gamma_sm_remove_bases_hc : forall V (intern : state V -> state V) (g : V -> Z -> Prop)
    bs st cm cm',
  intern_ok intern -> wf_state st ->
  gamma_sm g st cm -> (forall b', ~ In b' bs -> cm' b' = cm b') ->
  gamma_sm g (remove_bases_hc intern bs st) cm'.
Proof.
  intros V intern g bs st cm cm' Hi Hs G H b v x F C.
  apply (find_remove_bases_hc V intern bs b v st Hi Hs) in F as [F N].
  rewrite H in C by exact N. exact (G b v x F C).
Qed.

Theorem gamma_sm_remove_bases : forall V (g : V -> Z -> Prop) bs st cm cm',
  wf_state st -> gamma_sm g st cm -> (forall b', ~ In b' bs -> cm' b' = cm b') ->
  gamma_sm g (remove_bases bs st) cm'.
Proof. intros. eapply gamma_sm_remove_bases_hc; [apply intern_ok_id | eauto..]. Qed.

Lemma wf_store_canon_hc : forall V (intern : state V -> state V) o b v st,
  intern_ok intern -> wf_state st -> wf_state (store_canon_hc intern o b v st).
Proof.
  intros V intern o b v st Hi Hs. unfold store_canon_hc.
  destruct (v_eqb o v (v_top o)); [apply wf_pt_remove_hc | apply wf_pt_add_hc]; assumption.
Qed.

Lemma gamma_sm_store_canon_hc : forall V (intern : state V -> state V) o g b v st cm cm',
  intern_ok intern -> wf_state st ->
  gamma_sm g st cm -> (forall b', b' <> b -> cm' b' = cm b') ->
  (forall x, cm' b = Some x -> g v x) ->
  @gamma_sm V g (store_canon_hc intern o b v st) cm'.
Proof.
  intros V intern o g b v st cm cm' Hi Hs G Hcm Hb. unfold store_canon_hc.
  destruct (v_eqb o v (v_top o)).
  - exact (gamma_sm_remove_hc V intern g b st cm cm' Hi Hs G Hcm).
  - intros b' w x F C. rewrite pt_find_add_hc in F by assumption. destruct (Z.eqb_spec b' b) as [E|N].
    + subst. inversion F; subst. exact (Hb x C).
    + rewrite Hcm in C by exact N. exact (G b' w x F C).
Qed.

Lemma wf_add_base_hc : forall V (intern : state V -> state V) o e size typ exact v st bo,
  intern_ok intern -> wf_state st -> wf_state (add_base_hc intern o e size typ exact v st bo).
Proof.
  intros V intern o e size typ exact v st [b os] Hi Hs. unfold add_base_hc.
  destruct (covers_base e b os size typ); [apply wf_store_canon_hc | apply wf_pt_remove_hc]; assumption.
Qed.

Lemma wf_fold_add_base_hc : forall V (intern : state V -> state V) o e size typ exact v m st,
  intern_ok intern -> wf_state st -> wf_state (fold_left (add_base_hc intern o e size typ exact v) m st).
Proof.
  intros V intern o e size typ exact v m. induction m as [| bo tl IH]; simpl; intros st Hi Hs; [exact Hs |].
  apply IH; [exact Hi | apply wf_add_base_hc; assumption].
Qed.

Theorem sm_add_hc_wf : forall V (intern : state V -> state V) o e l typ v st,
  intern_ok intern -> wf_state st -> wf_state (sm_add_hc intern o e l typ v st).
Proof.
  intros V intern o e [a size] typ v st Hi Hs. unfold sm_add_hc; simpl.
  destruct a as [| bs | m]; [apply sm_top_wf | apply wf_remove_bases_hc | apply wf_fold_add_base_hc]; assumption.
Qed.

Lemma add_base_weak_hc : forall V (intern : state V -> state V) o g (Hv : @vsound V o g)
    e size typ v st cm bo,
  intern_ok intern -> wf_state st ->
  gamma_sm g st cm -> gamma_sm g (add_base_hc intern o e size typ false v st bo) cm.
Proof.
  intros V intern o g Hv e size typ v st cm [b os] Hi Hs G. unfold add_base_hc.
  destruct (covers_base e b os size typ).
  - apply (gamma_sm_store_canon_hc V intern o g b _ st cm cm Hi Hs G (fun _ _ => eq_refl)).
    intros x C. apply (vs_join_r o g Hv). exact (find_or_top_sound V o g Hv st cm b x G C).
  - exact (gamma_sm_remove_hc V intern g b st cm cm Hi Hs G (fun _ _ => eq_refl)).
Qed.

Lemma fold_add_weak_hc : forall V (intern : state V -> state V) o g (Hv : @vsound V o g)
    e size typ v m st cm,
  intern_ok intern -> wf_state st ->
  gamma_sm g st cm -> gamma_sm g (fold_left (add_base_hc intern o e size typ false v) m st) cm.
Proof.
  intros V intern o g Hv e size typ v m. induction m as [| bo tl IH]; simpl; intros st cm Hi Hs G; [exact G |].
  apply IH; [exact Hi | apply wf_add_base_hc; assumption | apply add_base_weak_hc; assumption].
Qed.

Lemma add_base_write_hc : forall V (intern : state V -> state V) o g (Hv : @vsound V o g)
    e size typ exact v st cm cm' b0 o0 os x,
  intern_ok intern -> wf_state st ->
  gamma_sm g st cm -> write_rel e b0 o0 size typ x cm cm' -> g v x -> offsets_mem o0 os ->
  gamma_sm g (add_base_hc intern o e size typ exact v st (b0, os)) cm'.
Proof.
  intros V intern o g Hv e size typ exact v st cm cm' b0 o0 os x Hi Hs G [Hoth Hprec] Gv Ho. unfold add_base_hc.
  destruct (covers_base e b0 os size typ) eqn:Cov.
  - apply (gamma_sm_store_canon_hc V intern o g b0 _ st cm cm' Hi Hs G Hoth).
    intros y C. rewrite (Hprec (covers_base_precise e b0 os o0 size typ Cov Ho)) in C.
    inversion C; subst. destruct exact; [exact Gv | apply (vs_join_l o g Hv); exact Gv].
  - exact (gamma_sm_remove_hc V intern g b0 st cm cm' Hi Hs G Hoth).
Qed.

Lemma exact_addr_single : forall m b os, exact_addr (AMap m) = true -> In (b, os) m ->
  exists o1, m = [(b, Some [o1])] /\ os = Some [o1].
Proof.
  intros m b os E I. destruct m as [| [b1 os1] tl]; [destruct I |].
  destruct tl as [| y tl]; [| destruct os1 as [[| ? [| ? ?]]|]; discriminate].
  destruct os1 as [l|]; [| discriminate]. destruct l as [| o1 [| y tl']]; try discriminate.
  destruct I as [I|[]]. inversion I; subst. exists o1. split; reflexivity.
Qed.

Theorem sm_add_hc_sound : forall V (intern : state V -> state V) o g (Hv : @vsound V o g)
    e l typ v st cm cm' b0 o0 x,
  intern_ok intern -> wf_state st ->
  gamma_sm g st cm -> loc_contains l b0 o0 -> g v x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' ->
  gamma_sm g (sm_add_hc intern o e l typ v st) cm'.
Proof.
  intros V intern o g Hv e [a size] typ v st cm cm' b0 o0 x Hi Hs G Hl Gv W.
  unfold sm_add_hc, loc_contains in *; simpl in *.
  destruct a as [| bs | m].
  - apply gamma_sm_top.
  - apply (gamma_sm_remove_bases_hc V intern g bs st cm cm' Hi Hs G).
    intros b' N. apply (proj1 W). intros E. subst. contradiction.
  - destruct Hl as [os [I Ho]].
    destruct (exact_addr (AMap m)) eqn:Ex.
    + destruct (exact_addr_single m b0 os Ex I) as [o1 [Em Eo]]. subst m. simpl.
      apply (add_base_write_hc V intern o g Hv e size typ true v st cm cm' b0 o0 (Some [o1]) x Hi Hs G W Gv).
      subst os. exact Ho.
    + destruct (in_split _ _ I) as [pre [post Em]]. subst m.
      rewrite fold_left_app. cbn [fold_left].
      assert (Hpre : wf_state (fold_left (add_base_hc intern o e size typ false v) pre st))
        by (apply wf_fold_add_base_hc; assumption).
      apply fold_add_weak_hc; [exact Hv | exact Hi | apply wf_add_base_hc; assumption |].
      apply (add_base_write_hc V intern o g Hv e size typ false v _ cm cm' b0 o0 os x);
        [exact Hi | exact Hpre | | exact W | exact Gv | exact Ho].
      apply fold_add_weak_hc; assumption.
Qed.

Theorem sm_add_sound : forall V o g (Hv : @vsound V o g) e l typ v st cm cm' b0 o0 x,
  wf_state st -> gamma_sm g st cm -> loc_contains l b0 o0 -> g v x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' -> gamma_sm g (sm_add o e l typ v st) cm'.
Proof. intros. eapply sm_add_hc_sound; [exact Hv | apply intern_ok_id | eauto..]. Qed.

Theorem sm_add_read_sound : forall V o g (Hv : @vsound V o g) e l typ v st cm b0 o0 x,
  wf_state st -> gamma_sm g st cm -> loc_contains l b0 o0 -> g v x ->
  read_rel e b0 o0 (sl_size l) typ x cm -> gamma_sm g (sm_add o e l typ v st) cm.
Proof.
  intros V o g Hv e l typ v st cm b0 o0 x Hs G Hl Gv R.
  apply (sm_add_sound V o g Hv e l typ v st cm cm b0 o0 x Hs G Hl Gv). split; [reflexivity | exact R].
Qed.

Lemma fold_find_keep : forall V o g (Hv : @vsound V o g) e size typ st x m a,
  g a x -> exists r, fold_left (find_base o e size typ st) m (Some a) = Some r /\ g r x.
Proof.
  intros V o g Hv e size typ st x m. induction m as [| [b os] tl IH]; simpl; intros a Ga.
  - exists a. split; [reflexivity | exact Ga].
  - destruct (covers_base e b os size typ); [apply IH; apply (vs_join_l o g Hv); exact Ga | apply IH; apply (vs_top o g Hv)].
Qed.

Theorem sm_find_loc_sound : forall V o g (Hv : @vsound V o g) e l typ st cm b0 o0 x,
  gamma_sm g st cm -> loc_contains l b0 o0 -> read_rel e b0 o0 (sl_size l) typ x cm ->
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
      destruct acc0 as [a0|]; eexists; split; try reflexivity; [apply (vs_join_r o g Hv); exact F | exact F].
    - eexists; split; [reflexivity | apply (vs_top o g Hv)]. }
  rewrite E1. destruct (fold_find_keep V o g Hv e size typ st x post a1 G1) as [r [Er Gr]].
  rewrite Er. exact Gr.
Qed.

Definition loc_bases (l : sloc) : list Z :=
  match sl_addr l with ATopAll => [] | ATopBases bs => bs | AMap m => map fst m end.

Lemma sm_remove_loc_hc_wf : forall V (intern : state V -> state V) l st s,
  intern_ok intern -> wf_state st -> sm_remove_loc_hc intern l st = Some s -> wf_state s.
Proof.
  intros V intern [a size] st s Hi Hs E. unfold sm_remove_loc_hc in E; simpl in E.
  destruct a; inversion E; subst; apply wf_remove_bases_hc; assumption.
Qed.

Lemma sm_remove_loc_hc_sound : forall V (intern : state V -> state V) (g : V -> Z -> Prop) l st s cm cm',
  intern_ok intern -> wf_state st -> sm_remove_loc_hc intern l st = Some s -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) -> gamma_sm g s cm'.
Proof.
  intros V intern g [a size] st s cm cm' Hi Hs E G H. unfold sm_remove_loc_hc, loc_bases in *; simpl in *.
  destruct a; inversion E; subst; apply (gamma_sm_remove_bases_hc V intern g _ st cm cm' Hi Hs G H).
Qed.

Theorem sm_remove_loc_sound : forall V (g : V -> Z -> Prop) l st s cm cm',
  wf_state st -> sm_remove_loc l st = Some s -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) -> gamma_sm g s cm'.
Proof. intros. eapply sm_remove_loc_hc_sound; [apply intern_ok_id | eauto..]. Qed.

Theorem sm_remove_loc_top_raises : forall V size (st : state V),
  sm_remove_loc (mk_sloc ATopAll size) st = None.
Proof. reflexivity. Qed.

Theorem sm_remove_loc_fixed_hc_wf : forall V (intern : state V -> state V) l st,
  intern_ok intern -> wf_state st -> wf_state (sm_remove_loc_fixed_hc intern l st).
Proof.
  intros V intern l st Hi Hs. unfold sm_remove_loc_fixed_hc.
  destruct (sm_remove_loc_hc intern l st) eqn:E; [eapply sm_remove_loc_hc_wf; eauto | apply sm_top_wf].
Qed.

Theorem sm_remove_loc_fixed_hc_sound : forall V (intern : state V -> state V) (g : V -> Z -> Prop)
    l st cm cm',
  intern_ok intern -> wf_state st -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) ->
  gamma_sm g (sm_remove_loc_fixed_hc intern l st) cm'.
Proof.
  intros V intern g l st cm cm' Hi Hs G H. unfold sm_remove_loc_fixed_hc.
  destruct (sm_remove_loc_hc intern l st) eqn:E; [exact (sm_remove_loc_hc_sound V intern g l st s cm cm' Hi Hs E G H) | apply gamma_sm_top].
Qed.

Theorem sm_remove_loc_fixed_sound : forall V (g : V -> Z -> Prop) l st cm cm',
  wf_state st -> gamma_sm g st cm -> (forall b, ~ In b (loc_bases l) -> cm' b = cm b) ->
  gamma_sm g (sm_remove_loc_fixed l st) cm'.
Proof. intros. eapply sm_remove_loc_fixed_hc_sound; [apply intern_ok_id | eauto..]. Qed.

Theorem sm_remove_variables_hc_wf : forall V (intern : state V -> state V) vars st,
  intern_ok intern -> wf_state st -> wf_state (sm_remove_variables_hc intern vars st).
Proof. intros. apply wf_remove_bases_hc; assumption. Qed.

Theorem sm_remove_variables_hc_sound : forall V (intern : state V -> state V) (g : V -> Z -> Prop)
    vars st cm cm',
  intern_ok intern -> wf_state st -> gamma_sm g st cm ->
  (forall b, ~ In b vars -> cm' b = cm b) -> gamma_sm g (sm_remove_variables_hc intern vars st) cm'.
Proof. intros. eapply gamma_sm_remove_bases_hc; eauto. Qed.

Theorem sm_remove_variables_sound : forall V (g : V -> Z -> Prop) vars st cm cm',
  wf_state st -> gamma_sm g st cm -> (forall b, ~ In b vars -> cm' b = cm b) ->
  gamma_sm g (sm_remove_variables vars st) cm'.
Proof. intros. eapply sm_remove_variables_hc_sound; [apply intern_ok_id | eauto..]. Qed.

(** Lattice: [join], [widen], [is_included], [narrow]. *)
Lemma sm_join_hc_spec : forall V intern fast_eq val_fast_eq (o : vops V) (s1 s2 : state V),
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 ->
  wf_state (sm_join_hc intern fast_eq val_fast_eq o s1 s2) /\
  forall b, pt_find b (sm_join_hc intern fast_eq val_fast_eq o s1 s2) =
    match pt_find b s1, pt_find b s2 with Some v1, Some v2 => join_decide_hc o b v1 v2 | _, _ => None end.
Proof.
  intros V intern fast_eq val_fast_eq o s1 s2 Hi Hfeq Hvfeq Hveq H1 H2.
  unfold sm_join_hc. apply pt_inter_hc_spec; try assumption.
  intros k v. unfold join_decide_hc. rewrite (proj2 (Hveq v v) eq_refl). reflexivity.
Qed.

Theorem sm_join_hc_wf : forall V intern fast_eq val_fast_eq (o : vops V) (s1 s2 : state V),
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 -> wf_state (sm_join_hc intern fast_eq val_fast_eq o s1 s2).
Proof. intros. eapply sm_join_hc_spec; eauto. Qed.

Theorem sm_join_hc_sound_l : forall V intern fast_eq val_fast_eq o g (Hv : @vsound V o g) s1 s2 cm,
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 -> gamma_sm g s1 cm ->
  gamma_sm g (sm_join_hc intern fast_eq val_fast_eq o s1 s2) cm.
Proof.
  intros V intern fast_eq val_fast_eq o g Hv s1 s2 cm Hi Hfeq Hvfeq Hveq H1 H2 G b r x F C.
  rewrite (proj2 (sm_join_hc_spec V intern fast_eq val_fast_eq o s1 s2 Hi Hfeq Hvfeq Hveq H1 H2) b) in F.
  destruct (pt_find b s1) as [v1|] eqn:F1; [| discriminate].
  destruct (pt_find b s2) as [v2|] eqn:F2; [| discriminate].
  unfold join_decide_hc in F. destruct (v_eqb o v1 v2) eqn:Eq.
  - inversion F; subst r. exact (G b v1 x F1 C).
  - destruct (v_eqb o (v_join o v1 v2) (v_top o)); [discriminate |].
    inversion F; subst r. apply (vs_join_l o g Hv). exact (G b v1 x F1 C).
Qed.

Theorem sm_join_hc_sound_r : forall V intern fast_eq val_fast_eq o g (Hv : @vsound V o g) s1 s2 cm,
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 -> gamma_sm g s2 cm ->
  gamma_sm g (sm_join_hc intern fast_eq val_fast_eq o s1 s2) cm.
Proof.
  intros V intern fast_eq val_fast_eq o g Hv s1 s2 cm Hi Hfeq Hvfeq Hveq H1 H2 G b r x F C.
  rewrite (proj2 (sm_join_hc_spec V intern fast_eq val_fast_eq o s1 s2 Hi Hfeq Hvfeq Hveq H1 H2) b) in F.
  destruct (pt_find b s1) as [v1|] eqn:F1; [| discriminate].
  destruct (pt_find b s2) as [v2|] eqn:F2; [| discriminate].
  unfold join_decide_hc in F. destruct (v_eqb o v1 v2) eqn:Eq.
  - apply Hveq in Eq. subst v2. inversion F; subst r. exact (G b v1 x F2 C).
  - destruct (v_eqb o (v_join o v1 v2) (v_top o)); [discriminate |].
    inversion F; subst r. apply (vs_join_r o g Hv). exact (G b v2 x F2 C).
Qed.

Theorem sm_widen_hc_wf : forall V intern fast_eq val_fast_eq (o : vops V) (s1 s2 : state V),
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 -> wf_state (sm_widen_hc intern fast_eq val_fast_eq o s1 s2).
Proof. exact sm_join_hc_wf. Qed.

Theorem sm_widen_hc_sound_l : forall V intern fast_eq val_fast_eq o g (Hv : @vsound V o g) s1 s2 cm,
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 -> gamma_sm g s1 cm ->
  gamma_sm g (sm_widen_hc intern fast_eq val_fast_eq o s1 s2) cm.
Proof. exact sm_join_hc_sound_l. Qed.

Theorem sm_widen_hc_sound_r : forall V intern fast_eq val_fast_eq o g (Hv : @vsound V o g) s1 s2 cm,
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 -> gamma_sm g s2 cm ->
  gamma_sm g (sm_widen_hc intern fast_eq val_fast_eq o s1 s2) cm.
Proof. exact sm_join_hc_sound_r. Qed.

Lemma find_join : forall V o (s1 s2 : state V) b r, wf_state s1 -> wf_state s2 ->
  pt_find b (sm_join o s1 s2) = Some r ->
  exists v1 v2, pt_find b s1 = Some v1 /\ pt_find b s2 = Some v2 /\ r = v_join o v1 v2.
Proof.
  intros V o s1 s2 b r H1 H2 F. unfold sm_join in F.
  set (dec := fun (_ : Z) v1 v2 => let r0 := v_join o v1 v2 in if v_eqb o r0 (v_top o) then None else Some r0) in *.
  assert (Hspec : wf_ptree (pt_generic_merge_hc (fun x => x) (fun _ _ => None) (fun _ => Empty) (fun _ => Empty) dec s1 s2) /\
                  forall k, pt_find k (pt_generic_merge_hc (fun x => x) (fun _ _ => None) (fun _ => Empty) (fun _ => Empty) dec s1 s2) =
                            merge_spec (fun _ _ => None) (fun _ _ => None) dec k (pt_find k s1) (pt_find k s2)).
  { apply pt_generic_merge_hc_spec; try assumption; try auto; try discriminate.
    - intros t _. split; [constructor |]. intro k. destruct (pt_find k t); reflexivity.
    - intros t _. split; [constructor |]. intro k. destruct (pt_find k t); reflexivity. }
  rewrite (proj2 Hspec b) in F. unfold merge_spec, dec in F.
  destruct (pt_find b s1) as [v1|], (pt_find b s2) as [v2|]; try discriminate.
  destruct (v_eqb o (v_join o v1 v2) (v_top o)); [discriminate |].
  inversion F; subst. exists v1, v2. auto.
Qed.

Theorem sm_join_sound_l : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  wf_state s1 -> wf_state s2 -> gamma_sm g s1 cm -> gamma_sm g (sm_join o s1 s2) cm.
Proof.
  intros V o g Hv s1 s2 cm H1 H2 G b r x F C.
  destruct (find_join V o s1 s2 b r H1 H2 F) as [v1 [v2 [A [_ E]]]].
  subst. apply (vs_join_l o g Hv). exact (G b v1 x A C).
Qed.

Theorem sm_join_sound_r : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  wf_state s1 -> wf_state s2 -> gamma_sm g s2 cm -> gamma_sm g (sm_join o s1 s2) cm.
Proof.
  intros V o g Hv s1 s2 cm H1 H2 G b r x F C.
  destruct (find_join V o s1 s2 b r H1 H2 F) as [v1 [v2 [_ [B E]]]].
  subst. apply (vs_join_r o g Hv). exact (G b v2 x B C).
Qed.

Theorem sm_widen_sound_l : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  wf_state s1 -> wf_state s2 -> gamma_sm g s1 cm -> gamma_sm g (sm_widen o s1 s2) cm.
Proof. intros. apply sm_join_sound_l; assumption. Qed.

Theorem sm_widen_sound_r : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  wf_state s1 -> wf_state s2 -> gamma_sm g s2 cm -> gamma_sm g (sm_widen o s1 s2) cm.
Proof. intros. apply sm_join_sound_r; assumption. Qed.

Theorem sm_is_included_hc_sound : forall V fast_eq val_fast_eq o g (Hv : @vsound V o g) s1 s2 cm,
  feq_ok fast_eq -> vfeq_ok val_fast_eq -> (forall v, v_is_included o v v = true) ->
  wf_state s1 -> wf_state s2 ->
  sm_is_included_hc fast_eq val_fast_eq o s1 s2 = true -> gamma_sm g s1 cm -> gamma_sm g s2 cm.
Proof.
  intros V fast_eq val_fast_eq o g Hv s1 s2 cm Hfeq Hvfeq Hrefl H1 H2 H G b v2 x F C.
  unfold sm_is_included_hc in H.
  rewrite (pt_is_included_iff fast_eq val_fast_eq (fun u2 u1 => v_is_included o u1 u2)
             Hfeq Hvfeq Hrefl s2 s1 H2 H1) in H.
  destruct (H b v2 F) as [v1 [F1 Hinc]]. exact (vs_is_included o g Hv v1 v2 Hinc x (G b v1 x F1 C)).
Qed.

Theorem sm_is_included_sound : forall V o g (Hv : @vsound V o g) s1 s2 cm,
  wf_state s1 -> wf_state s2 ->
  sm_is_included o s1 s2 = true -> gamma_sm g s1 cm -> gamma_sm g s2 cm.
Proof.
  intros V o g Hv s1 s2 cm H1 H2 H G b v2 x F C.
  unfold sm_is_included, sm_is_included_hc, pt_is_included in H.
  rewrite (pt_binary_predicate_spec Pred_Universal
             (decide_fast_inclusion (fun _ _ => false))
             (fun _ v2' v1' => v_is_included o v1' v2')
             pt_is_empty (fun _ => true) (fun _ _ => false) (fun _ _ => true)) in H; try assumption.
  - simpl in H. specialize (H b). rewrite F in H.
    destruct (pt_find b s1) as [v1|] eqn:F1; [| discriminate].
    exact (vs_is_included o g Hv v1 v2 H x (G b v1 x F1 C)).
  - intros t Hwt. rewrite (pt_is_empty_iff t Hwt).
    split; [intros Hnil k a Ea; rewrite Hnil in Ea; discriminate
          | intros Hk k; destruct (pt_find k t) as [a|] eqn:Ea; [specialize (Hk k a Ea); discriminate | reflexivity]].
  - intros t _. split; auto.
  - intros a b' _ _. unfold decide_fast_inclusion. split; [destruct a; [intros _ k; unfold pt_find; simpl; destruct (pt_find_aux k (encode_key k) b'); trivial | discriminate | discriminate] | destruct a; discriminate].
Qed.

Theorem sm_is_included_top : forall V o (s : state V), sm_is_included o s sm_top = true.
Proof. intros V o [| |]; reflexivity. Qed.

Lemma sm_narrow_compat_hc_iff : forall V fast_eq val_fast_eq (o : vops V) (s1 s2 : state V),
  feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o -> wf_state s1 -> wf_state s2 ->
  sm_narrow_compat_hc fast_eq val_fast_eq o s1 s2 = true <->
  forall b v1 v2, pt_find b s1 = Some v1 -> pt_find b s2 = Some v2 ->
    v1 = v2 \/ exists w, v_narrow o v1 v2 = Some w.
Proof.
  intros V fast_eq val_fast_eq o s1 s2 Hfeq Hvfeq Hveq H1 H2. unfold sm_narrow_compat_hc.
  rewrite (pt_binary_predicate_spec Pred_Universal
             (fun a b => if fast_eq a b then FD_True else FD_Unknown)
             (fun _ v1 v2 =>
                if val_fast_eq v1 v2 then true
                else if v_eqb o v1 v2 then true
                else match v_narrow o v1 v2 with Some _ => true | None => false end)
             (fun _ => true) (fun _ => true) (fun _ _ => true) (fun _ _ => true)); try assumption.
  - simpl. split.
    + intros Hall b v1 v2 F1 F2. specialize (Hall b). rewrite F1, F2 in Hall.
      destruct (val_fast_eq v1 v2) eqn:Ev; [left; apply Hvfeq; exact Ev |].
      destruct (v_eqb o v1 v2) eqn:Eq; [left; apply Hveq; exact Eq |].
      destruct (v_narrow o v1 v2) as [w|]; [right; exists w; reflexivity | discriminate].
    + intros H b. destruct (pt_find b s1) as [v1|] eqn:F1; destruct (pt_find b s2) as [v2|] eqn:F2; try trivial.
      destruct (val_fast_eq v1 v2); [reflexivity |].
      destruct (H b v1 v2 F1 F2) as [Eq|[w Ew]].
      * subst v2. rewrite (proj2 (Hveq v1 v1) eq_refl). reflexivity.
      * destruct (v_eqb o v1 v2); [reflexivity | rewrite Ew; reflexivity].
  - intros t _. split; auto.
  - intros t _. split; auto.
  - intros a b _ _. split.
    + destruct (fast_eq a b) eqn:E; [| discriminate].
      intros _ k. rewrite (Hfeq a b E k). destruct (pt_find k b) as [v|]; [| trivial].
      destruct (val_fast_eq v v); [reflexivity | rewrite (proj2 (Hveq v v) eq_refl); reflexivity].
    + destruct (fast_eq a b); discriminate.
Qed.

Theorem sm_narrow_hc_wf : forall V intern fast_eq val_fast_eq (o : vops V) (s1 s2 r : state V),
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  wf_state s1 -> wf_state s2 -> sm_narrow_hc intern fast_eq val_fast_eq o s1 s2 = Some r -> wf_state r.
Proof.
  intros V intern fast_eq val_fast_eq o s1 s2 r Hi Hfeq Hvfeq Hveq H1 H2 E.
  unfold sm_narrow_hc in E. destruct (sm_narrow_compat_hc fast_eq val_fast_eq o s1 s2); [| discriminate].
  inversion E; subst r.
  apply (proj1 (pt_join_hc_spec intern fast_eq val_fast_eq (narrow_decide_hc o) Hi Hfeq Hvfeq
                  (fun _ v => ltac:(unfold narrow_decide_hc; rewrite (proj2 (Hveq v v) eq_refl); reflexivity))
                  s1 s2 H1 H2)).
Qed.

Theorem sm_narrow_hc_sound : forall V intern fast_eq val_fast_eq o g (Hv : @vsound V o g) s1 s2 r cm,
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> veqb_ok o ->
  (forall a b c x, v_narrow o a b = Some c -> g a x -> g b x -> g c x) ->
  wf_state s1 -> wf_state s2 -> sm_narrow_hc intern fast_eq val_fast_eq o s1 s2 = Some r ->
  gamma_sm g s1 cm -> gamma_sm g s2 cm -> gamma_sm g r cm.
Proof.
  intros V intern fast_eq val_fast_eq o g Hv s1 s2 r cm Hi Hfeq Hvfeq Hveq Hn H1 H2 E G1 G2 b w x F C.
  unfold sm_narrow_hc in E. destruct (sm_narrow_compat_hc fast_eq val_fast_eq o s1 s2) eqn:Hc; [| discriminate].
  inversion E; subst r.
  rewrite (proj2 (pt_join_hc_spec intern fast_eq val_fast_eq (narrow_decide_hc o) Hi Hfeq Hvfeq
                    (fun _ v => ltac:(unfold narrow_decide_hc; rewrite (proj2 (Hveq v v) eq_refl); reflexivity))
                    s1 s2 H1 H2) b) in F.
  destruct (pt_find b s1) as [v1|] eqn:F1; destruct (pt_find b s2) as [v2|] eqn:F2; try discriminate.
  - inversion F; subst w. unfold narrow_decide_hc.
    destruct (v_eqb o v1 v2) eqn:Eq; [exact (G1 b v1 x F1 C) |].
    destruct (proj1 (sm_narrow_compat_hc_iff V fast_eq val_fast_eq o s1 s2 Hfeq Hvfeq Hveq H1 H2) Hc b v1 v2 F1 F2)
      as [Heq | [w' Ew]].
    + subst v2. rewrite (proj2 (Hveq v1 v1) eq_refl) in Eq. discriminate.
    + rewrite Ew. exact (Hn v1 v2 w' x Ew (G1 b v1 x F1 C) (G2 b v2 x F2 C)).
  - inversion F; subst w. exact (G1 b v1 x F1 C).
  - inversion F; subst w. exact (G2 b v2 x F2 C).
Qed.

Theorem sm_narrow_sound : forall V o g (Hv : @vsound V o g) s1 s2 r cm,
  (forall a b c x, v_narrow o a b = Some c -> g a x -> g b x -> g c x) ->
  wf_state s1 -> wf_state s2 ->
  sm_narrow o s1 s2 = Some r -> gamma_sm g s1 cm -> gamma_sm g s2 cm -> gamma_sm g r cm.
Proof.
  intros V o g Hv s1 s2 r cm Hn H1 H2 E G1 G2 b w x F C.
  unfold sm_narrow in E. destruct (sm_narrow_compat_plain o s1 s2) eqn:Hc; [| discriminate].
  inversion E; subst r.
  assert (Hcomp : forall k v1 v2, pt_find k s1 = Some v1 -> pt_find k s2 = Some v2 ->
                    exists w', v_narrow o v1 v2 = Some w').
  { unfold sm_narrow_compat_plain in Hc.
    rewrite (pt_binary_predicate_spec Pred_Universal (fun _ _ => FD_Unknown)
               (fun _ v1 v2 => match v_narrow o v1 v2 with Some _ => true | None => false end)
               (fun _ => true) (fun _ => true) (fun _ _ => true) (fun _ _ => true)) in Hc; try assumption.
    - intros k v1 v2 F1 F2. simpl in Hc. specialize (Hc k). rewrite F1, F2 in Hc.
      destruct (v_narrow o v1 v2) as [w'|]; [exists w'; reflexivity | discriminate].
    - intros t _. split; auto.
    - intros t _. split; auto.
    - intros a b' _ _. split; discriminate. }
  pose proof (proj2 (pt_merge_hc_spec (fun t => t) (fun _ _ => false) false
                       (fun _ v1 v2 => match v_narrow o v1 v2 with Some w0 => Some w0 | None => Some v1 end)
                       HEA_Neutral HEA_Neutral (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                       (fun H => ltac:(discriminate)) s1 s2 H1 H2) b) as Hm.
  change (pt_merge_hc (fun t => t) _ _ _ _ _ _ _) with
         (pt_merge (fun _ _ => false) false
            (fun _ v1 v2 => match v_narrow o v1 v2 with Some w0 => Some w0 | None => Some v1 end)
            HEA_Neutral HEA_Neutral s1 s2) in Hm.
  rewrite Hm in F. unfold merge_spec, hea_spec in F.
  destruct (pt_find b s1) as [v1|] eqn:F1; destruct (pt_find b s2) as [v2|] eqn:F2; try discriminate.
  - destruct (Hcomp b v1 v2 F1 F2) as [w' Ew]. rewrite Ew in F. inversion F; subst w'.
    exact (Hn v1 v2 w x Ew (G1 b v1 x F1 C) (G2 b v2 x F2 C)).
  - inversion F; subst w. exact (G1 b v1 x F1 C).
  - inversion F; subst w. exact (G2 b v2 x F2 C).
Qed.

(** ========================================================================= *)
(** Section 6: Recursion, calls and Mem_exec (shape combinators)              *)
(** ========================================================================= *)

Definition subst : Type := list (Z * Z).
Definition subst_key (sub : subst) (k : Z) : Z := match sm_find k sub with Some c => c | None => k end.
Definition in_dom (k : Z) (sub : subst) : bool := existsb (fun p => fst p =? k) sub.

Definition replace_key_hc {V : Type} (intern : state V -> state V) (sub : subst) (st : state V)
    : option (state V) :=
  let l := pt_to_list st in
  let collision := existsb (fun kv =>
      match sm_find (fst kv) sub with
      | Some c => match pt_find c st with Some _ => negb (in_dom c sub) | None => false end
      | None => false
      end) l in
  if collision then None else Some (add_renamed_hc intern (subst_key sub) l sm_top).

Definition replace_key {V : Type} (sub : subst) (st : state V) : option (state V) :=
  replace_key_hc (fun x => x) sub st.
Definition revert_subst (sub : subst) : subst := map (fun p => (snd p, fst p)) sub.

Definition sm_start_recursive_call_hc {V : Type} (intern : state V -> state V)
    (withdrawal : list Z) (sub : subst) (st : state V) : option (state V) :=
  replace_key_hc intern sub (remove_bases_hc intern withdrawal st).
Definition sm_start_recursive_call {V : Type} (withdrawal : list Z) (sub : subst) (st : state V)
    : option (state V) := sm_start_recursive_call_hc (fun x => x) withdrawal sub st.

Definition sm_filter_shape_hc {V : Type} (intern : state V -> state V)
    (shape : pset) (st : state V) : state V := pt_inter_with_shape_hc intern shape st.
Definition sm_inter_with_shape {V : Type} (bases : list Z) (st : state V) : state V :=
  sm_filter_shape_hc (fun x => x) (ps_of_list bases) st.

Definition sm_disjoint_union_hc {V : Type} (intern : state V -> state V)
    (fast_eq : state V -> state V -> bool) (s1 s2 : state V) : option (state V) :=
  if pt_intersects fast_eq s1 s2 then None
  else Some (pt_merge_hc intern fast_eq true (fun _ _ v2 => Some v2) HEA_Neutral HEA_Neutral s1 s2).
Definition sm_disjoint_union {V : Type} (s1 s2 : state V) : option (state V) :=
  sm_disjoint_union_hc (fun x => x) (fun _ _ => false) s1 s2.

Definition sm_finalize_recursive_call_shape_hc {V : Type} (intern : state V -> state V)
    (fast_eq : state V -> state V -> bool) (withdrawal : pset) (sub : subst)
    (pre post : state V) : option (state V) :=
  match sm_disjoint_union_hc intern fast_eq post (sm_filter_shape_hc intern withdrawal pre) with
  | None => None
  | Some s => replace_key_hc intern (revert_subst sub) s
  end.

Definition sm_finalize_recursive_call {V : Type} (withdrawal : list Z) (sub : subst)
    (pre post : state V) : option (state V) :=
  sm_finalize_recursive_call_shape_hc (fun x => x) (fun _ _ => false)
    (ps_of_list withdrawal) sub pre post.

Definition sm_overwrite_shape_hc {V : Type} (intern : state V -> state V)
    (fast_eq : state V -> state V -> bool) (shape : pset) (on by_ : state V) : state V :=
  let kept := pt_diff_with_shape_hc intern shape on in
  pt_merge_hc intern fast_eq true (fun _ _ v2 => Some v2) HEA_Neutral HEA_Neutral kept by_.

Definition sm_reuse_shape_hc {V : Type} (intern : state V -> state V)
    (fast_eq : state V -> state V -> bool) (shape : pset)
    (current_input previous_output : state V) : state V :=
  sm_overwrite_shape_hc intern fast_eq shape current_input previous_output.

Definition sm_overwrite {V : Type} (bases : list Z) (on by_ : state V) : state V :=
  sm_overwrite_shape_hc (fun x => x) (fun _ _ => false) (ps_of_list bases) on by_.
Definition sm_reuse {V : Type} (bases : list Z) (current_input previous_output : state V) : state V :=
  sm_overwrite bases current_input previous_output.

Definition wf_subst (sub : subst) : Prop :=
  NoDup (map fst sub) /\ NoDup (map snd sub) /\
  (forall a b, In a (map fst sub) -> In b (map snd sub) -> a <> b).

Lemma find_rename_hc : forall V (intern : state V -> state V) (r : Z -> Z) (st : state V) b w,
  intern_ok intern -> wf_state st ->
  pt_find b (add_renamed_hc intern r (pt_to_list st) sm_top) = Some w ->
  exists k, r k = b /\ pt_find k st = Some w.
Proof.
  intros V intern r st b w Hi Hs F.
  destruct (find_add_renamed_hc V intern r (pt_to_list st) sm_top b w Hi wf_pt_empty F) as [[k [E I]]|F'].
  - exists k. split; [exact E | apply (pt_to_list_In_iff st Hs); exact I].
  - unfold sm_top in F'. rewrite pt_find_empty in F'. discriminate.
Qed.

Lemma replace_key_hc_ok : forall V (intern : state V -> state V) (sub : subst) (st : state V),
  wf_state st -> (forall c, In c (map snd sub) -> pt_find c st = None) ->
  replace_key_hc intern sub st = Some (add_renamed_hc intern (subst_key sub) (pt_to_list st) sm_top).
Proof.
  intros V intern sub st Hs H. unfold replace_key_hc. cbv zeta.
  match goal with |- context [existsb ?f (pt_to_list st)] => destruct (existsb f (pt_to_list st)) eqn:T end;
    [| reflexivity].
  exfalso. apply existsb_exists in T as [[k v] [I T]]. cbn [fst snd] in T.
  destruct (sm_find k sub) as [c|] eqn:F; [| discriminate].
  destruct (pt_find c st) as [w|] eqn:F2; [| discriminate].
  rewrite (H c) in F2; [discriminate |].
  apply in_map_iff; exists (k, c); split; [reflexivity | apply sm_find_in; exact F].
Qed.

Lemma origin_has_copy : forall (sub : subst) k, In k (map fst sub) -> exists c, sm_find k sub = Some c.
Proof.
  intros sub k Ik. induction sub as [| [a b] tl IH]; simpl in *; [destruct Ik |].
  destruct (Z.eqb_spec a k); [eexists; reflexivity | destruct Ik as [Ik|Ik]; [congruence | apply IH; exact Ik]].
Qed.

Theorem sm_start_recursive_call_hc_wf : forall V (intern : state V -> state V)
    withdrawal sub st s,
  intern_ok intern -> wf_state st -> sm_start_recursive_call_hc intern withdrawal sub st = Some s -> wf_state s.
Proof.
  intros V intern withdrawal sub st s Hi Hs E. unfold sm_start_recursive_call_hc, replace_key_hc in E.
  cbv zeta in E. destruct (existsb _ _); [discriminate |].
  inversion E; subst s. apply wf_add_renamed_hc; [exact Hi | apply sm_top_wf].
Qed.

Theorem sm_start_recursive_call_hc_sound : forall V (intern : state V -> state V)
    (g : V -> Z -> Prop) withdrawal sub st cm cm',
  intern_ok intern -> wf_state st -> wf_subst sub -> gamma_sm g st cm ->
  (forall c, In c (map snd sub) -> pt_find c st = None) ->
  (forall o c, In (o, c) sub -> cm' c = cm o) ->
  (forall b, ~ In b (map fst sub) -> ~ In b (map snd sub) -> ~ In b withdrawal -> cm' b = cm b) ->
  exists s, sm_start_recursive_call_hc intern withdrawal sub st = Some s /\ gamma_sm g s cm'.
Proof.
  intros V intern g withdrawal sub st cm cm' Hi Hs [N1 [N2 Dj]] G Hc Hsub Hoth.
  unfold sm_start_recursive_call_hc.
  assert (Hrem : wf_state (remove_bases_hc intern withdrawal st)) by (apply wf_remove_bases_hc; assumption).
  rewrite replace_key_hc_ok; [| exact Hrem |].
  2:{ intros c I. destruct (pt_find c (remove_bases_hc intern withdrawal st)) as [v|] eqn:F; [| reflexivity].
      apply (find_remove_bases_hc V intern withdrawal c v st Hi Hs) in F as [F _].
      rewrite (Hc c I) in F. discriminate. }
  eexists; split; [reflexivity |].
  intros b w x F C.
  apply (find_rename_hc V intern _ _ b w Hi Hrem) in F as [k [Ek F]].
  apply (find_remove_bases_hc V intern withdrawal k w st Hi Hs) in F as [F Nw].
  unfold subst_key in Ek. destruct (sm_find k sub) as [c|] eqn:Fs.
  - subst b. rewrite (Hsub k c (sm_find_in Z k c sub Fs)) in C. exact (G k w x F C).
  - subst b. rewrite Hoth in C; [exact (G k w x F C) | | | exact Nw].
    + intros Ik. destruct (origin_has_copy sub k Ik) as [c0 F0]. congruence.
    + intros Ik. rewrite (Hc k Ik) in F. discriminate.
Qed.

Theorem sm_start_recursive_call_sound : forall V (g : V -> Z -> Prop) withdrawal sub st cm cm',
  wf_state st -> wf_subst sub -> gamma_sm g st cm ->
  (forall c, In c (map snd sub) -> pt_find c st = None) ->
  (forall o c, In (o, c) sub -> cm' c = cm o) ->
  (forall b, ~ In b (map fst sub) -> ~ In b (map snd sub) -> ~ In b withdrawal -> cm' b = cm b) ->
  exists s, sm_start_recursive_call withdrawal sub st = Some s /\ gamma_sm g s cm'.
Proof. intros. eapply sm_start_recursive_call_hc_sound; [apply intern_ok_id | eauto..]. Qed.

Lemma revert_subst_find : forall sub c o, wf_subst sub -> sm_find c (revert_subst sub) = Some o -> In (o, c) sub.
Proof.
  intros sub c o _ F. apply sm_find_in in F. unfold revert_subst in F.
  apply in_map_iff in F as [[a b] [E I]]. simpl in E. inversion E; subst. exact I.
Qed.
Lemma revert_subst_snd : forall sub, map snd (revert_subst sub) = map fst sub.
Proof. intros sub. unfold revert_subst. rewrite map_map. reflexivity. Qed.
Lemma revert_subst_fst : forall sub, map fst (revert_subst sub) = map snd sub.
Proof. intros sub. unfold revert_subst. rewrite map_map. reflexivity. Qed.

Lemma sm_filter_shape_hc_spec : forall V (intern : state V -> state V) shape (st : state V),
  intern_ok intern -> wf_pset shape -> wf_state st ->
  wf_state (sm_filter_shape_hc intern shape st) /\
  forall b, pt_find b (sm_filter_shape_hc intern shape st) = if ps_mem b shape then pt_find b st else None.
Proof.
  intros V intern shape st Hi Hsh Hst. unfold sm_filter_shape_hc, pt_inter_with_shape_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern (fun _ _ => None) (fun _ => Empty) (fun _ => Empty) (fun _ _ v => Some v) shape st) /\
                 forall k, pt_find k (pt_generic_merge_hc intern (fun _ _ => None) (fun _ => Empty) (fun _ => Empty) (fun _ _ v => Some v) shape st) =
                           merge_spec (fun _ _ => None) (fun _ _ => None) (fun _ _ v => Some v) k (pt_find k shape) (pt_find k st)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hw Hf]. split; [exact Hw |].
  intro b. rewrite Hf. unfold merge_spec, ps_mem, pt_mem. destruct (pt_find b shape), (pt_find b st); reflexivity.
Qed.

Theorem sm_filter_shape_hc_wf : forall V (intern : state V -> state V) shape (st : state V),
  intern_ok intern -> wf_pset shape -> wf_state st -> wf_state (sm_filter_shape_hc intern shape st).
Proof. intros. eapply sm_filter_shape_hc_spec; eauto. Qed.

Theorem sm_filter_shape_hc_sound : forall V (intern : state V -> state V) (g : V -> Z -> Prop)
    shape st cm,
  intern_ok intern -> wf_pset shape -> wf_state st ->
  gamma_sm g st cm -> gamma_sm g (sm_filter_shape_hc intern shape st) cm.
Proof.
  intros V intern g shape st cm Hi Hsh Hst G b v x F C.
  rewrite (proj2 (sm_filter_shape_hc_spec V intern shape st Hi Hsh Hst) b) in F.
  destruct (ps_mem b shape); [exact (G b v x F C) | discriminate].
Qed.

Lemma sm_diff_shape_hc_spec : forall V (intern : state V -> state V) shape (st : state V),
  intern_ok intern -> wf_pset shape -> wf_state st ->
  wf_state (pt_diff_with_shape_hc intern shape st) /\
  forall b, pt_find b (pt_diff_with_shape_hc intern shape st) = if ps_mem b shape then None else pt_find b st.
Proof.
  intros V intern shape st Hi Hsh Hst. unfold pt_diff_with_shape_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern (fun _ _ => None) (fun _ => Empty) (fun x => x) (fun _ _ _ => None) shape st) /\
                 forall k, pt_find k (pt_generic_merge_hc intern (fun _ _ => None) (fun _ => Empty) (fun x => x) (fun _ _ _ => None) shape st) =
                           merge_spec (fun _ _ => None) (fun _ v => Some v) (fun _ _ _ => None) k (pt_find k shape) (pt_find k st)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x Hx. split; [exact Hx |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hw Hf]. split; [exact Hw |].
  intro b. rewrite Hf. unfold merge_spec, ps_mem, pt_mem. destruct (pt_find b shape), (pt_find b st); reflexivity.
Qed.

Theorem sm_finalize_recursive_call_shape_hc_wf : forall V intern fast_eq withdrawal sub (pre post s : state V),
  intern_ok intern ->
  sm_finalize_recursive_call_shape_hc intern fast_eq withdrawal sub pre post = Some s -> wf_state s.
Proof.
  intros V intern fast_eq withdrawal sub pre post s Hi E.
  unfold sm_finalize_recursive_call_shape_hc in E.
  destruct (sm_disjoint_union_hc intern fast_eq post (sm_filter_shape_hc intern withdrawal pre)) as [u|]; [| discriminate].
  unfold replace_key_hc in E. cbv zeta in E. destruct (existsb _ _); [discriminate |].
  inversion E; subst s. apply wf_add_renamed_hc; [exact Hi | apply sm_top_wf].
Qed.

Theorem sm_finalize_recursive_call_shape_hc_sound : forall V intern fast_eq (g : V -> Z -> Prop)
    withdrawal sub (pre post : state V) cmp cmq cmF,
  intern_ok intern -> feq_ok fast_eq -> wf_pset withdrawal -> wf_state pre -> wf_state post -> wf_subst sub ->
  (forall a b, ps_mem a withdrawal = true -> In b (map fst sub) \/ In b (map snd sub) -> a <> b) ->
  gamma_sm g pre cmp -> gamma_sm g post cmq ->
  (forall b, ps_mem b withdrawal = true \/ In b (map fst sub) -> pt_find b post = None) ->
  (forall o c, In (o, c) sub -> cmF o = cmq c) ->
  (forall w, ps_mem w withdrawal = true -> cmF w = cmp w) ->
  (forall b, ~ In b (map fst sub) -> ~ In b (map snd sub) -> ps_mem b withdrawal = false -> cmF b = cmq b) ->
  exists s, sm_finalize_recursive_call_shape_hc intern fast_eq withdrawal sub pre post = Some s /\ gamma_sm g s cmF.
Proof.
  intros V intern fast_eq g withdrawal sub pre post cmp cmq cmF Hi Hfeq Hw Hpre Hpost [N1 [N2 Dj]] DjW Gp Gq Hpost0 Hsub Hwm Hoth.
  unfold sm_finalize_recursive_call_shape_hc, sm_disjoint_union_hc.
  destruct (sm_filter_shape_hc_spec V intern withdrawal pre Hi Hw Hpre) as [Hw_inter Hf_inter].
  set (inter := sm_filter_shape_hc intern withdrawal pre) in *.
  destruct (pt_intersects fast_eq post inter) eqn:Hint.
  { exfalso. apply (pt_intersects_iff fast_eq Hfeq post inter Hpost Hw_inter) in Hint as [b [v1 [v2 [Fp Fi]]]].
    rewrite Hf_inter in Fi. destruct (ps_mem b withdrawal) eqn:Eb; [| discriminate].
    rewrite (Hpost0 b (or_introl Eb)) in Fp. discriminate. }
  destruct (pt_merge_hc_spec intern fast_eq true (fun _ _ v2 => Some v2)
              HEA_Neutral HEA_Neutral Hi Hfeq (fun _ _ _ => eq_refl) post inter Hpost Hw_inter) as [Hw_s Hf_s].
  set (s := pt_merge_hc intern fast_eq true (fun _ _ v2 => Some v2) HEA_Neutral HEA_Neutral post inter) in *.
  assert (Hs : forall b w, pt_find b s = Some w -> pt_find b inter = Some w \/ pt_find b post = Some w).
  { intros b w F. rewrite Hf_s in F. unfold merge_spec, hea_spec in F.
    destruct (pt_find b post) as [vp|] eqn:Fp, (pt_find b inter) as [vi|] eqn:Fi; try discriminate; inversion F; subst; auto. }
  rewrite replace_key_hc_ok; [| exact Hw_s |].
  2:{ intros c I. rewrite revert_subst_snd in I. destruct (pt_find c s) as [w|] eqn:F; [| reflexivity].
      destruct (Hs c w F) as [Fi|Fp].
      - rewrite Hf_inter in Fi. destruct (ps_mem c withdrawal) eqn:Ew; [| discriminate].
        exfalso. exact (DjW c c Ew (or_introl I) eq_refl).
      - rewrite (Hpost0 c (or_intror I)) in Fp. discriminate. }
  eexists; split; [reflexivity |]. intros b w x F C.
  apply (find_rename_hc V intern _ _ b w Hi Hw_s) in F as [k [Ek F]].
  unfold subst_key in Ek. destruct (sm_find k (revert_subst sub)) as [o|] eqn:Fr.
  - subst b. pose proof (revert_subst_find sub k o (conj N1 (conj N2 Dj)) Fr) as Ik.
    rewrite (Hsub o k Ik) in C. destruct (Hs k w F) as [Fi|Fp].
    + rewrite Hf_inter in Fi. destruct (ps_mem k withdrawal) eqn:Ew; [| discriminate].
      exfalso. apply (DjW k k Ew); [right; apply in_map_iff; exists (o, k); split; [reflexivity | exact Ik] | reflexivity].
    + exact (Gq k w x Fp C).
  - subst b. assert (~ In k (map snd sub)) as Nk.
    { intros Ik. rewrite <- revert_subst_fst in Ik. destruct (origin_has_copy (revert_subst sub) k Ik) as [c0 F0]. congruence. }
    destruct (Hs k w F) as [Fi|Fp].
    + rewrite Hf_inter in Fi. destruct (ps_mem k withdrawal) eqn:Ew; [| discriminate].
      rewrite (Hwm k Ew) in C. exact (Gp k w x Fi C).
    + assert (~ In k (map fst sub)) as Nf by (intros If; rewrite (Hpost0 k (or_intror If)) in Fp; discriminate).
      assert (Nw : ps_mem k withdrawal = false) by (destruct (ps_mem k withdrawal) eqn:Ew; [rewrite (Hpost0 k (or_introl Ew)) in Fp; discriminate | reflexivity]).
      rewrite (Hoth k Nf Nk Nw) in C. exact (Gq k w x Fp C).
Qed.

Theorem sm_finalize_recursive_call_sound : forall V (g : V -> Z -> Prop) withdrawal sub pre post cmp cmq cmF,
  wf_state pre -> wf_state post -> wf_subst sub ->
  (forall a b, In a withdrawal -> In b (map fst sub) \/ In b (map snd sub) -> a <> b) ->
  gamma_sm g pre cmp -> gamma_sm g post cmq ->
  (forall b, In b withdrawal \/ In b (map fst sub) -> pt_find b post = None) ->
  (forall o c, In (o, c) sub -> cmF o = cmq c) ->
  (forall w, In w withdrawal -> cmF w = cmp w) ->
  (forall b, ~ In b (map fst sub) -> ~ In b (map snd sub) -> ~ In b withdrawal -> cmF b = cmq b) ->
  exists s, sm_finalize_recursive_call withdrawal sub pre post = Some s /\ gamma_sm g s cmF.
Proof.
  intros V g withdrawal sub pre post cmp cmq cmF Hpre Hpost Wf DjW Gp Gq Hpost0 Hsub Hw Hoth.
  apply (sm_finalize_recursive_call_shape_hc_sound V (fun x => x) (fun _ _ => false) g
           (ps_of_list withdrawal) sub pre post cmp cmq cmF (fun _ => eq_refl)
           (fun _ _ H => ltac:(discriminate)) (wf_ps_of_list withdrawal) Hpre Hpost Wf); try assumption.
  - intros a b Ha Hb. apply DjW; [apply ps_find_of_list, ps_mem_find_iff; exact Ha | exact Hb].
  - intros b [Hb|Hb]; apply Hpost0; [left; apply ps_find_of_list, ps_mem_find_iff; exact Hb | right; exact Hb].
  - intros w Hw'. apply Hw, ps_find_of_list, ps_mem_find_iff. exact Hw'.
  - intros b H1 H2 H3. apply Hoth; [exact H1 | exact H2 | intro Hin; apply ps_find_of_list, ps_mem_find_iff in Hin; congruence].
Qed.

Theorem sm_finalize_recursive_collision_aborts : forall V withdrawal sub (pre post : state V) w v v',
  wf_state pre -> wf_state post ->
  In w withdrawal -> pt_find w pre = Some v -> pt_find w post = Some v' ->
  sm_finalize_recursive_call withdrawal sub pre post = None.
Proof.
  intros V withdrawal sub pre post w v v' Hpre Hpost Iw Fp F.
  unfold sm_finalize_recursive_call, sm_finalize_recursive_call_shape_hc, sm_disjoint_union_hc.
  destruct (sm_filter_shape_hc_spec V (fun x => x) (ps_of_list withdrawal) pre
              (fun _ => eq_refl) (wf_ps_of_list withdrawal) Hpre) as [Hw_i Hf_i].
  assert (Hint : pt_intersects (fun _ _ : state V => false) post
                   (sm_filter_shape_hc (fun x : state V => x) (ps_of_list withdrawal) pre) = true).
  { apply (pt_intersects_iff (fun _ _ : state V => false) (fun _ _ H => ltac:(discriminate)) _ _ Hpost Hw_i).
    exists w, v', v. split; [exact F |]. rewrite Hf_i.
    rewrite (proj2 (ps_mem_find_iff w (ps_of_list withdrawal)) (proj2 (ps_find_of_list withdrawal w) Iw)). exact Fp. }
  rewrite Hint. reflexivity.
Qed.

Theorem sm_overwrite_shape_hc_wf : forall V intern fast_eq shape (on by_ : state V),
  intern_ok intern -> feq_ok fast_eq -> wf_pset shape -> wf_state on -> wf_state by_ ->
  wf_state (sm_overwrite_shape_hc intern fast_eq shape on by_).
Proof.
  intros V intern fast_eq shape on by_ Hi Hfeq Hsh Hon Hby. unfold sm_overwrite_shape_hc.
  destruct (sm_diff_shape_hc_spec V intern shape on Hi Hsh Hon) as [Hw_k _].
  exact (proj1 (pt_merge_hc_spec intern fast_eq true (fun _ _ v2 => Some v2)
                  HEA_Neutral HEA_Neutral Hi Hfeq (fun _ _ _ => eq_refl) _ by_ Hw_k Hby)).
Qed.

Theorem sm_overwrite_shape_hc_sound : forall V intern fast_eq (g : V -> Z -> Prop) shape (cur prev : state V) cm_in cm_out,
  intern_ok intern -> feq_ok fast_eq -> wf_pset shape -> wf_state cur -> wf_state prev ->
  gamma_sm g cur cm_in -> gamma_sm g prev cm_out ->
  (forall b, ps_mem b shape = false -> cm_out b = cm_in b) ->
  gamma_sm g (sm_overwrite_shape_hc intern fast_eq shape cur prev) cm_out.
Proof.
  intros V intern fast_eq g shape cur prev cm_in cm_out Hi Hfeq Hsh Hcur Hprev Gc Gp H b w x F C.
  unfold sm_overwrite_shape_hc in F.
  destruct (sm_diff_shape_hc_spec V intern shape cur Hi Hsh Hcur) as [Hw_k Hf_k].
  rewrite (proj2 (pt_merge_hc_spec intern fast_eq true (fun _ _ v2 => Some v2)
                    HEA_Neutral HEA_Neutral Hi Hfeq (fun _ _ _ => eq_refl) _ prev Hw_k Hprev) b) in F.
  unfold merge_spec, hea_spec in F. rewrite Hf_k in F.
  destruct (pt_find b prev) as [vp|] eqn:Fp.
  - destruct (ps_mem b shape), (pt_find b cur); inversion F; subst w; exact (Gp b vp x Fp C).
  - destruct (ps_mem b shape) eqn:Es; [discriminate |].
    destruct (pt_find b cur) as [vc|] eqn:Fc; [| discriminate].
    inversion F; subst w. rewrite H in C by exact Es. exact (Gc b vc x Fc C).
Qed.

Theorem sm_reuse_shape_hc_wf : forall V intern fast_eq shape (cur prev : state V),
  intern_ok intern -> feq_ok fast_eq -> wf_pset shape -> wf_state cur -> wf_state prev ->
  wf_state (sm_reuse_shape_hc intern fast_eq shape cur prev).
Proof. exact sm_overwrite_shape_hc_wf. Qed.

Theorem sm_reuse_shape_hc_sound : forall V intern fast_eq (g : V -> Z -> Prop) shape (cur prev : state V) cm_in cm_out,
  intern_ok intern -> feq_ok fast_eq -> wf_pset shape -> wf_state cur -> wf_state prev ->
  gamma_sm g cur cm_in -> gamma_sm g prev cm_out ->
  (forall b, ps_mem b shape = false -> cm_out b = cm_in b) ->
  gamma_sm g (sm_reuse_shape_hc intern fast_eq shape cur prev) cm_out.
Proof. exact sm_overwrite_shape_hc_sound. Qed.

Theorem sm_reuse_sound : forall V (g : V -> Z -> Prop) bases cur prev cm_in cm_out,
  wf_state cur -> wf_state prev -> gamma_sm g cur cm_in -> gamma_sm g prev cm_out ->
  (forall b, ~ In b bases -> cm_out b = cm_in b) -> gamma_sm g (sm_reuse bases cur prev) cm_out.
Proof.
  intros V g bases cur prev cm_in cm_out Hc Hp Gc Gp H.
  apply (sm_overwrite_shape_hc_sound V (fun x => x) (fun _ _ => false) g (ps_of_list bases)
           cur prev cm_in cm_out (fun _ => eq_refl) (fun _ _ H0 => ltac:(discriminate))
           (wf_ps_of_list bases) Hc Hp Gc Gp).
  intros b Eb. apply H. intro Hin. apply ps_find_of_list, ps_mem_find_iff in Hin. congruence.
Qed.

(** ========================================================================= *)
(** Section 7: The domain transfer functions ([Make_Domain])                  *)
(** ========================================================================= *)

Definition sd_bind_loc {V : Type} (o : vops V) (e : env) (l : sloc) (typ : Z) (v : option V)
    (st : state V) : option (state V) :=
  match v with Some w => Some (sm_add o e l typ w st) | None => sm_remove_loc l st end.

Definition formal_loc (e : env) (f : Z) : sloc :=
  mk_sloc (AMap [(f, Some [0])]) (match sm_find f e with Some vi => Some (vi_size vi) | None => None end).

Definition sd_bind_formals {V : Type} (o : vops V) (e : env) (args : list (Z * Z * option V))
    (st : state V) : state V :=
  fold_left (fun acc a =>
    let '(f, typ, v) := a in
    match sd_bind_loc o e (formal_loc e f) typ v acc with Some s => s | None => acc end) args st.

Definition sd_leave_scope {V : Type} (vars : list Z) (st : state V) : state V := sm_remove_variables vars st.
Definition sd_logic_assign {V : Type} (l : sloc) (st : state V) : option (state V) := sm_remove_loc l st.

Theorem sd_bind_loc_value_sound : forall V o g (Hv : @vsound V o g) e l typ w st cm cm' b0 o0 x,
  wf_state st -> gamma_sm g st cm -> loc_contains l b0 o0 -> g w x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' ->
  exists s, sd_bind_loc o e l typ (Some w) st = Some s /\ gamma_sm g s cm'.
Proof. intros. eexists; split; [reflexivity |]. eapply sm_add_sound; eauto. Qed.

Theorem sd_bind_loc_indeterminate_sound : forall V o (g : V -> Z -> Prop) e l typ st s cm cm',
  wf_state st -> sd_bind_loc o e l typ None st = Some s -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) -> gamma_sm g s cm'.
Proof. intros V o g e l typ st s cm cm' Hs E G H. exact (sm_remove_loc_sound V g l st s cm cm' Hs E G H). Qed.

Theorem sd_leave_scope_sound : forall V (g : V -> Z -> Prop) vars st cm cm',
  wf_state st -> gamma_sm g st cm -> (forall b, ~ In b vars -> cm' b = cm b) ->
  gamma_sm g (sd_leave_scope vars st) cm'.
Proof. intros. apply sm_remove_variables_sound with cm; assumption. Qed.

Theorem sd_logic_assign_sound : forall V (g : V -> Z -> Prop) l st s cm cm',
  wf_state st -> sd_logic_assign l st = Some s -> gamma_sm g st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) -> gamma_sm g s cm'.
Proof. intros. eapply sm_remove_loc_sound; eauto. Qed.

(** ========================================================================= *)
(** Section 8: The sign domain ([Sign_domain] = [Make_Domain (Sign_value)])   *)
(** ========================================================================= *)

Definition sign_vops : vops sign := mk_vops s_top s_join s_narrow s_is_included sign_eqb.

Lemma sign_eqb_iff : veqb_ok sign_vops.
Proof.
  intros [[|] [|] [|]] [[|] [|] [|]]; simpl; split; intro H; try reflexivity; try discriminate; congruence.
Qed.

Theorem sign_vsound : vsound sign_vops gamma.
Proof.
  constructor; simpl; [apply gamma_top | apply s_join_sound_l | apply s_join_sound_r | apply s_narrow_sound | apply s_is_included_sound].
Qed.

Theorem sign_narrow_refines : forall a b c x, s_narrow a b = Some c -> gamma a x -> gamma b x -> gamma c x.
Proof. intros a b c x E Ga Gb. destruct (s_narrow_sound a b x Ga Gb) as [r [E' G]]. congruence. Qed.

Definition sign_state : Type := state sign.
Definition sign_add (e : env) (l : sloc) (typ : Z) (v : sign) (st : sign_state) : sign_state := sm_add sign_vops e l typ v st.
Definition sign_find (e : env) (l : sloc) (typ : Z) (st : sign_state) : sign := sm_find_loc sign_vops e l typ st.
Definition sign_join (s1 s2 : sign_state) : sign_state := sm_join sign_vops s1 s2.
Definition sign_is_included (s1 s2 : sign_state) : bool := sm_is_included sign_vops s1 s2.
Definition sign_narrow (s1 s2 : sign_state) : option sign_state := sm_narrow sign_vops s1 s2.

Theorem sign_add_sound : forall e l typ v st cm cm' b0 o0 x,
  wf_state st -> gamma_sm gamma st cm -> loc_contains l b0 o0 -> gamma v x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' -> gamma_sm gamma (sign_add e l typ v st) cm'.
Proof. intros. eapply sm_add_sound; eauto. exact sign_vsound. Qed.

Theorem sign_find_sound : forall e l typ st cm b0 o0 x,
  gamma_sm gamma st cm -> loc_contains l b0 o0 -> read_rel e b0 o0 (sl_size l) typ x cm ->
  gamma (sign_find e l typ st) x.
Proof. intros. eapply sm_find_loc_sound; eauto. exact sign_vsound. Qed.

Theorem sign_join_sound : forall s1 s2 cm,
  wf_state s1 -> wf_state s2 ->
  gamma_sm gamma s1 cm \/ gamma_sm gamma s2 cm -> gamma_sm gamma (sign_join s1 s2) cm.
Proof.
  intros s1 s2 cm H1 H2 [G|G]; [apply sm_join_sound_l | apply sm_join_sound_r]; try exact sign_vsound; assumption.
Qed.

Theorem sign_join_hc_sound : forall intern fast_eq val_fast_eq s1 s2 cm,
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> wf_state s1 -> wf_state s2 ->
  gamma_sm gamma s1 cm \/ gamma_sm gamma s2 cm ->
  gamma_sm gamma (sm_join_hc intern fast_eq val_fast_eq sign_vops s1 s2) cm.
Proof.
  intros intern fast_eq val_fast_eq s1 s2 cm Hi Hfeq Hvfeq H1 H2 [G|G];
    [eapply sm_join_hc_sound_l | eapply sm_join_hc_sound_r]; eauto using sign_vsound, sign_eqb_iff.
Qed.

Theorem sign_is_included_hc_sound : forall fast_eq val_fast_eq s1 s2 cm,
  feq_ok fast_eq -> vfeq_ok val_fast_eq -> wf_state s1 -> wf_state s2 ->
  sm_is_included_hc fast_eq val_fast_eq sign_vops s1 s2 = true ->
  gamma_sm gamma s1 cm -> gamma_sm gamma s2 cm.
Proof.
  intros fast_eq val_fast_eq s1 s2 cm Hfeq Hvfeq H1 H2 Hinc G.
  eapply sm_is_included_hc_sound; [exact sign_vsound | exact Hfeq | exact Hvfeq | exact s_is_included_refl | exact H1 | exact H2 | exact Hinc | exact G].
Qed.

Theorem sign_narrow_sound : forall s1 s2 r cm,
  wf_state s1 -> wf_state s2 -> sign_narrow s1 s2 = Some r ->
  gamma_sm gamma s1 cm -> gamma_sm gamma s2 cm -> gamma_sm gamma r cm.
Proof.
  intros s1 s2 r cm H1 H2 En G1 G2.
  eapply sm_narrow_sound; [exact sign_vsound | exact sign_narrow_refines | exact H1 | exact H2 | exact En | exact G1 | exact G2].
Qed.

Theorem sign_narrow_hc_sound : forall intern fast_eq val_fast_eq s1 s2 r cm,
  intern_ok intern -> feq_ok fast_eq -> vfeq_ok val_fast_eq -> wf_state s1 -> wf_state s2 ->
  sm_narrow_hc intern fast_eq val_fast_eq sign_vops s1 s2 = Some r ->
  gamma_sm gamma s1 cm -> gamma_sm gamma s2 cm -> gamma_sm gamma r cm.
Proof.
  intros intern fast_eq val_fast_eq s1 s2 r cm Hi Hfeq Hvfeq H1 H2 En G1 G2.
  eapply sm_narrow_hc_sound;
    [exact sign_vsound | exact Hi | exact Hfeq | exact Hvfeq | exact sign_eqb_iff | exact sign_narrow_refines | exact H1 | exact H2 | exact En | exact G1 | exact G2].
Qed.

Definition sign_track_variable (is_integral : bool) : bool := is_integral.

Theorem sign_add_exact : forall e b typ size v st,
  wf_state st -> covers_base e b (Some [0]) (Some size) typ = true -> sign_eqb v s_top = false ->
  pt_find b (sign_add e (mk_sloc (AMap [(b, Some [0])]) (Some size)) typ v st) = Some v.
Proof.
  intros e b typ size v st Hs Cov T. unfold sign_add, sm_add, sm_add_hc. simpl. rewrite Cov. simpl.
  unfold store_canon_hc. simpl. rewrite T. rewrite pt_find_add_hc by (auto || exact Hs).
  rewrite Z.eqb_refl. reflexivity.
Qed.
