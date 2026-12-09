From Stdlib Require Import ZArith Bool List Lia.
From HptmapVerified Require Import HptKeyBits HptTree.
Import ListNotations.
Open Scope Z_scope.

(** ** Map, Filter, Filter-Map *)

Fixpoint pt_filter_map_hc {A B : Type} (intern : ptree B -> ptree B)
    (f : Z -> A -> option B) (t : ptree A) : ptree B :=
  match t with
  | Empty => Empty
  | Leaf k v =>
      match f k v with
      | None => Empty
      | Some w => intern (Leaf k w)
      end
  | Branch p b l r =>
      mk_branch_hc intern p b
        (pt_filter_map_hc intern f l)
        (pt_filter_map_hc intern f r)
  end.

Definition pt_filter_map {A B : Type} (f : Z -> A -> option B) (t : ptree A) : ptree B :=
  pt_filter_map_hc (fun x => x) f t.

Fixpoint pt_filter_hc {V : Type} (intern : ptree V -> ptree V)
    (pred : Z -> V -> bool) (t : ptree V) : ptree V :=
  match t with
  | Empty => Empty
  | Leaf k v => if pred k v then t else Empty
  | Branch p b l r =>
      mk_branch_hc intern p b
        (pt_filter_hc intern pred l)
        (pt_filter_hc intern pred r)
  end.

Definition pt_filter {V : Type} (pred : Z -> V -> bool) (t : ptree V) : ptree V :=
  pt_filter_hc (fun x => x) pred t.

Fixpoint pt_mapi_hc {A B : Type} (intern : ptree B -> ptree B)
    (f : Z -> A -> B) (t : ptree A) : ptree B :=
  match t with
  | Empty => Empty
  | Leaf k v => intern (Leaf k (f k v))
  | Branch p b l r =>
      intern (Branch p b (pt_mapi_hc intern f l) (pt_mapi_hc intern f r))
  end.

Definition pt_mapi {A B : Type} (f : Z -> A -> B) (t : ptree A) : ptree B :=
  pt_mapi_hc (fun x => x) f t.

Definition pt_map_hc {A B : Type} (intern : ptree B -> ptree B)
    (f : A -> B) (t : ptree A) : ptree B :=
  pt_mapi_hc intern (fun _ v => f v) t.

Definition pt_map {A B : Type} (f : A -> B) (t : ptree A) : ptree B :=
  pt_map_hc (fun x => x) f t.

Lemma pt_filter_map_hc_wf_and_find : forall {A B : Type}
    (intern : ptree B -> ptree B) (f : Z -> A -> option B) (t : ptree A),
  (forall x, intern x = x) ->
  wf_ptree t ->
  wf_ptree (pt_filter_map_hc intern f t) /\
  (forall k, pt_find k (pt_filter_map_hc intern f t) =
             match pt_find k t with
             | Some v => f k v
             | None => None
             end).
Proof.
  intros A B intern f t Hintern Hwf.
  destruct Hwf as [| t Hne].
  - simpl. split; [constructor | reflexivity].
  - induction Hne.
    + simpl. destruct (f k v) as [w|] eqn:Hf.
      * rewrite Hintern. split; [apply wf_some; constructor |].
        intro k'. unfold pt_find. simpl.
        destruct (Z.eqb k' k) eqn:Ek.
        -- apply Z.eqb_eq in Ek. subst k'. symmetry; exact Hf.
        -- reflexivity.
      * split; [constructor |].
        intro k'. unfold pt_find. simpl.
        destruct (Z.eqb k' k) eqn:Ek.
        -- apply Z.eqb_eq in Ek. subst k'. symmetry; exact Hf.
        -- reflexivity.
    + simpl.
      assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      destruct IHHne1 as [Hwfl Hfl].
      destruct IHHne2 as [Hwfr Hfr].
      assert (Hkl : forall k0 w0,
                pt_find k0 (pt_filter_map_hc intern f l) = Some w0 ->
                match_prefix (encode_key k0) p b = true /\
                Z.testbit (encode_key k0) b = false).
      { intros k0 w0 Hf0. rewrite Hfl in Hf0.
        destruct (pt_find k0 l) as [v0|] eqn:Hv0; [| discriminate].
        eapply wf_ne_find_l; eauto. }
      assert (Hkr : forall k0 w0,
                pt_find k0 (pt_filter_map_hc intern f r) = Some w0 ->
                match_prefix (encode_key k0) p b = true /\
                Z.testbit (encode_key k0) b = true).
      { intros k0 w0 Hf0. rewrite Hfr in Hf0.
        destruct (pt_find k0 r) as [v0|] eqn:Hv0; [| discriminate].
        eapply wf_ne_find_r; eauto. }
      split.
      * apply wf_mk_branch_hc; assumption.
      * intro k'.
        rewrite pt_find_mk_branch_hc; try assumption.
        -- unfold pt_find. simpl.
           destruct (Z.testbit (encode_key k') b); [apply Hfr | apply Hfl].
        -- intros k0 w0 Hf0. apply (proj2 (Hkl k0 w0 Hf0)).
        -- intros k0 w0 Hf0. apply (proj2 (Hkr k0 w0 Hf0)).
Qed.

Theorem wf_pt_filter_map : forall {A B : Type} (f : Z -> A -> option B) (t : ptree A),
  wf_ptree t -> wf_ptree (pt_filter_map f t).
Proof.
  intros A B f t Hwf. apply (proj1 (pt_filter_map_hc_wf_and_find _ f t (fun _ => eq_refl) Hwf)).
Qed.

Theorem pt_find_filter_map : forall {A B : Type} (f : Z -> A -> option B) (t : ptree A) k,
  wf_ptree t ->
  pt_find k (pt_filter_map f t) =
  match pt_find k t with Some v => f k v | None => None end.
Proof.
  intros A B f t k Hwf. apply (proj2 (pt_filter_map_hc_wf_and_find _ f t (fun _ => eq_refl) Hwf)).
Qed.

Lemma pt_filter_hc_wf_and_find : forall {V : Type}
    (intern : ptree V -> ptree V) (pred : Z -> V -> bool) (t : ptree V),
  (forall x, intern x = x) ->
  wf_ptree t ->
  wf_ptree (pt_filter_hc intern pred t) /\
  (forall k, pt_find k (pt_filter_hc intern pred t) =
             match pt_find k t with
             | Some v => if pred k v then Some v else None
             | None => None
             end).
Proof.
  intros V intern pred t Hintern Hwf.
  destruct Hwf as [| t Hne].
  - simpl. split; [constructor | reflexivity].
  - induction Hne.
    + simpl. destruct (pred k v) eqn:Hp.
      * split; [apply wf_some; constructor |].
        intro k'. unfold pt_find. simpl.
        destruct (Z.eqb k' k) eqn:Ek; [apply Z.eqb_eq in Ek; subst; rewrite Hp; reflexivity | reflexivity].
      * split; [constructor |].
        intro k'. unfold pt_find. simpl.
        destruct (Z.eqb k' k) eqn:Ek; [apply Z.eqb_eq in Ek; subst; rewrite Hp; reflexivity | reflexivity].
    + simpl.
      assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      destruct IHHne1 as [Hwfl Hfl].
      destruct IHHne2 as [Hwfr Hfr].
      assert (Hkl : forall k0 w0,
                pt_find k0 (pt_filter_hc intern pred l) = Some w0 ->
                match_prefix (encode_key k0) p b = true /\
                Z.testbit (encode_key k0) b = false).
      { intros k0 w0 Hf0. rewrite Hfl in Hf0.
        destruct (pt_find k0 l) as [v0|] eqn:Hv0; [| discriminate].
        eapply wf_ne_find_l; eauto. }
      assert (Hkr : forall k0 w0,
                pt_find k0 (pt_filter_hc intern pred r) = Some w0 ->
                match_prefix (encode_key k0) p b = true /\
                Z.testbit (encode_key k0) b = true).
      { intros k0 w0 Hf0. rewrite Hfr in Hf0.
        destruct (pt_find k0 r) as [v0|] eqn:Hv0; [| discriminate].
        eapply wf_ne_find_r; eauto. }
      split.
      * apply wf_mk_branch_hc; assumption.
      * intro k'.
        rewrite pt_find_mk_branch_hc; try assumption.
        -- unfold pt_find. simpl.
           destruct (Z.testbit (encode_key k') b); [apply Hfr | apply Hfl].
        -- intros k0 w0 Hf0. apply (proj2 (Hkl k0 w0 Hf0)).
        -- intros k0 w0 Hf0. apply (proj2 (Hkr k0 w0 Hf0)).
Qed.

Theorem wf_pt_filter : forall {V : Type} (pred : Z -> V -> bool) (t : ptree V),
  wf_ptree t -> wf_ptree (pt_filter pred t).
Proof.
  intros V pred t Hwf. apply (proj1 (pt_filter_hc_wf_and_find _ pred t (fun _ => eq_refl) Hwf)).
Qed.

Theorem pt_find_filter : forall {V : Type} (pred : Z -> V -> bool) (t : ptree V) k,
  wf_ptree t ->
  pt_find k (pt_filter pred t) =
  match pt_find k t with
  | Some v => if pred k v then Some v else None
  | None => None
  end.
Proof.
  intros V pred t k Hwf. apply (proj2 (pt_filter_hc_wf_and_find _ pred t (fun _ => eq_refl) Hwf)).
Qed.

Lemma pt_mapi_hc_meta : forall {A B : Type} (intern : ptree B -> ptree B)
    (f : Z -> A -> B) (t : ptree A),
  (forall x, intern x = x) ->
  ne_prefix (pt_mapi_hc intern f t) = ne_prefix t /\
  ne_bit (pt_mapi_hc intern f t) = ne_bit t.
Proof.
  intros A B intern f t Hintern.
  destruct t; simpl; try rewrite Hintern; simpl; auto.
Qed.

Lemma wf_ne_mapi_hc : forall {A B : Type} (intern : ptree B -> ptree B)
    (f : Z -> A -> B) (t : ptree A),
  (forall x, intern x = x) ->
  wf_ne t -> wf_ne (pt_mapi_hc intern f t).
Proof.
  intros A B intern f t Hintern Hwf.
  induction Hwf; simpl; rewrite Hintern.
  - constructor.
  - destruct (pt_mapi_hc_meta intern f l Hintern) as [Hpl Hbl].
    destruct (pt_mapi_hc_meta intern f r Hintern) as [Hpr Hbr].
    constructor; try assumption; congruence.
Qed.

Theorem wf_pt_mapi_hc : forall {A B : Type} (intern : ptree B -> ptree B)
    (f : Z -> A -> B) (t : ptree A),
  (forall x, intern x = x) ->
  wf_ptree t -> wf_ptree (pt_mapi_hc intern f t).
Proof.
  intros A B intern f t Hintern Hwf.
  destruct Hwf; [constructor | apply wf_some; apply wf_ne_mapi_hc; assumption].
Qed.

Theorem wf_pt_mapi : forall {A B : Type} (f : Z -> A -> B) (t : ptree A),
  wf_ptree t -> wf_ptree (pt_mapi f t).
Proof.
  intros A B f t Hwf. apply wf_pt_mapi_hc; auto.
Qed.

Theorem wf_pt_map : forall {A B : Type} (f : A -> B) (t : ptree A),
  wf_ptree t -> wf_ptree (pt_map f t).
Proof.
  intros A B f t Hwf. apply wf_pt_mapi_hc; auto.
Qed.

Theorem pt_find_mapi_hc : forall {A B : Type} (intern : ptree B -> ptree B)
    (f : Z -> A -> B) (t : ptree A) k,
  (forall x, intern x = x) ->
  pt_find k (pt_mapi_hc intern f t) = option_map (f k) (pt_find k t).
Proof.
  intros A B intern f t k Hintern.
  unfold pt_find. induction t; simpl; try rewrite Hintern; simpl.
  - reflexivity.
  - destruct (Z.eqb k z) eqn:Ek.
    + apply Z.eqb_eq in Ek. subst z. reflexivity.
    + reflexivity.
  - destruct (Z.testbit (encode_key k) z0); [exact IHt2 | exact IHt1].
Qed.

Theorem pt_find_mapi : forall {A B : Type} (f : Z -> A -> B) (t : ptree A) k,
  pt_find k (pt_mapi f t) = option_map (f k) (pt_find k t).
Proof.
  intros A B f t k. apply pt_find_mapi_hc; auto.
Qed.

Theorem pt_find_map : forall {A B : Type} (f : A -> B) (t : ptree A) k,
  pt_find k (pt_map f t) = option_map f (pt_find k t).
Proof.
  intros A B f t k. apply pt_find_mapi_hc; auto.
Qed.

(** ** Traversals, Cardinal, Min/Max Binding, List Conversions *)

Fixpoint pt_fold {V A : Type} (f : Z -> V -> A -> A) (t : ptree V) (acc : A) : A :=
  match t with
  | Empty => acc
  | Leaf k v => f k v acc
  | Branch _ _ l r => pt_fold f r (pt_fold f l acc)
  end.

Fixpoint pt_fold_rev {V A : Type} (f : Z -> V -> A -> A) (t : ptree V) (acc : A) : A :=
  match t with
  | Empty => acc
  | Leaf k v => f k v acc
  | Branch _ _ l r => pt_fold_rev f l (pt_fold_rev f r acc)
  end.

Fixpoint pt_cardinal {V : Type} (t : ptree V) : nat :=
  match t with
  | Empty => 0%nat
  | Leaf _ _ => 1%nat
  | Branch _ _ l r => (pt_cardinal l + pt_cardinal r)%nat
  end.

Fixpoint pt_min_binding {V : Type} (t : ptree V) : option (Z * V) :=
  match t with
  | Empty => None
  | Leaf k v => Some (k, v)
  | Branch _ _ l _ => pt_min_binding l
  end.

Fixpoint pt_max_binding {V : Type} (t : ptree V) : option (Z * V) :=
  match t with
  | Empty => None
  | Leaf k v => Some (k, v)
  | Branch _ _ _ r => pt_max_binding r
  end.

Fixpoint pt_to_list_acc {V : Type} (t : ptree V) (acc : list (Z * V)) : list (Z * V) :=
  match t with
  | Empty => acc
  | Leaf k v => (k, v) :: acc
  | Branch _ _ l r => pt_to_list_acc l (pt_to_list_acc r acc)
  end.

Definition pt_to_list {V : Type} (t : ptree V) : list (Z * V) :=
  pt_to_list_acc t [].

Fixpoint pt_of_list_hc {V : Type} (intern : ptree V -> ptree V)
    (l : list (Z * V)) : ptree V :=
  match l with
  | [] => Empty
  | (k, v) :: rest => pt_add_hc intern k v (pt_of_list_hc intern rest)
  end.

Definition pt_of_list {V : Type} (l : list (Z * V)) : ptree V :=
  pt_of_list_hc (fun x => x) l.

(** * Properties of Basic Queries and Traversals *)

Theorem pt_find_empty : forall {V : Type} k, pt_find k (@pt_empty V) = None.
Proof. reflexivity. Qed.

Theorem pt_find_singleton : forall {V : Type} k (v : V) k',
  pt_find k' (pt_singleton k v) = if Z.eqb k' k then Some v else None.
Proof. intros. unfold pt_find, pt_singleton. simpl. reflexivity. Qed.

Theorem wf_pt_empty : forall {V : Type}, wf_ptree (@pt_empty V).
Proof. constructor. Qed.

Theorem wf_pt_singleton : forall {V : Type} k (v : V), wf_ptree (pt_singleton k v).
Proof. intros. apply wf_some. constructor. Qed.

Theorem pt_mem_iff : forall {V : Type} k (t : ptree V),
  pt_mem k t = true <-> exists v, pt_find k t = Some v.
Proof.
  intros V k t. unfold pt_mem.
  destruct (pt_find k t) as [v|].
  - split; [intro; exists v; reflexivity | intro; reflexivity].
  - split; [discriminate | intros [v H]; discriminate].
Qed.

Theorem pt_is_empty_iff : forall {V : Type} (t : ptree V),
  wf_ptree t ->
  (pt_is_empty t = true <-> forall k, pt_find k t = None).
Proof.
  intros V t Hwf. destruct Hwf as [| t Hne].
  - simpl. split; auto.
  - destruct Hne; simpl; split; try discriminate.
    + intro Hall. specialize (Hall k). unfold pt_find in Hall. simpl in Hall.
      rewrite Z.eqb_refl in Hall. discriminate.
    + intro Hall.
      assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      destruct (wf_ne_nonempty (Branch p b l r) Hbr) as [k [v Hf]].
      rewrite Hall in Hf. discriminate.
Qed.

Theorem pt_is_singleton_iff : forall {V : Type} (t : ptree V) k v,
  wf_ptree t ->
  (pt_is_singleton t = Some (k, v) <-> t = pt_singleton k v).
Proof.
  intros V t k v Hwf. destruct t; simpl; split; intro H; try discriminate.
  - inversion H. reflexivity.
  - inversion H. reflexivity.
Qed.

Lemma pt_to_list_acc_app : forall {V : Type} (t : ptree V) acc,
  pt_to_list_acc t acc = pt_to_list t ++ acc.
Proof.
  intros V t. induction t; intro acc; simpl.
  - reflexivity.
  - reflexivity.
  - unfold pt_to_list. simpl.
    rewrite IHt1, IHt2.
    rewrite (IHt1 (pt_to_list_acc t2 [])).
    rewrite (IHt2 []).
    rewrite app_nil_r, app_assoc. reflexivity.
Qed.

Lemma pt_to_list_branch : forall {V : Type} p b (l r : ptree V),
  pt_to_list (Branch p b l r) = pt_to_list l ++ pt_to_list r.
Proof.
  intros V p b l r. unfold pt_to_list. simpl.
  rewrite pt_to_list_acc_app. reflexivity.
Qed.

Theorem pt_cardinal_length : forall {V : Type} (t : ptree V),
  pt_cardinal t = length (pt_to_list t).
Proof.
  intros V t. induction t; simpl.
  - reflexivity.
  - reflexivity.
  - rewrite pt_to_list_branch, length_app. lia.
Qed.

Theorem pt_fold_to_list : forall {V A : Type} (f : Z -> V -> A -> A)
    (t : ptree V) (acc : A),
  pt_fold f t acc = fold_left (fun a kv => f (fst kv) (snd kv) a) (pt_to_list t) acc.
Proof.
  intros V A f t. induction t; intro acc; simpl.
  - reflexivity.
  - reflexivity.
  - rewrite pt_to_list_branch, fold_left_app, IHt1, IHt2. reflexivity.
Qed.

Theorem pt_to_list_In_iff : forall {V : Type} (t : ptree V),
  wf_ptree t ->
  forall k v, In (k, v) (pt_to_list t) <-> pt_find k t = Some v.
Proof.
  intros V t Hwf. destruct Hwf as [| t Hne].
  - intros k v. simpl. split; [contradiction | discriminate].
  - induction Hne; intros k0 v0.
    + simpl. unfold pt_find. simpl.
      split.
      * intros [Heq | []]. inversion Heq. subst. rewrite Z.eqb_refl. reflexivity.
      * destruct (Z.eqb k0 k) eqn:Ek; [| discriminate].
        intro Hs. inversion Hs. apply Z.eqb_eq in Ek. subst. left. reflexivity.
    + assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      rewrite pt_to_list_branch, in_app_iff, IHHne1, IHHne2.
      split.
      * intros [Hfl | Hfr].
        -- pose proof (wf_ne_find_l p b l r Hbr k0 v0 Hfl) as [_ Hb].
           unfold pt_find. simpl. rewrite Hb. exact Hfl.
        -- pose proof (wf_ne_find_r p b l r Hbr k0 v0 Hfr) as [_ Hb].
           unfold pt_find. simpl. rewrite Hb. exact Hfr.
      * intro Hfind. unfold pt_find in Hfind. simpl in Hfind.
        destruct (Z.testbit (encode_key k0) b); [right | left]; exact Hfind.
Qed.

Inductive sorted_encoded {V : Type} : list (Z * V) -> Prop :=
| se_nil : sorted_encoded []
| se_one : forall k v, sorted_encoded [(k, v)]
| se_cons : forall k1 v1 k2 v2 rest,
    encode_key k1 < encode_key k2 ->
    sorted_encoded ((k2, v2) :: rest) ->
    sorted_encoded ((k1, v1) :: (k2, v2) :: rest).

Lemma sorted_encoded_app : forall {V : Type} (l1 l2 : list (Z * V)),
  sorted_encoded l1 ->
  sorted_encoded l2 ->
  (forall k1 v1 k2 v2, In (k1, v1) l1 -> In (k2, v2) l2 ->
     encode_key k1 < encode_key k2) ->
  sorted_encoded (l1 ++ l2).
Proof.
  intros V l1. induction l1 as [| [k1 v1] rest IH]; intros l2 Hs1 Hs2 Hlt.
  - exact Hs2.
  - destruct rest as [| [k2 v2] rest'].
    + simpl. destruct l2 as [| [k2 v2] l2']; [constructor |].
      constructor; [| exact Hs2].
      apply (Hlt k1 v1 k2 v2); simpl; auto.
    + simpl. inversion Hs1 as [| | ? ? ? ? ? Hlt1 Hs1']; subst.
      constructor; [exact Hlt1 |].
      apply IH; [exact Hs1' | exact Hs2 |].
      intros a b c d Hin1 Hin2.
      apply (Hlt a b c d); [right; exact Hin1 | exact Hin2].
Qed.

Theorem pt_to_list_sorted : forall {V : Type} (t : ptree V),
  wf_ptree t -> sorted_encoded (pt_to_list t).
Proof.
  intros V t Hwf. destruct Hwf as [| t Hne].
  - constructor.
  - induction Hne.
    + constructor.
    + assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      rewrite pt_to_list_branch.
      apply sorted_encoded_app; [exact IHHne1 | exact IHHne2 |].
      intros k1 v1 k2 v2 Hin1 Hin2.
      apply (pt_to_list_In_iff l (wf_some l Hne1)) in Hin1.
      apply (pt_to_list_In_iff r (wf_some r Hne2)) in Hin2.
      pose proof (wf_ne_find_l p b l r Hbr k1 v1 Hin1) as [Mp1 Hb1].
      pose proof (wf_ne_find_r p b l r Hbr k2 v2 Hin2) as [Mp2 Hb2].
      rewrite match_prefix_iff in Mp1, Mp2.
      apply testbit_lt_of_prefix_eq with (b := b);
        try apply encode_key_nonneg; try assumption; congruence.
Qed.

Theorem pt_min_binding_spec : forall {V : Type} (t : ptree V),
  wf_ptree t ->
  match pt_min_binding t with
  | None => t = Empty
  | Some (k, v) =>
      pt_find k t = Some v /\
      forall k' v', pt_find k' t = Some v' -> encode_key k <= encode_key k'
  end.
Proof.
  intros V t Hwf. destruct Hwf as [| t Hne].
  - reflexivity.
  - induction Hne.
    + simpl. split.
      * unfold pt_find. simpl. rewrite Z.eqb_refl. reflexivity.
      * intros k' v' Hf. unfold pt_find in Hf. simpl in Hf.
        destruct (Z.eqb k' k) eqn:Ek; [| discriminate].
        apply Z.eqb_eq in Ek. subst. lia.
    + assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      simpl. destruct (pt_min_binding l) as [[km vm]|] eqn:Hmin.
      * destruct IHHne1 as [Hfl Hle].
        pose proof (wf_ne_find_l p b l r Hbr km vm Hfl) as [Mpm Hbm].
        split.
        -- unfold pt_find. simpl. rewrite Hbm. exact Hfl.
        -- intros k' v' Hf'. unfold pt_find in Hf'. simpl in Hf'.
           destruct (Z.testbit (encode_key k') b) eqn:Hb'.
           ++ pose proof (wf_ne_find_r p b l r Hbr k' v' Hf') as [Mp' _].
              rewrite match_prefix_iff in Mpm, Mp'.
              assert (Hlt : encode_key km < encode_key k').
              { apply testbit_lt_of_prefix_eq with (b := b);
                  try apply encode_key_nonneg; try assumption; congruence. }
              lia.
           ++ apply Hle with (v' := v'). exact Hf'.
      * exfalso. subst l. exact (wf_ne_not_empty Hne1).
Qed.

Theorem pt_max_binding_spec : forall {V : Type} (t : ptree V),
  wf_ptree t ->
  match pt_max_binding t with
  | None => t = Empty
  | Some (k, v) =>
      pt_find k t = Some v /\
      forall k' v', pt_find k' t = Some v' -> encode_key k' <= encode_key k
  end.
Proof.
  intros V t Hwf. destruct Hwf as [| t Hne].
  - reflexivity.
  - induction Hne.
    + simpl. split.
      * unfold pt_find. simpl. rewrite Z.eqb_refl. reflexivity.
      * intros k' v' Hf. unfold pt_find in Hf. simpl in Hf.
        destruct (Z.eqb k' k) eqn:Ek; [| discriminate].
        apply Z.eqb_eq in Ek. subst. lia.
    + assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      simpl. destruct (pt_max_binding r) as [[km vm]|] eqn:Hmax.
      * destruct IHHne2 as [Hfr Hle].
        pose proof (wf_ne_find_r p b l r Hbr km vm Hfr) as [Mpm Hbm].
        split.
        -- unfold pt_find. simpl. rewrite Hbm. exact Hfr.
        -- intros k' v' Hf'. unfold pt_find in Hf'. simpl in Hf'.
           destruct (Z.testbit (encode_key k') b) eqn:Hb'.
           ++ apply Hle with (v' := v'). exact Hf'.
           ++ pose proof (wf_ne_find_l p b l r Hbr k' v' Hf') as [Mp' _].
              rewrite match_prefix_iff in Mpm, Mp'.
              assert (Hlt : encode_key k' < encode_key km).
              { apply testbit_lt_of_prefix_eq with (b := b);
                  try apply encode_key_nonneg; try assumption; congruence. }
              lia.
      * exfalso. subst r. exact (wf_ne_not_empty Hne2).
Qed.

Theorem wf_pt_of_list_hc : forall {V : Type} (intern : ptree V -> ptree V)
    (l : list (Z * V)),
  (forall x, intern x = x) -> wf_ptree (pt_of_list_hc intern l).
Proof.
  intros V intern l Hintern. induction l as [| [k v] rest IH]; simpl.
  - constructor.
  - apply wf_pt_add_hc; assumption.
Qed.

Theorem wf_pt_of_list : forall {V : Type} (l : list (Z * V)),
  wf_ptree (pt_of_list l).
Proof.
  intros V l. apply wf_pt_of_list_hc; auto.
Qed.

Fixpoint assoc_find {V : Type} (k : Z) (l : list (Z * V)) : option V :=
  match l with
  | [] => None
  | (k', v) :: rest => if Z.eqb k k' then Some v else assoc_find k rest
  end.

Theorem pt_find_of_list_hc : forall {V : Type} (intern : ptree V -> ptree V)
    (l : list (Z * V)) k,
  (forall x, intern x = x) ->
  pt_find k (pt_of_list_hc intern l) = assoc_find k l.
Proof.
  intros V intern l k Hintern. induction l as [| [k0 v0] rest IH]; simpl.
  - reflexivity.
  - rewrite pt_find_add_hc; [| exact Hintern | apply wf_pt_of_list_hc; exact Hintern].
    rewrite IH. reflexivity.
Qed.

Theorem pt_find_of_list : forall {V : Type} (l : list (Z * V)) k,
  pt_find k (pt_of_list l) = assoc_find k l.
Proof.
  intros V l k. apply pt_find_of_list_hc; auto.
Qed.
