From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes Segmentation.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Structures and disjunctions of structures: Frama-C 34.0~beta              *)
(** [src/plugins/eva/domains/multidim/abstract_structure.ml].                 *)
(**                                                                           *)
(** Both are generic in the type [M] of the contents of the fields; the       *)
(** operations that upstream takes from the functor argument are explicit     *)
(** arguments ([ofr] is [M.of_raw], [rw] is [M.raw], and so on), and every    *)
(** soundness statement is generic in the predicate [G] that relates a        *)
(** content and a concrete field.                                             *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Association lists of fields                                            *)
(** ------------------------------------------------------------------------- *)

Lemma fld_find_remove : forall (A : Type) fi fj (l : list (field_id * A)),
  fld_find fj (fld_remove fi l) = if Z.eqb fi fj then None else fld_find fj l.
Proof.
  intros A fi fj l. unfold fld_remove. induction l as [|[k v] q IH]; simpl.
  - destruct (Z.eqb fi fj); reflexivity.
  - destruct (Z.eqb_spec k fi) as [E1|E1]; simpl.
    + rewrite IH. destruct (Z.eqb_spec fi fj) as [E2|E2]; [reflexivity |].
      destruct (Z.eqb_spec k fj) as [E3|E3]; [lia | reflexivity].
    + rewrite IH. destruct (Z.eqb_spec k fj) as [E3|E3]; [| reflexivity].
      destruct (Z.eqb_spec fi fj) as [E2|E2]; [lia | reflexivity].
Qed.

Lemma fld_find_add : forall (A : Type) fi fj (v : A) (l : list (field_id * A)),
  fld_find fj (fld_add fi v l) = if Z.eqb fi fj then Some v else fld_find fj l.
Proof.
  intros A fi fj v l. unfold fld_add. simpl. rewrite fld_find_remove.
  destruct (Z.eqb fi fj); reflexivity.
Qed.

Lemma fld_find_mapk : forall (A B : Type) (h : field_id -> A -> B) k (l : list (field_id * A)),
  fld_find k (map (fun kv => (fst kv, h (fst kv) (snd kv))) l) = option_map (h k) (fld_find k l).
Proof.
  intros A B h k l. induction l as [|[k0 v] q IH]; simpl; [reflexivity |].
  destruct (Z.eqb_spec k0 k) as [E|E]; [subst; reflexivity | exact IH].
Qed.

Lemma fld_find_app : forall (A : Type) k (a b : list (field_id * A)),
  fld_find k (a ++ b) = match fld_find k a with Some v => Some v | None => fld_find k b end.
Proof.
  intros A k a b. induction a as [|[k0 v] q IH]; simpl; [reflexivity |].
  destruct (Z.eqb k0 k); [reflexivity | exact IH].
Qed.

Lemma fld_find_filter : forall (A : Type) (P : field_id -> bool) k (l : list (field_id * A)),
  fld_find k (filter (fun kv => P (fst kv)) l) = if P k then fld_find k l else None.
Proof.
  intros A P k l. induction l as [|[k0 v] q IH]; simpl.
  - destruct (P k); reflexivity.
  - destruct (P k0) eqn:EP; simpl.
    + destruct (Z.eqb_spec k0 k) as [E|E]; [subst; rewrite EP; reflexivity | exact IH].
    + rewrite IH. destruct (Z.eqb_spec k0 k) as [E|E]; [subst; rewrite EP; reflexivity | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Structures                                                             *)
(** ------------------------------------------------------------------------- *)

(** The padding and the fields; a field without binding has the padding as
    content. *)
Record strc (M : Type) : Type := mk_strc {
  st_pad : bit;
  st_flds : list (field_id * M)
}.

Arguments mk_strc {M} _ _.
Arguments st_pad {M} _.
Arguments st_flds {M} _.

Definition strc_sat {M : Type} (G : M -> ctree -> Prop) (s : strc M)
    (f : field_id -> ctree) : Prop :=
  forall fi,
    match fld_find fi (st_flds s) with
    | Some v => G v (f fi)
    | None => leaves_sat (gamma_bit (st_pad s)) (f fi)
    end.

Lemma strc_sat_flds : forall (M : Type) (G : M -> ctree -> Prop) (s : strc M) f,
  strc_sat G s f <->
  forall fi, flds_sat G (leaves_sat (gamma_bit (st_pad s))) (st_flds s) fi (f fi).
Proof.
  intros M G s f. unfold strc_sat. split; intros H fi; specialize (H fi);
    apply flds_sat_find; exact H.
Qed.

Definition st_raw {M : Type} (rw : M -> bit) (s : strc M) : bit :=
  fold_right (fun fm acc => bit_join acc (rw (snd fm))) (st_pad s) (st_flds s).

Definition st_of_raw {M : Type} (b : bit) : strc M := mk_strc b [].

Definition st_map {M N : Type} (h : M -> N) (s : strc M) : strc N :=
  mk_strc (st_pad s) (map (fun kv => (fst kv, h (snd kv))) (st_flds s)).

Definition st_weak_erase {M : Type} (we : M -> M) (b : bit) (s : strc M) : strc M :=
  mk_strc (bit_join b (st_pad s)) (map (fun kv => (fst kv, we (snd kv))) (st_flds s)).

Definition st_read {M : Type} (ofr : bit -> M) (s : strc M) (fi : field_id) : M :=
  match fld_find fi (st_flds s) with
  | Some v => v
  | None => ofr (st_pad s)
  end.

Definition st_update {M : Type} (ofr : bit -> M) (fu : M -> option M) (s : strc M)
    (fi : field_id) : option (strc M) :=
  match fu (st_read ofr s fi) with
  | Some v => Some (mk_strc (st_pad s) (fld_add fi v (st_flds s)))
  | None => None
  end.

Definition st_is_included {M : Type} (inc : M -> M -> bool) (ofr : bit -> M)
    (s1 s2 : strc M) : bool :=
  bit_is_included (st_pad s1) (st_pad s2) &&
  forallb (fun k => inc (st_read ofr s1 k) (st_read ofr s2 k))
    (map fst (st_flds s1) ++ map fst (st_flds s2)).

Definition st_unify {M : Type} (ofr : bit -> M) (fu : M -> M -> M) (s1 s2 : strc M) : strc M :=
  mk_strc (bit_join (st_pad s1) (st_pad s2))
    (map (fun kv => (fst kv, fu (snd kv) (st_read ofr s2 (fst kv)))) (st_flds s1) ++
     map (fun kv => (fst kv, fu (ofr (st_pad s1)) (snd kv)))
       (filter (fun kv => match fld_find (fst kv) (st_flds s1) with
                          | Some _ => false
                          | None => true
                          end) (st_flds s2))).

Theorem st_of_raw_sound : forall (M : Type) (G : M -> ctree -> Prop) b f,
  (forall fi, leaves_sat (gamma_bit b) (f fi)) -> strc_sat G (st_of_raw b) f.
Proof. intros M G b f H fi. simpl. apply H. Qed.

Theorem st_raw_sound : forall (M : Type) (G : M -> ctree -> Prop) rw (s : strc M) f fi,
  (forall m c, G m c -> leaves_sat (gamma_bit (rw m)) c) ->
  strc_sat G s f -> leaves_sat (gamma_bit (st_raw rw s)) (f fi).
Proof.
  intros M G rw [pad flds] f fi Hrw H. specialize (H fi). unfold st_raw. simpl in *.
  revert H. induction flds as [|[k v] q IH]; simpl; intros H; [exact H |].
  destruct (Z.eqb k fi).
  - apply leaves_sat_join_r. apply Hrw. exact H.
  - apply leaves_sat_join_l. apply IH. exact H.
Qed.

Theorem st_read_sound : forall (M : Type) (G : M -> ctree -> Prop) ofr (s : strc M) f fi,
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  strc_sat G s f -> G (st_read ofr s fi) (f fi).
Proof.
  intros M G ofr s f fi Hofr H. specialize (H fi). unfold st_read.
  destruct (fld_find fi (st_flds s)); [exact H | apply Hofr; exact H].
Qed.

Theorem st_map_sound : forall (M N : Type) (G : M -> ctree -> Prop) (G' : N -> ctree -> Prop)
    (h : M -> N) (s : strc M) f f',
  (forall v fi, G v (f fi) -> G' (h v) (f' fi)) ->
  (forall fi, leaves_sat (gamma_bit (st_pad s)) (f fi) ->
              leaves_sat (gamma_bit (st_pad s)) (f' fi)) ->
  strc_sat G s f -> strc_sat G' (st_map h s) f'.
Proof.
  intros M N G G' h s f f' Hh Hp H fi. specialize (H fi). unfold st_map. simpl.
  rewrite (fld_find_mapk M N (fun _ => h)).
  destruct (fld_find fi (st_flds s)); simpl; [apply Hh; exact H | apply Hp; exact H].
Qed.

Theorem st_weak_erase_sound : forall (M : Type) (G G' : M -> ctree -> Prop) we b (s : strc M)
    f f',
  (forall v fi, G v (f fi) -> G' (we v) (f' fi)) ->
  (forall fi, leaves_sat (gamma_bit (st_pad s)) (f fi) ->
              leaves_sat (gamma_bit (bit_join b (st_pad s))) (f' fi)) ->
  strc_sat G s f -> strc_sat G' (st_weak_erase we b s) f'.
Proof.
  intros M G G' we b s f f' Hh Hp H fi. specialize (H fi). unfold st_weak_erase. simpl.
  rewrite (fld_find_mapk M M (fun _ => we)).
  destruct (fld_find fi (st_flds s)); simpl; [apply Hh; exact H | apply Hp; exact H].
Qed.

(** The updated structure: field [fi] has the new content [c']. *)
Definition fupd (f : field_id -> ctree) (fi : field_id) (c' : ctree) : field_id -> ctree :=
  fun fj => if Z.eqb fj fi then c' else f fj.

Theorem st_update_sound : forall (M : Type) (G : M -> ctree -> Prop) ofr fu (s : strc M) f fi
    c' v,
  fu (st_read ofr s fi) = Some v -> G v c' ->
  strc_sat G s f ->
  exists s', st_update ofr fu s fi = Some s' /\ strc_sat G s' (fupd f fi c').
Proof.
  intros M G ofr fu s f fi c' v Hfu Hv H. unfold st_update. rewrite Hfu.
  eexists. split; [reflexivity |]. intros fj. cbn [st_flds st_pad]. rewrite fld_find_add.
  unfold fupd.
  rewrite (Z.eqb_sym fj fi). destruct (Z.eqb fi fj); [exact Hv | apply H].
Qed.

Lemma st_unify_find : forall (M : Type) ofr fu (s1 s2 : strc M) k,
  fld_find k (st_flds (st_unify ofr fu s1 s2)) =
  match fld_find k (st_flds s1) with
  | Some v1 => Some (fu v1 (st_read ofr s2 k))
  | None =>
    match fld_find k (st_flds s2) with
    | Some v2 => Some (fu (ofr (st_pad s1)) v2)
    | None => None
    end
  end.
Proof.
  intros M ofr fu s1 s2 k. unfold st_unify. simpl. rewrite fld_find_app.
  rewrite (fld_find_mapk M M (fun k0 v => fu v (st_read ofr s2 k0))).
  destruct (fld_find k (st_flds s1)) as [v1|] eqn:E1; simpl; [reflexivity |].
  rewrite (fld_find_mapk M M (fun _ v => fu (ofr (st_pad s1)) v)).
  rewrite (fld_find_filter M (fun k0 => match fld_find k0 (st_flds s1) with
                                        | Some _ => false
                                        | None => true
                                        end)).
  rewrite E1. destruct (fld_find k (st_flds s2)); reflexivity.
Qed.

Theorem st_unify_sound_l : forall (M : Type) (G : M -> ctree -> Prop) ofr fu (s1 s2 : strc M) f,
  (forall a b c, G a c -> G (fu a b) c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  strc_sat G s1 f -> strc_sat G (st_unify ofr fu s1 s2) f.
Proof.
  intros M G ofr fu s1 s2 f Hfu Hofr H fi. specialize (H fi). rewrite st_unify_find.
  destruct (fld_find fi (st_flds s1)) as [v1|].
  - apply Hfu. exact H.
  - destruct (fld_find fi (st_flds s2)) as [v2|].
    + apply Hfu. apply Hofr. exact H.
    + simpl. apply leaves_sat_join_l. exact H.
Qed.

Theorem st_unify_sound_r : forall (M : Type) (G : M -> ctree -> Prop) ofr fu (s1 s2 : strc M) f,
  (forall a b c, G b c -> G (fu a b) c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  strc_sat G s2 f -> strc_sat G (st_unify ofr fu s1 s2) f.
Proof.
  intros M G ofr fu s1 s2 f Hfu Hofr H fi. rewrite st_unify_find.
  destruct (fld_find fi (st_flds s1)) as [v1|].
  - apply Hfu. apply st_read_sound; assumption.
  - specialize (H fi). destruct (fld_find fi (st_flds s2)) as [v2|].
    + apply Hfu. exact H.
    + simpl. apply leaves_sat_join_r. exact H.
Qed.

Theorem st_is_included_sound : forall (M : Type) (G : M -> ctree -> Prop) inc ofr
    (s1 s2 : strc M) f,
  (forall v1 v2 c, inc v1 v2 = true -> G v1 c -> G v2 c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  (forall p c, G (ofr p) c -> leaves_sat (gamma_bit p) c) ->
  st_is_included inc ofr s1 s2 = true ->
  strc_sat G s1 f -> strc_sat G s2 f.
Proof.
  intros M G inc ofr s1 s2 f Hinc Hofr Hofr' Hi H fi. unfold st_is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [Hp Hall]. rewrite forallb_forall in Hall.
  destruct (fld_find fi (st_flds s2)) as [v2|] eqn:E2.
  - assert (Hin : In fi (map fst (st_flds s1) ++ map fst (st_flds s2))).
    { apply in_or_app. right. clear -E2. induction (st_flds s2) as [|[k v] q IH]; simpl in *;
        [discriminate |]. destruct (Z.eqb_spec k fi) as [E|E]; [left; exact E | right; auto]. }
    specialize (Hall fi Hin). pose proof (st_read_sound M G ofr s1 f fi Hofr H) as Hr.
    pose proof (Hinc _ _ _ Hall Hr) as Hr2. unfold st_read in Hr2. rewrite E2 in Hr2. exact Hr2.
  - destruct (fld_find fi (st_flds s1)) as [v1|] eqn:E1.
    + assert (Hin : In fi (map fst (st_flds s1) ++ map fst (st_flds s2))).
      { apply in_or_app. left. clear -E1. induction (st_flds s1) as [|[k v] q IH]; simpl in *;
          [discriminate |]. destruct (Z.eqb_spec k fi) as [E|E]; [left; exact E | right; auto]. }
      specialize (Hall fi Hin). pose proof (st_read_sound M G ofr s1 f fi Hofr H) as Hr.
      pose proof (Hinc _ _ _ Hall Hr) as Hr2. unfold st_read in Hr2. rewrite E2 in Hr2.
      apply Hofr'. exact Hr2.
    + specialize (H fi). rewrite E1 in H. eapply leaves_sat_impl; [| exact H].
      intros c. apply bit_is_included_sound. exact Hp.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Disjunctions of structures                                             *)
(** ------------------------------------------------------------------------- *)

(** A disjunction maps a valuation of the key fields to a structure.  The
    concretization is the union of the cases: the valuations only direct
    which cases are merged. *)
Definition disj (M : Type) : Type := list (valuation * strc M).

Definition dj_sat {M : Type} (G : M -> ctree -> Prop) (d : disj M)
    (f : field_id -> ctree) : Prop :=
  exists c, In c d /\ strc_sat G (snd c) f.

Fixpoint val_eqb (a b : valuation) : bool :=
  match a, b with
  | [], [] => true
  | x :: q1, y :: q2 => Z.eqb (fst x) (fst y) && Z.eqb (snd x) (snd y) && val_eqb q1 q2
  | _, _ => false
  end.

Lemma val_eqb_eq : forall a b, val_eqb a b = true -> a = b.
Proof.
  induction a as [|[k1 v1] q1 IH]; intros [|[k2 v2] q2]; simpl; try discriminate; [reflexivity |].
  intros H. apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H.
  destruct H as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. apply IH in H3. congruence.
Qed.

Lemma val_eqb_refl : forall a, val_eqb a a = true.
Proof.
  induction a as [|[k v] q IH]; simpl; [reflexivity |]. rewrite !Z.eqb_refl, IH. reflexivity.
Qed.

Fixpoint dj_find {M : Type} (k : valuation) (d : disj M) : option (strc M) :=
  match d with
  | [] => None
  | c :: q => if val_eqb (fst c) k then Some (snd c) else dj_find k q
  end.

Lemma dj_find_in : forall (M : Type) k (d : disj M) s,
  dj_find k d = Some s -> exists c, In c d /\ fst c = k /\ snd c = s.
Proof.
  intros M k d s. induction d as [|c q IH]; simpl; [discriminate |].
  destruct (val_eqb (fst c) k) eqn:E.
  - intros [= <-]. apply val_eqb_eq in E. exists c.
    split; [left; reflexivity | split; [exact E | reflexivity]].
  - intros H. destruct (IH H) as [c' [H1 H2]]. exists c'. split; [right; exact H1 | exact H2].
Qed.

(** [S.eval_key], [S.keys_candidates] and [S.evaluate]. *)
Definition eval_key {M : Type} (toint : M -> option Z) (ofr : bit -> M) (key : field_id)
    (s : strc M) : option Z :=
  toint (st_read ofr s key).

Definition is_some {A : Type} (o : option A) : bool :=
  match o with
  | Some _ => true
  | None => false
  end.

Definition keys_candidates {M : Type} (toint : M -> option Z) (ofr : bit -> M)
    (fields : list field_id) (s : strc M) : list field_id :=
  filter (fun fi => is_some (eval_key toint ofr fi s)) fields.

Fixpoint evaluate {M : Type} (toint : M -> option Z) (ofr : bit -> M) (keys : list field_id)
    (s : strc M) : valuation :=
  match keys with
  | [] => []
  | fi :: q =>
    match eval_key toint ofr fi s with
    | Some v => (fi, v) :: evaluate toint ofr q s
    | None => evaluate toint ofr q s
    end
  end.

Definition dj_keys {M : Type} (d : disj M) : list field_id :=
  match d with
  | c :: _ => map fst (fst c)
  | [] => []
  end.

(** The keys are kept in increasing order of field. *)
Fixpoint key_add (fi : field_id) (keys : list field_id) : list field_id :=
  match keys with
  | [] => [fi]
  | k :: q => if Z.eqb fi k then keys else if Z.ltb fi k then fi :: keys else k :: key_add fi q
  end.

Definition key_remove (fi : field_id) (keys : list field_id) : list field_id :=
  filter (fun k => negb (Z.eqb k fi)) keys.

Definition key_inter (k1 k2 : list field_id) : list field_id :=
  filter (fun x => zmem x k2) k1.

(** Add a case; a case with the same valuation is merged by [mg]. *)
Fixpoint dj_insert {M : Type} (mg : strc M -> strc M -> strc M) (k : valuation) (s : strc M)
    (d : disj M) : disj M :=
  match d with
  | [] => [(k, s)]
  | c :: q =>
    if val_eqb (fst c) k then (fst c, mg s (snd c)) :: q else c :: dj_insert mg k s q
  end.

Lemma dj_insert_keep : forall (M : Type) (G : M -> ctree -> Prop) mg k (s : strc M) d f,
  (forall prev, strc_sat G prev f -> strc_sat G (mg s prev) f) ->
  dj_sat G d f -> dj_sat G (dj_insert mg k s d) f.
Proof.
  intros M G mg k s d f Hmg. induction d as [|c q IH]; intros [c0 [Hin Hc]]; [destruct Hin |].
  simpl. destruct (val_eqb (fst c) k).
  - destruct Hin as [<- | Hin].
    + eexists. split; [left; reflexivity |]. simpl. apply Hmg. exact Hc.
    + exists c0. split; [right; exact Hin | exact Hc].
  - destruct Hin as [<- | Hin].
    + exists c. split; [left; reflexivity | exact Hc].
    + destruct IH as [c1 [H1 H2]]; [exists c0; split; assumption |].
      exists c1. split; [right; exact H1 | exact H2].
Qed.

Lemma dj_insert_new : forall (M : Type) (G : M -> ctree -> Prop) mg k (s : strc M) d f,
  (forall prev, strc_sat G (mg s prev) f) ->
  strc_sat G s f -> dj_sat G (dj_insert mg k s d) f.
Proof.
  intros M G mg k s d f Hmg Hs. induction d as [|c q IH]; simpl.
  - eexists. split; [left; reflexivity | exact Hs].
  - destruct (val_eqb (fst c) k).
    + eexists. split; [left; reflexivity |]. simpl. apply Hmg.
    + destruct IH as [c1 [H1 H2]]. exists c1. split; [right; exact H1 | exact H2].
Qed.

Lemma dj_insert_keys : forall (M : Type) mg k (s : strc M) d x,
  In x (map fst (dj_insert mg k s d)) -> x = k \/ In x (map fst d).
Proof.
  intros M mg k s d x. induction d as [|c q IH]; simpl.
  - intros [H | []]. left. symmetry. exact H.
  - destruct (val_eqb (fst c) k); simpl.
    + intros H. right. exact H.
    + intros [H | H]; [right; left; exact H |]. destruct (IH H) as [H1 | H1];
        [left; exact H1 | right; right; exact H1].
Qed.

Lemma dj_insert_nodup : forall (M : Type) mg k (s : strc M) d,
  NoDup (map fst d) -> NoDup (map fst (dj_insert mg k s d)).
Proof.
  intros M mg k s d. induction d as [|c q IH]; simpl; intros Hn.
  - constructor; [intros [] | constructor].
  - inversion Hn as [|x l Hx Hl]; subst. destruct (val_eqb (fst c) k) eqn:E; simpl.
    + constructor; assumption.
    + constructor; [| apply IH; exact Hl]. intros Hin.
      destruct (dj_insert_keys _ _ _ _ _ _ Hin) as [H1 | H1]; [| contradiction].
      rewrite H1, val_eqb_refl in E. discriminate.
Qed.

Lemma dj_find_nodup : forall (M : Type) (d : disj M) c,
  NoDup (map fst d) -> In c d -> dj_find (fst c) d = Some (snd c).
Proof.
  intros M d c. induction d as [|c0 q IH]; simpl; intros Hn Hin; [destruct Hin |].
  inversion Hn as [|x l Hx Hl]; subst. destruct Hin as [-> | Hin].
  - rewrite val_eqb_refl. reflexivity.
  - destruct (val_eqb (fst c0) (fst c)) eqn:E; [| apply IH; assumption].
    apply val_eqb_eq in E. exfalso. apply Hx. rewrite E. apply in_map. exact Hin.
Qed.

(** [reevaluate]: the cases under another set of keys. *)
Definition dj_reevaluate {M : Type} (toint : M -> option Z) (ofr : bit -> M)
    (mg : strc M -> strc M -> strc M) (keys : list field_id) (d : disj M) : disj M :=
  fold_right (fun c acc => dj_insert mg (evaluate toint ofr keys (snd c)) (snd c) acc) [] d.

Lemma dj_reevaluate_sound : forall (M : Type) (G : M -> ctree -> Prop) toint ofr mg keys
    (d : disj M) f,
  (forall a b, strc_sat G a f -> strc_sat G (mg a b) f) ->
  (forall a b, strc_sat G b f -> strc_sat G (mg a b) f) ->
  dj_sat G d f -> dj_sat G (dj_reevaluate toint ofr mg keys d) f.
Proof.
  intros M G toint ofr mg keys d f Hl Hr. induction d as [|c q IH]; intros [c0 [Hin Hc]];
    [destruct Hin |]. simpl. destruct Hin as [<- | Hin].
  - apply dj_insert_new; [intros prev; apply Hl; exact Hc | exact Hc].
  - apply dj_insert_keep; [intros prev Hp; apply Hr; exact Hp |].
    apply IH. exists c0. split; assumption.
Qed.

Lemma dj_reevaluate_nodup : forall (M : Type) toint ofr mg keys (d : disj M),
  NoDup (map fst (dj_reevaluate toint ofr mg keys d)).
Proof.
  intros M toint ofr mg keys d. induction d as [|c q IH]; simpl; [constructor |].
  apply dj_insert_nodup. exact IH.
Qed.

(** [smash]: one structure for the whole disjunction. *)
Definition dj_smash {M : Type} (mg : strc M -> strc M -> strc M) (d : disj M) : strc M :=
  match d with
  | [] => st_of_raw bit_top
  | c :: q => fold_left (fun acc x => mg (snd x) acc) q (snd c)
  end.

Theorem dj_smash_sound : forall (M : Type) (G : M -> ctree -> Prop) mg (d : disj M) f,
  (forall a b, strc_sat G a f -> strc_sat G (mg a b) f) ->
  (forall a b, strc_sat G b f -> strc_sat G (mg a b) f) ->
  dj_sat G d f -> strc_sat G (dj_smash mg d) f.
Proof.
  intros M G mg d f Hl Hr [c0 [Hin Hc]]. destruct d as [|c q]; [destruct Hin |]. simpl.
  assert (Hgen : forall (l : disj M) acc,
             strc_sat G acc f \/ (exists x, In x l /\ strc_sat G (snd x) f) ->
             strc_sat G (fold_left (fun acc x => mg (snd x) acc) l acc) f).
  { induction l as [|y l IH]; intros acc H; simpl.
    - destruct H as [H | [x [[] _]]]. exact H.
    - apply IH. destruct H as [H | [x [[<- | Hx] Hs]]].
      + left. apply Hr. exact H.
      + left. apply Hl. exact Hs.
      + right. exists x. split; assumption. }
  apply Hgen. destruct Hin as [<- | Hin]; [left; exact Hc | right; exists c0; split; assumption].
Qed.

(** [of_struct], [to_struct], [of_raw], [raw]. *)
Definition dj_of_struct {M : Type} (toint : M -> option Z) (ofr : bit -> M)
    (fields : list field_id) (s : strc M) : disj M :=
  [(evaluate toint ofr (keys_candidates toint ofr fields s) s, s)].

Definition dj_to_struct {M : Type} (mg : strc M -> strc M -> strc M) (d : disj M) : strc M :=
  dj_smash mg d.

Definition dj_of_raw {M : Type} (toint : M -> option Z) (ofr : bit -> M)
    (fields : list field_id) (b : bit) : disj M :=
  dj_of_struct toint ofr fields (st_of_raw b).

Definition dj_raw {M : Type} (rw : M -> bit) (d : disj M) : bit :=
  match fold_right (fun c acc => raw_cases_step (st_raw rw (snd c)) acc) None d with
  | Some b => b
  | None => BUninit
  end.

Theorem dj_of_struct_sound : forall (M : Type) (G : M -> ctree -> Prop) toint ofr fields
    (s : strc M) f,
  strc_sat G s f -> dj_sat G (dj_of_struct toint ofr fields s) f.
Proof.
  intros M G toint ofr fields s f H. eexists. split; [left; reflexivity | exact H].
Qed.

Theorem dj_of_raw_sound : forall (M : Type) (G : M -> ctree -> Prop) toint ofr fields b f,
  (forall fi, leaves_sat (gamma_bit b) (f fi)) -> dj_sat G (dj_of_raw toint ofr fields b) f.
Proof.
  intros M G toint ofr fields b f H. apply dj_of_struct_sound. apply st_of_raw_sound. exact H.
Qed.

Theorem dj_raw_sound : forall (M : Type) (G : M -> ctree -> Prop) rw (d : disj M) f fi,
  (forall m c, G m c -> leaves_sat (gamma_bit (rw m)) c) ->
  dj_sat G d f -> leaves_sat (gamma_bit (dj_raw rw d)) (f fi).
Proof.
  intros M G rw d f fi Hrw [c [Hin Hc]]. unfold dj_raw.
  pose proof (st_raw_sound M G rw (snd c) f fi Hrw Hc) as Hraw.
  destruct (raw_cases_fold_sound _ (fun c => st_raw rw (snd c)) d (f fi)
              (ex_intro _ c (conj Hin Hraw))) as [b [Hb Hs]].
  rewrite Hb. exact Hs.
Qed.

(** [weak_erase]. *)
Definition dj_weak_erase {M : Type} (toint : M -> option Z) (ofr : bit -> M)
    (mg : strc M -> strc M -> strc M) (we : M -> M) (fields : list field_id) (b : bit)
    (d : disj M) : disj M :=
  dj_of_struct toint ofr fields
    (dj_smash mg (map (fun c => (fst c, st_weak_erase we b (snd c))) d)).

Theorem dj_weak_erase_sound : forall (M : Type) (G : M -> ctree -> Prop) toint ofr mg we fields
    b (d : disj M) f f',
  (forall a c, strc_sat G a f' -> strc_sat G (mg a c) f') ->
  (forall a c, strc_sat G c f' -> strc_sat G (mg a c) f') ->
  (forall v fi, G v (f fi) -> G (we v) (f' fi)) ->
  (forall p fi, leaves_sat (gamma_bit p) (f fi) -> leaves_sat (gamma_bit (bit_join b p)) (f' fi)) ->
  dj_sat G d f -> dj_sat G (dj_weak_erase toint ofr mg we fields b d) f'.
Proof.
  intros M G toint ofr mg we fields b d f f' Hl Hr Hwe Hp [c [Hin Hc]].
  apply dj_of_struct_sound. apply dj_smash_sound; try assumption.
  exists (fst c, st_weak_erase we b (snd c)). split.
  - apply (in_map (fun c => (fst c, st_weak_erase we b (snd c)))). exact Hin.
  - simpl. eapply st_weak_erase_sound; [exact Hwe | intros fi; apply Hp | exact Hc].
Qed.

(** [is_included]. *)
Definition dj_is_included {M : Type} (inc : M -> M -> bool) (ofr : bit -> M)
    (d1 d2 : disj M) : bool :=
  forallb (fun c =>
             match dj_find (fst c) d2 with
             | Some s2 => st_is_included inc ofr (snd c) s2
             | None => false
             end) d1.

Theorem dj_is_included_sound : forall (M : Type) (G : M -> ctree -> Prop) inc ofr
    (d1 d2 : disj M) f,
  (forall v1 v2 c, inc v1 v2 = true -> G v1 c -> G v2 c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  (forall p c, G (ofr p) c -> leaves_sat (gamma_bit p) c) ->
  dj_is_included inc ofr d1 d2 = true ->
  dj_sat G d1 f -> dj_sat G d2 f.
Proof.
  intros M G inc ofr d1 d2 f Hinc Hofr Hofr' Hi [c [Hin Hc]]. unfold dj_is_included in Hi.
  rewrite forallb_forall in Hi. specialize (Hi c Hin).
  destruct (dj_find (fst c) d2) as [s2|] eqn:E; [| discriminate].
  destruct (dj_find_in _ _ _ _ E) as [c2 [H1 [_ H2]]]. exists c2. split; [exact H1 |].
  rewrite H2. eapply st_is_included_sound; eassumption.
Qed.

(** [unify]. *)
Definition dj_unify {M : Type} (toint : M -> option Z) (ofr : bit -> M)
    (mgl mgr : strc M -> strc M -> strc M) (fu : M -> M -> M) (d1 d2 : disj M) : disj M :=
  let keys := key_inter (dj_keys d1) (dj_keys d2) in
  let m1 := dj_reevaluate toint ofr mgl keys d1 in
  let m2 := dj_reevaluate toint ofr mgr keys d2 in
  map (fun c =>
         match dj_find (fst c) m2 with
         | Some s2 => (fst c, st_unify ofr fu (snd c) s2)
         | None => c
         end) m1 ++
  filter (fun c => negb (is_some (dj_find (fst c) m1))) m2.

Theorem dj_unify_sound_l : forall (M : Type) (G : M -> ctree -> Prop) toint ofr mgl mgr fu
    (d1 d2 : disj M) f,
  (forall a b, strc_sat G a f -> strc_sat G (mgl a b) f) ->
  (forall a b, strc_sat G b f -> strc_sat G (mgl a b) f) ->
  (forall a b c, G a c -> G (fu a b) c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  dj_sat G d1 f -> dj_sat G (dj_unify toint ofr mgl mgr fu d1 d2) f.
Proof.
  intros M G toint ofr mgl mgr fu d1 d2 f Hl Hr Hfu Hofr H. unfold dj_unify.
  set (keys := key_inter (dj_keys d1) (dj_keys d2)).
  destruct (dj_reevaluate_sound M G toint ofr mgl keys d1 f Hl Hr H) as [c [Hin Hc]].
  set (m2 := dj_reevaluate toint ofr mgr keys d2).
  exists (match dj_find (fst c) m2 with
          | Some s2 => (fst c, st_unify ofr fu (snd c) s2)
          | None => c
          end). split.
  - apply in_or_app. left.
    apply (in_map (fun c => match dj_find (fst c) m2 with
                            | Some s2 => (fst c, st_unify ofr fu (snd c) s2)
                            | None => c
                            end)). exact Hin.
  - destruct (dj_find (fst c) m2); [| exact Hc]. simpl. apply st_unify_sound_l; assumption.
Qed.

Theorem dj_unify_sound_r : forall (M : Type) (G : M -> ctree -> Prop) toint ofr mgl mgr fu
    (d1 d2 : disj M) f,
  (forall a b, strc_sat G a f -> strc_sat G (mgr a b) f) ->
  (forall a b, strc_sat G b f -> strc_sat G (mgr a b) f) ->
  (forall a b c, G b c -> G (fu a b) c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  dj_sat G d2 f -> dj_sat G (dj_unify toint ofr mgl mgr fu d1 d2) f.
Proof.
  intros M G toint ofr mgl mgr fu d1 d2 f Hl Hr Hfu Hofr H. unfold dj_unify.
  set (keys := key_inter (dj_keys d1) (dj_keys d2)).
  destruct (dj_reevaluate_sound M G toint ofr mgr keys d2 f Hl Hr H) as [c [Hin Hc]].
  pose proof (dj_reevaluate_nodup M toint ofr mgr keys d2) as Hnd.
  set (m1 := dj_reevaluate toint ofr mgl keys d1).
  set (m2 := dj_reevaluate toint ofr mgr keys d2) in *.
  destruct (dj_find (fst c) m1) as [s1|] eqn:E.
  - destruct (dj_find_in _ _ _ _ E) as [c1 [H1 [Hk H2]]].
    exists (match dj_find (fst c1) m2 with
            | Some s2 => (fst c1, st_unify ofr fu (snd c1) s2)
            | None => c1
            end). split.
    + apply in_or_app. left.
      apply (in_map (fun c => match dj_find (fst c) m2 with
                              | Some s2 => (fst c, st_unify ofr fu (snd c) s2)
                              | None => c
                              end)). exact H1.
    + rewrite Hk. rewrite (dj_find_nodup M m2 c Hnd Hin). simpl.
      apply st_unify_sound_r; assumption.
  - exists c. split; [| exact Hc]. apply in_or_app. right. apply filter_In.
    split; [exact Hin |]. rewrite E. reflexivity.
Qed.

(** [read]. *)
Definition dj_read {M A : Type} (ofr : bit -> M) (mp : M -> A) (red : A -> A -> A)
    (d : disj M) (fi : field_id) : option A :=
  fold_left (fun acc c => opt_red red acc (mp (st_read ofr (snd c) fi))) d None.

Theorem dj_read_sound : forall (M A : Type) (G : M -> ctree -> Prop) (P : A -> ctree -> Prop)
    ofr mp red (d : disj M) f fi,
  (forall v c, G v c -> P (mp v) c) ->
  (forall a b c, P a c -> P (red a b) c) -> (forall a b c, P b c -> P (red a b) c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  dj_sat G d f ->
  exists r, dj_read ofr mp red d fi = Some r /\ P r (f fi).
Proof.
  intros M A G P ofr mp red d f fi Hmp Hl Hr Hofr [c0 [Hin Hc]]. unfold dj_read.
  assert (Hgen : forall (l : disj M) acc,
             acc_ok P (f fi) acc \/ (exists x, In x l /\ strc_sat G (snd x) f) ->
             acc_ok P (f fi)
               (fold_left (fun acc c => opt_red red acc (mp (st_read ofr (snd c) fi))) l acc)).
  { induction l as [|y l IH]; intros acc H; simpl.
    - destruct H as [H | [x [[] _]]]. exact H.
    - apply IH. destruct H as [H | [x [[<- | Hx] Hs]]].
      + left. apply acc_ok_keep; assumption.
      + left. apply acc_ok_add; [exact Hr |]. apply Hmp. apply st_read_sound; assumption.
      + right. exists x. split; assumption. }
  apply Hgen. right. exists c0. split; assumption.
Qed.

(** [update]. *)
Definition dj_update {M : Type} (toint : M -> option Z) (ofr : bit -> M)
    (mg : strc M -> strc M -> strc M) (fu : M -> option M) (d : disj M) (fi : field_id) :
    option (disj M) :=
  let d' :=
    flat_map (fun c => match st_update ofr fu (snd c) fi with
                       | Some s => [(fst c, s)]
                       | None => []
                       end) d in
  match d' with
  | [] => None
  | _ :: _ =>
    let is_key := forallb (fun c => is_some (eval_key toint ofr fi (snd c))) d' in
    let old := dj_keys d' in
    if is_key || zmem fi old then
      Some (dj_reevaluate toint ofr mg (if is_key then key_add fi old else key_remove fi old) d')
    else Some d'
  end.

Theorem dj_update_sound : forall (M : Type) (G : M -> ctree -> Prop) toint ofr mg fu
    (d : disj M) f fi c',
  (forall a b, strc_sat G a (fupd f fi c') -> strc_sat G (mg a b) (fupd f fi c')) ->
  (forall a b, strc_sat G b (fupd f fi c') -> strc_sat G (mg a b) (fupd f fi c')) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  (forall w, G w (f fi) -> exists v, fu w = Some v /\ G v c') ->
  dj_sat G d f ->
  exists d', dj_update toint ofr mg fu d fi = Some d' /\ dj_sat G d' (fupd f fi c').
Proof.
  intros M G toint ofr mg fu d f fi c' Hl Hr Hofr Hfu [c [Hin Hc]]. unfold dj_update.
  set (d' := flat_map (fun c => match st_update ofr fu (snd c) fi with
                                | Some s => [(fst c, s)]
                                | None => []
                                end) d).
  assert (Hd' : dj_sat G d' (fupd f fi c')).
  { destruct (Hfu _ (st_read_sound M G ofr (snd c) f fi Hofr Hc)) as [v [Hv1 Hv2]].
    destruct (st_update_sound M G ofr fu (snd c) f fi c' v Hv1 Hv2 Hc) as [s' [Hs1 Hs2]].
    exists (fst c, s'). split; [| exact Hs2]. unfold d'. apply in_flat_map.
    exists c. split; [exact Hin |]. rewrite Hs1. left. reflexivity. }
  destruct d' as [|c1 q] eqn:Ed.
  - destruct Hd' as [x [[] _]].
  - match goal with
    | |- context [if ?b then _ else _] => destruct b
    end.
    + eexists. split; [reflexivity |]. apply dj_reevaluate_sound; assumption.
    + eexists. split; [reflexivity | exact Hd'].
Qed.
