(** * WgCompilerLogic: WP compiler, logic semantics, Vset, Vlist, Matrix, wpRTE, wpReached

    Frama-C 35.0~~dev (Bromine):
    - [plugins/wp/src/Vset.ml] (abstract sets, [is_empty] [Descr] defect at
      line 182, [sub_range] singleton empty-range defect at line 105)
    - [plugins/wp/src/Vlist.ml] ([rewrite_length], [rewrite_repeat],
      [get_nth_repeat], [leftmost]/[rightmost] repeat rolling)
    - [plugins/wp/src/Matrix.ml] (polynomial offset bounds/injectivity,
      [Matrix.merge] dimension compatibility)
    - [plugins/wp/src/LogicSemantics.ml] ([access_offset]/[update_offset]
      lens laws), [Cvalues.ml] ([init_value]), [MemoryContext.ml]
      ([main_separation] with nullable guards), [AssignsCompleteness.ml]
    - [plugins/wp/src/wpRTE.ml] ([missing_guards], [special float] status
      copy-paste bug at line 97)
    - [plugins/wp/src/wpReached.ml] ([is_predicate] [Por] bug at line 62,
      memoized DFS cycle bug in [unreachable] at lines 166-178 vs iterative
      fixpoint).

    Every theorem in this module is closed under the global context. *)

From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
Open Scope Z_scope.

Ltac wg_cl_splits :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  end.

(* ========================================================================= *)
(* Section 1: Vset.ml (abstract sets, is_empty, sub_range, disjoint, map_opp)*)
(* ========================================================================= *)

Inductive vset_atom : Type :=
  | VSEmpty
  | VSSingle (z : Z)
  | VSRange (lo hi : option Z)
  | VSDescr (entries : list (Z * bool)).

Definition in_opt_lo (lo : option Z) (x : Z) : bool :=
  match lo with None => true | Some a => a <=? x end.

Definition in_opt_hi (hi : option Z) (x : Z) : bool :=
  match hi with None => true | Some b => x <=? b end.

Definition vset_in_range (x : Z) (lo hi : option Z) : bool :=
  in_opt_lo lo x && in_opt_hi hi x.

Fixpoint vset_descr_mem (x : Z) (entries : list (Z * bool)) : bool :=
  match entries with
  | [] => false
  | (v, guard) :: tl => (guard && Z.eqb x v) || vset_descr_mem x tl
  end.

Definition vset_atom_mem (x : Z) (s : vset_atom) : bool :=
  match s with
  | VSEmpty => false
  | VSSingle y => Z.eqb x y
  | VSRange lo hi => vset_in_range x lo hi
  | VSDescr entries => vset_descr_mem x entries
  end.

(** Fixed [Vset.is_empty]: [Descr(entries)] is empty iff no entry has [guard = true]. *)
Definition vset_is_empty_fixed (s : vset_atom) : bool :=
  match s with
  | VSEmpty => true
  | VSSingle _ => false
  | VSRange (Some a) (Some b) => b <? a
  | VSRange _ _ => false
  | VSDescr entries => forallb (fun p => negb (snd p)) entries
  end.

(** Upstream [Vset.ml:182]: [Descr(xs, t, p) -> p_forall xs (p_imply p (p_empty t))]
    checks whether the ELEMENT [t] equals the empty-set value (modeled as [0])
    instead of checking [~ p]. *)
Definition vset_is_empty_upstream (s : vset_atom) : bool :=
  match s with
  | VSEmpty => true
  | VSSingle _ => false
  | VSRange (Some a) (Some b) => b <? a
  | VSRange _ _ => false
  | VSDescr entries => forallb (fun p => negb (snd p) || Z.eqb (fst p) 0) entries
  end.

(** Fixed [Vset.sub_range x y a b] ([x..y] subset of [a..b]). *)
Definition vset_sub_range_fixed (x y : Z) (a b : option Z) : bool :=
  negb (x <=? y) || (in_opt_lo a x && in_opt_hi b y).

(** Upstream [Vset.ml:103-106]: when [a = Some z, b = Some z], drops the
    [x <= y ->] guard and returns [x = z /\ y = z]. *)
Definition vset_sub_range_upstream (x y : Z) (a b : option Z) : bool :=
  match a, b with
  | Some z1, Some z2 =>
      if Z.eqb z1 z2 then Z.eqb x z1 && Z.eqb y z1
      else negb (x <=? y) || ((z1 <=? x) && (y <=? z2))
  | _, _ => negb (x <=? y) || (in_opt_lo a x && in_opt_hi b y)
  end.

Definition opt_opp (o : option Z) : option Z :=
  match o with None => None | Some z => Some (- z) end.

Definition vset_map_opp (s : vset_atom) : vset_atom :=
  match s with
  | VSEmpty => VSEmpty
  | VSSingle z => VSSingle (- z)
  | VSRange a b => VSRange (opt_opp b) (opt_opp a)
  | VSDescr entries => VSDescr (map (fun p => (- fst p, snd p)) entries)
  end.

Lemma vset_descr_empty_iff : forall entries,
  forallb (fun p => negb (snd p)) entries = true <->
  (forall x, vset_descr_mem x entries = false).
Proof.
  induction entries as [|[v g] tl IH]; cbn.
  - split; auto.
  - rewrite Bool.andb_true_iff, IH. split.
    + intros [Hg Htl] x. destruct g; [discriminate|]. cbn. apply Htl.
    + intros H. split.
      * specialize (H v). destruct g; [|reflexivity].
        cbn in H. rewrite Z.eqb_refl in H. discriminate.
      * intros x. specialize (H x). rewrite Bool.orb_false_iff in H. apply H.
Qed.

Theorem vset_is_empty_fixed_spec : forall s,
  vset_is_empty_fixed s = true <-> (forall x, vset_atom_mem x s = false).
Proof.
  intros [|y|[a|] [b|]|entries]; cbn.
  - split; auto.
  - split; [discriminate|]. intros H. specialize (H y). rewrite Z.eqb_refl in H. discriminate.
  - unfold vset_in_range. cbn. rewrite Z.ltb_lt. split.
    + intros Hab x. rewrite Bool.andb_false_iff, !Z.leb_gt. lia.
    + intros H. specialize (H a). rewrite Bool.andb_false_iff, !Z.leb_gt in H. lia.
  - split; [discriminate|]. intros H. specialize (H a).
    unfold vset_in_range in H. cbn in H. rewrite Z.leb_refl in H. discriminate.
  - split; [discriminate|]. intros H. specialize (H b).
    unfold vset_in_range in H. cbn in H. rewrite Z.leb_refl in H. discriminate.
  - split; [discriminate|]. intros H. specialize (H 0). discriminate.
  - apply vset_descr_empty_iff.
Qed.

Theorem vset_sub_range_fixed_spec : forall x y a b,
  vset_sub_range_fixed x y a b = true <->
  (forall k, vset_in_range k (Some x) (Some y) = true -> vset_in_range k a b = true).
Proof.
  intros x y [a|] [b|]; unfold vset_sub_range_fixed, vset_in_range; cbn;
    rewrite ?Bool.orb_true_iff, ?Bool.negb_true_iff, ?Bool.andb_true_iff,
            ?Z.leb_gt, ?Z.leb_le; split.
  - intros [Hxy | [Hax Hyb]] k Hk; rewrite Bool.andb_true_iff, !Z.leb_le in Hk;
      rewrite Bool.andb_true_iff, !Z.leb_le; lia.
  - intros H. destruct (Z.le_gt_cases x y) as [Hle | Hgt]; [right | left; exact Hgt].
    pose proof (H x) as Hx. pose proof (H y) as Hy.
    rewrite !Bool.andb_true_iff, !Z.leb_le in Hx, Hy. lia.
  - intros [Hxy | [Hax _]] k Hk; rewrite Bool.andb_true_iff, !Z.leb_le in Hk;
      rewrite Bool.andb_true_iff, Z.leb_le; lia.
  - intros H. destruct (Z.le_gt_cases x y) as [Hle | Hgt]; [right | left; exact Hgt].
    pose proof (H x) as Hx. rewrite !Bool.andb_true_iff, !Z.leb_le in Hx. split; [lia | reflexivity].
  - intros [Hxy | Hyb] k Hk; rewrite Bool.andb_true_iff, !Z.leb_le in Hk;
      rewrite Z.leb_le; lia.
  - intros H. destruct (Z.le_gt_cases x y) as [Hle | Hgt]; [right | left; exact Hgt].
    pose proof (H y) as Hy. rewrite !Bool.andb_true_iff, !Z.leb_le in Hy. lia.
  - intros _ k _. reflexivity.
  - intros _. right. reflexivity.
Qed.

Theorem vset_map_opp_spec : forall x s,
  vset_atom_mem x (vset_map_opp s) = vset_atom_mem (- x) s.
Proof.
  intros x [|y|[a|] [b|]|entries]; cbn.
  - reflexivity.
  - destruct (Z.eqb_spec x (- y)), (Z.eqb_spec (- x) y); try reflexivity; lia.
  - unfold vset_in_range; cbn.
    destruct (Z.leb_spec (- b) x), (Z.leb_spec x (- a)),
             (Z.leb_spec a (- x)), (Z.leb_spec (- x) b); try reflexivity; lia.
  - unfold vset_in_range; cbn.
    destruct (Z.leb_spec x (- a)), (Z.leb_spec a (- x)); try reflexivity; lia.
  - unfold vset_in_range; cbn.
    destruct (Z.leb_spec (- b) x), (Z.leb_spec (- x) b); try reflexivity; lia.
  - reflexivity.
  - induction entries as [|[v g] tl IH]; cbn; [reflexivity|].
    rewrite IH. f_equal. f_equal.
    destruct (Z.eqb_spec x (- v)), (Z.eqb_spec (- x) v); try reflexivity; lia.
Qed.

Theorem vset_upstream_bugs_witness :
  vset_is_empty_upstream (VSDescr [(0, true)]) = true /\
  vset_atom_mem 0 (VSDescr [(0, true)]) = true /\
  vset_is_empty_fixed (VSDescr [(0, true)]) = false /\
  vset_sub_range_upstream 5 3 (Some 0) (Some 0) = false /\
  vset_sub_range_fixed 5 3 (Some 0) (Some 0) = true.
Proof. cbv zeta. wg_cl_splits; reflexivity. Qed.

(* ========================================================================= *)
(* Section 2: Vlist.ml (length, repeat nesting, nth_repeat, repeat rolling)  *)
(* ========================================================================= *)

Section VlistOps.
Variable A : Type.

Fixpoint vl_repeat_n (xs : list A) (n : nat) : list A :=
  match n with O => [] | S k => xs ++ vl_repeat_n xs k end.

Definition vl_repeat (xs : list A) (n : Z) : list A :=
  vl_repeat_n xs (Z.to_nat n).

Lemma vl_repeat_n_len : forall xs n,
  length (vl_repeat_n xs n) = (n * length xs)%nat.
Proof.
  intros xs n. induction n as [|k IH]; cbn; [reflexivity|].
  rewrite length_app, IH. lia.
Qed.

Lemma vl_repeat_n_add : forall xs a b,
  vl_repeat_n xs (a + b) = vl_repeat_n xs a ++ vl_repeat_n xs b.
Proof.
  intros xs a b. induction a as [|a IH]; cbn; [reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma vl_repeat_n_mul : forall xs a b,
  vl_repeat_n (vl_repeat_n xs a) b = vl_repeat_n xs (a * b).
Proof.
  intros xs a b. induction b as [|b IH]; cbn.
  - rewrite Nat.mul_0_r. reflexivity.
  - rewrite IH, Nat.mul_succ_r, Nat.add_comm, vl_repeat_n_add. reflexivity.
Qed.

Lemma vl_repeat_n_roll : forall u us n,
  vl_repeat_n (u ++ us) n ++ u = u ++ vl_repeat_n (us ++ u) n.
Proof.
  intros u us n. induction n as [|k IH]; cbn.
  - rewrite app_nil_r. reflexivity.
  - rewrite <- app_assoc, IH, !app_assoc. reflexivity.
Qed.

Lemma vl_nth_repeat_n : forall (d : A) (xs : list A) (n k : nat),
  (0 < length xs)%nat ->
  (k < n * length xs)%nat ->
  nth k (vl_repeat_n xs n) d = nth (k mod length xs) xs d.
Proof.
  intros d xs n. induction n as [|n IH]; intros k Hlen Hk; [lia|].
  cbn [vl_repeat_n].
  destruct (Nat.lt_ge_cases k (length xs)) as [Hlt | Hge].
  - rewrite app_nth1 by exact Hlt. rewrite Nat.mod_small by exact Hlt. reflexivity.
  - rewrite app_nth2 by exact Hge.
    rewrite IH by lia.
    f_equal.
    replace k with ((k - length xs) + 1 * length xs)%nat at 2 by lia.
    rewrite Nat.Div0.mod_add. reflexivity.
Qed.

(** Proves all four [Vlist.ml] rewriters:
    - [rewrite_length] on [repeat] ([Vlist.ml:122])
    - [rewrite_repeat] nesting ([Vlist.ml:183-186])
    - [leftmost]/[rightmost] repeat rolling ([Vlist.ml:199-201, 235-237])
    - [get_nth_repeat] ([Vlist.ml:160-169]). *)
Theorem vlist_rewriters_sound :
  (forall xs n, Z.of_nat (length (vl_repeat xs n)) =
     if 0 <=? n then n * Z.of_nat (length xs) else 0) /\
  (forall s0 n0 n, 0 <= n0 -> 0 <= n ->
     vl_repeat (vl_repeat s0 n0) n = vl_repeat s0 (n0 * n)) /\
  (forall u us n,
     vl_repeat (u ++ us) n ++ u = u ++ vl_repeat (us ++ u) n) /\
  (forall d xs n k, 0 < n -> (0 < length xs)%nat ->
     0 <= k < n * Z.of_nat (length xs) ->
     nth (Z.to_nat k) (vl_repeat xs n) d = nth (Z.to_nat (k mod Z.of_nat (length xs))) xs d).
Proof.
  unfold vl_repeat. wg_cl_splits.
  - intros xs n. rewrite vl_repeat_n_len, Nat2Z.inj_mul.
    destruct (Z.leb_spec 0 n); [rewrite Z2Nat.id by lia; reflexivity|].
    replace (Z.to_nat n) with 0%nat by lia. cbn. reflexivity.
  - intros s0 n0 n H0 Hn. rewrite vl_repeat_n_mul, Z2Nat.inj_mul by lia. reflexivity.
  - intros u us n. apply vl_repeat_n_roll.
  - intros d xs n k Hn Hlen Hk.
    rewrite vl_nth_repeat_n by nia.
    f_equal. rewrite Z2Nat.inj_mod by lia. rewrite Nat2Z.id. reflexivity.
Qed.

End VlistOps.

(* ========================================================================= *)
(* Section 3: Matrix.ml (dimension merging & row-major polynomial offsets)   *)
(* ========================================================================= *)

Fixpoint matrix_merge (d1 d2 : list (option Z)) : option (list (option Z)) :=
  match d1, d2 with
  | [], [] => Some []
  | a :: t1, b :: t2 =>
      match matrix_merge t1 t2 with
      | None => None
      | Some rest =>
          match a, b with
          | None, _ | _, None => Some (None :: rest)
          | Some n1, Some n2 => if Z.eqb n1 n2 then Some (Some n1 :: rest) else None
          end
      end
  | _, _ => None
  end.

Fixpoint list_prod_Z (ds : list Z) : Z :=
  match ds with [] => 1 | d :: tl => d * list_prod_Z tl end.

Fixpoint matrix_offset (ds idxs : list Z) : Z :=
  match ds, idxs with
  | _ :: dt, i :: it => i * list_prod_Z dt + matrix_offset dt it
  | _, _ => 0
  end.

Fixpoint matrix_in_range (ds idxs : list Z) : Prop :=
  match ds, idxs with
  | [], [] => True
  | d :: dt, i :: it => 0 <= i < d /\ matrix_in_range dt it
  | _, _ => False
  end.

Lemma list_prod_Z_pos : forall ds idxs,
  matrix_in_range ds idxs -> 0 < list_prod_Z ds.
Proof.
  induction ds as [|d dt IH]; intros [|i it] Hr; cbn in *; try contradiction; [lia|].
  destruct Hr as [Hi Hrest]. specialize (IH it Hrest). nia.
Qed.

Theorem matrix_merge_comm : forall d1 d2,
  matrix_merge d1 d2 = matrix_merge d2 d1.
Proof.
  induction d1 as [|a t1 IH]; intros [|b t2]; cbn; try reflexivity.
  rewrite IH. destruct (matrix_merge t2 t1) as [rest|]; [|reflexivity].
  destruct a as [n1|], b as [n2|]; try reflexivity.
  destruct (Z.eqb_spec n1 n2), (Z.eqb_spec n2 n1); try congruence; reflexivity.
Qed.

Theorem matrix_offset_bounds_and_injective :
  (forall ds idxs, matrix_in_range ds idxs ->
     0 <= matrix_offset ds idxs < list_prod_Z ds) /\
  (forall ds idxs1 idxs2,
     matrix_in_range ds idxs1 -> matrix_in_range ds idxs2 ->
     matrix_offset ds idxs1 = matrix_offset ds idxs2 ->
     idxs1 = idxs2).
Proof.
  assert (Hb : forall ds idxs, matrix_in_range ds idxs ->
                 0 <= matrix_offset ds idxs < list_prod_Z ds).
  { induction ds as [|d dt IH]; intros [|i it] Hr; cbn in *; try contradiction; [lia|].
    destruct Hr as [Hi Hrest]. specialize (IH it Hrest).
    pose proof (list_prod_Z_pos dt it Hrest). nia. }
  split; [exact Hb|].
  induction ds as [|d dt IH]; intros [|i1 t1] [|i2 t2] Hr1 Hr2 Heq;
    cbn in *; try contradiction; [reflexivity|].
  destruct Hr1 as [Hi1 Hrt1], Hr2 as [Hi2 Hrt2].
  pose proof (Hb dt t1 Hrt1) as Hb1.
  pose proof (Hb dt t2 Hrt2) as Hb2.
  pose proof (list_prod_Z_pos dt t1 Hrt1) as Hp.
  assert (Hi : i1 = i2) by nia.
  subst i2. f_equal. apply IH; [exact Hrt1 | exact Hrt2 | lia].
Qed.

(* ========================================================================= *)
(* Section 4: LogicSemantics offsets, Cvalues init, MemoryContext, Assigns   *)
(* ========================================================================= *)

(** Compound C values and offset paths ([LogicSemantics.ml:112-138]). *)
Unset Elimination Schemes.
Inductive cval : Type :=
  | CVAtom (z : Z)
  | CVRec (fields : list (nat * cval))
  | CVArr (elems : list (Z * cval)).
Set Elimination Schemes.

Inductive offset_path : Type :=
  | ONone
  | OField (f : nat) (rest : offset_path)
  | OIndex (k : Z) (rest : offset_path).

Fixpoint assoc_find_nat {V : Type} (k : nat) (l : list (nat * V)) : option V :=
  match l with
  | [] => None
  | (k', v) :: tl => if Nat.eqb k k' then Some v else assoc_find_nat k tl
  end.

Fixpoint assoc_set_nat {V : Type} (k : nat) (v : V) (l : list (nat * V)) : list (nat * V) :=
  match l with
  | [] => [(k, v)]
  | (k', v') :: tl => if Nat.eqb k k' then (k, v) :: tl else (k', v') :: assoc_set_nat k v tl
  end.

Fixpoint assoc_find_Z {V : Type} (k : Z) (l : list (Z * V)) : option V :=
  match l with
  | [] => None
  | (k', v) :: tl => if Z.eqb k k' then Some v else assoc_find_Z k tl
  end.

Fixpoint assoc_set_Z {V : Type} (k : Z) (v : V) (l : list (Z * V)) : list (Z * V) :=
  match l with
  | [] => [(k, v)]
  | (k', v') :: tl => if Z.eqb k k' then (k, v) :: tl else (k', v') :: assoc_set_Z k v tl
  end.

Fixpoint access_offset (v : cval) (p : offset_path) : option cval :=
  match p with
  | ONone => Some v
  | OField f rest =>
      match v with
      | CVRec fds =>
          match assoc_find_nat f fds with
          | Some fv => access_offset fv rest
          | None => None
          end
      | _ => None
      end
  | OIndex k rest =>
      match v with
      | CVArr els =>
          match assoc_find_Z k els with
          | Some ev => access_offset ev rest
          | None => None
          end
      | _ => None
      end
  end.

Fixpoint update_offset (r : cval) (p : offset_path) (v : cval) : option cval :=
  match p with
  | ONone => Some v
  | OField f rest =>
      match r with
      | CVRec fds =>
          match assoc_find_nat f fds with
          | Some fv =>
              match update_offset fv rest v with
              | Some fv' => Some (CVRec (assoc_set_nat f fv' fds))
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  | OIndex k rest =>
      match r with
      | CVArr els =>
          match assoc_find_Z k els with
          | Some ev =>
              match update_offset ev rest v with
              | Some ev' => Some (CVArr (assoc_set_Z k ev' els))
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  end.

Lemma assoc_find_set_nat_eq : forall V (k : nat) (v : V) l,
  assoc_find_nat k (assoc_set_nat k v l) = Some v.
Proof.
  intros V k v. induction l as [|[k' v'] tl IH]; cbn.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec k k') as [<- | Hne]; cbn.
    + rewrite Nat.eqb_refl. reflexivity.
    + destruct (Nat.eqb_spec k k'); [contradiction | exact IH].
Qed.

Lemma assoc_find_set_Z_eq : forall V (k : Z) (v : V) l,
  assoc_find_Z k (assoc_set_Z k v l) = Some v.
Proof.
  intros V k v. induction l as [|[k' v'] tl IH]; cbn.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec k k') as [<- | Hne]; cbn.
    + rewrite Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec k k'); [contradiction | exact IH].
Qed.

Theorem logic_semantics_get_set : forall p r v r',
  update_offset r p v = Some r' -> access_offset r' p = Some v.
Proof.
  induction p as [|f rest IH|k rest IH]; intros r v r' H; cbn in *.
  - injection H as <-. reflexivity.
  - destruct r as [|fds|]; try discriminate.
    destruct (assoc_find_nat f fds) as [fv|]; try discriminate.
    destruct (update_offset fv rest v) as [fv'|] eqn:Eu; try discriminate.
    injection H as <-. cbn. rewrite assoc_find_set_nat_eq. apply (IH fv v fv' Eu).
  - destruct r as [| |els]; try discriminate.
    destruct (assoc_find_Z k els) as [ev|]; try discriminate.
    destruct (update_offset ev rest v) as [ev'|] eqn:Eu; try discriminate.
    injection H as <-. cbn. rewrite assoc_find_set_Z_eq. apply (IH ev v ev' Eu).
Qed.

(** [Cvalues.ml:158-173]: structural [init_value] for scalar, struct, and array types. *)
Unset Elimination Schemes.
Inductive cobj : Type :=
  | COAtom
  | COComp (fields : list cobj)
  | COArr (elem : cobj).
Set Elimination Schemes.

Unset Elimination Schemes.
Inductive init_val : Type :=
  | IVBool (b : bool)
  | IVComp (fields : list init_val)
  | IVArr (elem : init_val).
Set Elimination Schemes.

Fixpoint cvalues_init_value (b : bool) (o : cobj) : init_val :=
  match o with
  | COAtom => IVBool b
  | COComp fs => IVComp (map (cvalues_init_value b) fs)
  | COArr e => IVArr (cvalues_init_value b e)
  end.

Fixpoint init_val_all (b : bool) (iv : init_val) : bool :=
  match iv with
  | IVBool v => Bool.eqb v b
  | IVComp fs => forallb (init_val_all b) fs
  | IVArr e => init_val_all b e
  end.

Theorem cvalues_init_value_sound : forall b o,
  init_val_all b (cvalues_init_value b o) = true.
Proof.
  intros b.
  refine (fix IH (o : cobj) : init_val_all b (cvalues_init_value b o) = true :=
            match o with
            | COAtom => _
            | COComp fs =>
                (fix IHl (l : list cobj) :
                   forallb (init_val_all b) (map (cvalues_init_value b) l) = true :=
                   match l with
                   | [] => eq_refl
                   | f :: tl => _
                   end) fs
            | COArr e => IH e
            end).
  - clear IH. destruct b; reflexivity.
  - cbn. rewrite (IH f), (IHl tl). reflexivity.
Qed.

(** [Cvalues.ml:969-982] (#423 [wp_subset_union_unsound]):
    Pointer-set [\subset(ra, rb)] over finite byte-offset segments [(base, lo, hi)]
    (inclusive intervals [[lo, hi]], empty if [hi < lo]).
    - Upstream checks [forall s in ra, exists t in rb, seg_included s t], which
      is UNSOUNDLY FALSE for [\subset(&a[0..1], \union(&a[0], &a[1]))].
    - Fixed checks pointwise coverage over every cell [(b, o)] in [ra] (exact
      for finite segments: every integer point [o] in [s] belongs to some [t] in [rb]). *)
Record ptr_seg : Type := mk_ptr_seg {
  ps_base : Z;
  ps_lo : Z;
  ps_hi : Z;
}.

Definition seg_in (b o : Z) (s : ptr_seg) : bool :=
  Z.eqb b (ps_base s) && (ps_lo s <=? o) && (o <=? ps_hi s).

Definition seg_included (s t : ptr_seg) : bool :=
  (ps_hi s <? ps_lo s) ||
  (Z.eqb (ps_base s) (ps_base t) && (ps_lo t <=? ps_lo s) && (ps_hi s <=? ps_hi t)).

Definition ptr_set_mem (b o : Z) (rs : list ptr_seg) : bool :=
  existsb (seg_in b o) rs.

Definition wg_ptr_subset_upstream (ra rb : list ptr_seg) : bool :=
  forallb (fun s => existsb (fun t => seg_included s t) rb) ra.

(** Exact computable inclusion of one segment [s] into a union [rb]:
    iterates over offsets [lo .. hi] via [Z.to_nat (hi - lo + 1)]. *)
Fixpoint seg_covered_points (b o : Z) (cnt : nat) (rb : list ptr_seg) : bool :=
  match cnt with
  | O => true
  | S k => ptr_set_mem b o rb && seg_covered_points b (o + 1) k rb
  end.

Definition seg_in_union (s : ptr_seg) (rb : list ptr_seg) : bool :=
  if ps_hi s <? ps_lo s then true
  else seg_covered_points (ps_base s) (ps_lo s) (Z.to_nat (ps_hi s - ps_lo s + 1)) rb.

Definition wg_ptr_subset_fixed (ra rb : list ptr_seg) : bool :=
  forallb (fun s => seg_in_union s rb) ra.

Lemma seg_covered_points_spec : forall cnt b o rb,
  seg_covered_points b o cnt rb = true <->
  (forall k, o <= k < o + Z.of_nat cnt -> ptr_set_mem b k rb = true).
Proof.
  induction cnt as [|n IH]; intros b o rb; cbn.
  - split; [intros _ k Hk; lia | intros _; reflexivity].
  - rewrite Bool.andb_true_iff, IH. split.
    + intros [Ho Hrest] k Hk.
      destruct (Z.eq_dec k o) as [-> | Hne]; [exact Ho|].
      apply Hrest. lia.
    + intros H. split; [apply H; lia | intros k Hk; apply H; lia].
Qed.

Theorem wg_ptr_subset_fixed_spec : forall ra rb,
  wg_ptr_subset_fixed ra rb = true <->
  (forall b o, ptr_set_mem b o ra = true -> ptr_set_mem b o rb = true).
Proof.
  intros ra rb. unfold wg_ptr_subset_fixed. rewrite forallb_forall. split.
  - intros H b o Hmem. unfold ptr_set_mem in Hmem.
    rewrite existsb_exists in Hmem. destruct Hmem as [s [Hin Hsi]].
    specialize (H s Hin). unfold seg_in_union in H.
    unfold seg_in in Hsi. rewrite !Bool.andb_true_iff, Z.eqb_eq, !Z.leb_le in Hsi.
    destruct Hsi as [[Eb Hlo] Hhi].
    destruct (Z.ltb_spec (ps_hi s) (ps_lo s)); [lia|].
    rewrite seg_covered_points_spec in H. subst b.
    apply H. rewrite Z2Nat.id by lia. lia.
  - intros H s Hin. unfold seg_in_union.
    destruct (Z.ltb_spec (ps_hi s) (ps_lo s)); [reflexivity|].
    apply seg_covered_points_spec. intros k Hk.
    rewrite Z2Nat.id in Hk by lia.
    apply H. unfold ptr_set_mem. rewrite existsb_exists.
    exists s. split; [exact Hin|].
    unfold seg_in. rewrite !Bool.andb_true_iff, Z.eqb_eq, !Z.leb_le. lia.
Qed.

Theorem wp_subset_union_bug_witness :
  let ra := [mk_ptr_seg 1 0 1] in
  let rb := [mk_ptr_seg 1 0 0; mk_ptr_seg 1 1 1] in
  wg_ptr_subset_upstream ra rb = false /\
  wg_ptr_subset_fixed ra rb = true.
Proof. split; reflexivity. Qed.

(** [LogicSemantics.ml:885-893] (#424 [wp_pointer_comparable_unsound]):
    - Upstream compiles [\pointer_comparable(a, b)] solely as [base(a) = base(b)],
      rejecting valid [(&x, NULL)] (unsound in hypotheses!) and accepting
      out-of-bounds [(&a[0]+10, &a[0])] (unsound in goals!).
    - Fixed checks valid-or-one-past (or NULL) for both pointers AND
      [(is_null a \/ is_null b \/ base a = base b)]. *)
Definition wg_valid_obj_or_null (alloc : Z -> Z) (base off : Z) : bool :=
  Z.eqb base 0 || ((0 <=? off) && (off <=? alloc base) && (0 <? alloc base)).

Definition wg_ptr_comparable_upstream (ba _oa bb _ob : Z) : bool :=
  Z.eqb ba bb.

Definition wg_ptr_comparable_fixed (alloc : Z -> Z) (ba oa bb ob : Z) : bool :=
  wg_valid_obj_or_null alloc ba oa &&
  wg_valid_obj_or_null alloc bb ob &&
  (Z.eqb ba 0 || Z.eqb bb 0 || Z.eqb ba bb).

Theorem wg_ptr_comparable_fixed_spec : forall alloc ba oa bb ob,
  wg_ptr_comparable_fixed alloc ba oa bb ob = true <->
  ((ba = 0 \/ (0 <= oa <= alloc ba /\ 0 < alloc ba)) /\
   (bb = 0 \/ (0 <= ob <= alloc bb /\ 0 < alloc bb)) /\
   (ba = 0 \/ bb = 0 \/ ba = bb)).
Proof.
  intros alloc ba oa bb ob.
  unfold wg_ptr_comparable_fixed, wg_valid_obj_or_null.
  rewrite !Bool.andb_true_iff, !Bool.orb_true_iff, !Bool.andb_true_iff,
          !Z.eqb_eq, !Z.leb_le, !Z.ltb_lt.
  tauto.
Qed.

Theorem wp_pointer_comparable_bug_witness :
  let alloc (b : Z) := if Z.eqb b 1 then 4 else 0 in
  wg_ptr_comparable_upstream 1 0 0 0 = false /\
  wg_ptr_comparable_fixed alloc 1 0 0 0 = true /\
  wg_ptr_comparable_upstream 1 10 1 0 = true /\
  wg_ptr_comparable_fixed alloc 1 10 1 0 = false.
Proof. cbv zeta. wg_cl_splits; reflexivity. Qed.

(** [LogicAssigns.ml:36-54] & [CfgCompiler]: sequential multi-location
    assigns havoc preserves every chunk outside the union of assigned domains. *)
Definition assigns_domains (rs : list (list nat)) : list nat :=
  flat_map (fun d => d) rs.

Fixpoint apply_assigns_seq (rs : list (list nat)) (st pre : nat -> Z) : Prop :=
  match rs with
  | [] => forall c, st c = pre c
  | d :: tl =>
      exists mid,
        (forall c, ~ In c d -> st c = mid c) /\
        apply_assigns_seq tl mid pre
  end.

Theorem logic_assigns_seq_frame_sound : forall rs st pre c,
  apply_assigns_seq rs st pre ->
  ~ In c (assigns_domains rs) ->
  st c = pre c.
Proof.
  induction rs as [|d tl IH]; intros st pre c Hseq Hni; cbn in *.
  - apply Hseq.
  - destruct Hseq as [mid [Hstep Hrest]].
    assert (Hnd : ~ In c d) by (intro H; apply Hni, in_or_app; left; exact H).
    assert (Hnt : ~ In c (assigns_domains tl)) by (intro H; apply Hni, in_or_app; right; exact H).
    rewrite (Hstep c Hnd). apply (IH mid pre c Hrest Hnt).
Qed.

(** [MemoryContext.ml] nullable-guarded separation ([MemoryContext.ml:255-290]):
    non-null nullable zones separated from fixed zones and pairwise from each
    other guarantee global pairwise disjointness of all active zones. *)
Record mc_zone : Type := mk_mc_zone {
  mcz_base : Z; (* 0 means NULL *)
  mcz_nullable : bool;
}.

Definition mcz_active (z : mc_zone) : Prop := mcz_base z <> 0.

Definition mc_main_sep (fixed nullable : list mc_zone) : Prop :=
  (forall z1 z2, In z1 fixed -> In z2 fixed -> z1 <> z2 -> mcz_base z1 <> mcz_base z2) /\
  (forall n z, In n nullable -> In z fixed -> mcz_active n -> mcz_base n <> mcz_base z) /\
  (forall n1 n2, In n1 nullable -> In n2 nullable -> n1 <> n2 ->
     mcz_active n1 -> mcz_active n2 -> mcz_base n1 <> mcz_base n2).

Theorem memory_context_separation_sound : forall fixed nullable z1 z2,
  mc_main_sep fixed nullable ->
  (forall n f, In n nullable -> In f fixed -> n <> f) ->
  In z1 (fixed ++ nullable) -> In z2 (fixed ++ nullable) ->
  z1 <> z2 -> mcz_active z1 -> mcz_active z2 ->
  mcz_base z1 <> mcz_base z2.
Proof.
  intros fixed nullable z1 z2 (Hff & Hnf & Hnn) Hdisj H1 H2 Hne Ha1 Ha2.
  rewrite in_app_iff in H1, H2.
  destruct H1 as [H1 | H1], H2 as [H2 | H2].
  - apply Hff; assumption.
  - intros Heq. apply (Hnf z2 z1 H2 H1 Ha2). symmetry. exact Heq.
  - apply Hnf; assumption.
  - apply Hnn; assumption.
Qed.

(** [AssignsCompleteness.ml:38-140]: completeness check for pointer returns
    and assigned pointer [\from] clauses. *)
Record assigns_item : Type := mk_asg_item {
  ai_is_result : bool;
  ai_is_ptr : bool;
  ai_has_from : bool;
}.

Definition check_assigns_complete (ret_is_ptr : bool) (has_assigns : bool)
  (items : list assigns_item) : bool :=
  has_assigns &&
  (negb ret_is_ptr || existsb ai_is_result items) &&
  forallb (fun it => negb (ai_is_ptr it) || ai_has_from it) items.

Theorem assigns_completeness_sound : forall ret_is_ptr has_asg items,
  check_assigns_complete ret_is_ptr has_asg items = true <->
  (has_asg = true /\
   (ret_is_ptr = true -> exists it, In it items /\ ai_is_result it = true) /\
   (forall it, In it items -> ai_is_ptr it = true -> ai_has_from it = true)).
Proof.
  intros ret_is_ptr has_asg items. unfold check_assigns_complete.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, Bool.negb_true_iff,
          existsb_exists, forallb_forall.
  split.
  - intros [[Hh Hr] Hf]. wg_cl_splits; [exact Hh| |].
    + intros Hret. destruct Hr as [Hr | Hr]; [congruence | exact Hr].
    + intros it Hin Hp. specialize (Hf it Hin).
      rewrite Bool.orb_true_iff, Bool.negb_true_iff in Hf.
      destruct Hf as [Hnp | Hf]; [congruence | exact Hf].
  - intros (Hh & Hr & Hf). split; [split; [exact Hh|]|].
    + destruct ret_is_ptr; [right; apply Hr; reflexivity | left; reflexivity].
    + intros it Hin. rewrite Bool.orb_true_iff, Bool.negb_true_iff.
      destruct (ai_is_ptr it) eqn:Ep; [right; apply Hf; assumption | left; reflexivity].
Qed.

(* ========================================================================= *)
(* Section 5: wpRTE.ml & wpReached.ml (sound models + upstream defects)      *)
(* ========================================================================= *)

Inductive rte_kind : Type :=
  | RTE_MemAccess
  | RTE_DivMod
  | RTE_SignedOverflow
  | RTE_FloatToInt
  | RTE_SpecialFloat.

Definition rte_eqb (a b : rte_kind) : bool :=
  match a, b with
  | RTE_MemAccess, RTE_MemAccess
  | RTE_DivMod, RTE_DivMod
  | RTE_SignedOverflow, RTE_SignedOverflow
  | RTE_FloatToInt, RTE_FloatToInt
  | RTE_SpecialFloat, RTE_SpecialFloat => true
  | _, _ => false
  end.

Definition all_rtes : list rte_kind :=
  [RTE_MemAccess; RTE_DivMod; RTE_SignedOverflow; RTE_FloatToInt; RTE_SpecialFloat].

(** Fixed [wpRTE.missing_guards]: each RTE kind queries its OWN status flag. *)
Definition wprte_missing_fixed (opt_on computed : rte_kind -> bool) : bool :=
  existsb (fun k => opt_on k && negb (computed k)) all_rtes.

(** Upstream [wpRTE.ml:95-97]: [special float] queries [Float_to_int]'s status! *)
Definition wprte_status_upstream (computed : rte_kind -> bool) (k : rte_kind) : bool :=
  match k with
  | RTE_SpecialFloat => computed RTE_FloatToInt
  | _ => computed k
  end.

Definition wprte_missing_upstream (opt_on computed : rte_kind -> bool) : bool :=
  existsb (fun k => opt_on k && negb (wprte_status_upstream computed k)) all_rtes.

Theorem wprte_missing_fixed_spec : forall opt_on computed,
  wprte_missing_fixed opt_on computed = false <->
  (forall k, opt_on k = true -> computed k = true).
Proof.
  intros opt_on computed. unfold wprte_missing_fixed, all_rtes. cbn.
  rewrite !Bool.orb_false_iff, !Bool.andb_false_iff, !Bool.negb_false_iff.
  split.
  - intros (H1 & H2 & H3 & H4 & H5 & _) k Hk.
    destruct k; [destruct H1 | destruct H2 | destruct H3 | destruct H4 | destruct H5]; congruence.
  - intros H.
    wg_cl_splits; try reflexivity;
      match goal with
      | |- opt_on ?k = false \/ computed ?k = true =>
          destruct (opt_on k) eqn:E; [right; apply H, E | left; reflexivity]
      end.
Qed.

Theorem wprte_special_float_bug_witness :
  let opt_on k := rte_eqb k RTE_SpecialFloat in
  let computed k := rte_eqb k RTE_FloatToInt in
  wprte_missing_upstream opt_on computed = false /\
  wprte_missing_fixed opt_on computed = true.
Proof. split; reflexivity. Qed.

(** [wpReached.ml:48-68]: static true/false predicate analysis [is_predicate]. *)
Inductive rpred : Type :=
  | RPTrue
  | RPFalse
  | RPAtom (a : nat)
  | RPNot (p : rpred)
  | RPAnd (p q : rpred)
  | RPOr (p q : rpred)
  | RPImp (p q : rpred).

Fixpoint rpred_eval (env : nat -> bool) (p : rpred) : bool :=
  match p with
  | RPTrue => true
  | RPFalse => false
  | RPAtom a => env a
  | RPNot q => negb (rpred_eval env q)
  | RPAnd p1 p2 => rpred_eval env p1 && rpred_eval env p2
  | RPOr p1 p2 => rpred_eval env p1 || rpred_eval env p2
  | RPImp p1 p2 => negb (rpred_eval env p1) || rpred_eval env p2
  end.

Fixpoint is_pred_fixed (cond : bool) (p : rpred) : bool :=
  match p with
  | RPFalse => negb cond
  | RPTrue => cond
  | RPAtom _ => false
  | RPNot q => is_pred_fixed (negb cond) q
  | RPAnd p1 p2 =>
      if cond then is_pred_fixed true p1 && is_pred_fixed true p2
      else is_pred_fixed false p1 || is_pred_fixed false p2
  | RPOr p1 p2 =>
      if cond then is_pred_fixed true p1 || is_pred_fixed true p2
      else is_pred_fixed false p1 && is_pred_fixed false p2
  | RPImp p1 p2 =>
      if cond then is_pred_fixed false p1 || is_pred_fixed true p2
      else is_pred_fixed true p1 && is_pred_fixed false p2
  end.

(** Upstream [wpReached.ml:60-63]: [Por] uses [&&] for [cond = true] instead
    of [||] (precision defect: fails to detect [\false || \true] as statically
    true; [cond = false] uses [&&] which is sound). *)
Fixpoint is_pred_upstream (cond : bool) (p : rpred) : bool :=
  match p with
  | RPFalse => negb cond
  | RPTrue => cond
  | RPAtom _ => false
  | RPNot q => is_pred_upstream (negb cond) q
  | RPAnd p1 p2 =>
      if cond then is_pred_upstream true p1 && is_pred_upstream true p2
      else is_pred_upstream false p1 || is_pred_upstream false p2
  | RPOr p1 p2 =>
      if cond then is_pred_upstream true p1 && is_pred_upstream true p2
      else is_pred_upstream false p1 && is_pred_upstream false p2
  | RPImp p1 p2 =>
      if cond then is_pred_upstream false p1 || is_pred_upstream true p2
      else is_pred_upstream true p1 && is_pred_upstream false p2
  end.

Theorem wpreached_is_pred_fixed_sound : forall p cond,
  is_pred_fixed cond p = true ->
  forall env, rpred_eval env p = cond.
Proof.
  induction p; intros cond H env; cbn in *.
  - destruct cond; [reflexivity | discriminate].
  - destruct cond; [discriminate | reflexivity].
  - discriminate.
  - rewrite (IHp (negb cond) H env). destruct cond; reflexivity.
  - destruct cond.
    + apply Bool.andb_true_iff in H as [H1 H2].
      rewrite (IHp1 true H1 env), (IHp2 true H2 env). reflexivity.
    + apply Bool.orb_true_iff in H as [H1 | H2].
      * rewrite (IHp1 false H1 env). reflexivity.
      * rewrite (IHp2 false H2 env), Bool.andb_false_r. reflexivity.
  - destruct cond.
    + apply Bool.orb_true_iff in H as [H1 | H2].
      * rewrite (IHp1 true H1 env). reflexivity.
      * rewrite (IHp2 true H2 env), Bool.orb_true_r. reflexivity.
    + apply Bool.andb_true_iff in H as [H1 H2].
      rewrite (IHp1 false H1 env), (IHp2 false H2 env). reflexivity.
  - destruct cond.
    + apply Bool.orb_true_iff in H as [H1 | H2].
      * rewrite (IHp1 false H1 env). reflexivity.
      * rewrite (IHp2 true H2 env), Bool.orb_true_r. reflexivity.
    + apply Bool.andb_true_iff in H as [H1 H2].
      rewrite (IHp1 true H1 env), (IHp2 false H2 env). reflexivity.
Qed.

Theorem wpreached_por_bug_witness :
  is_pred_upstream true (RPOr RPFalse RPTrue) = false /\
  is_pred_fixed true (RPOr RPFalse RPTrue) = true /\
  (forall env, rpred_eval env (RPOr RPFalse RPTrue) = true).
Proof. wg_cl_splits; auto. Qed.

(** [wpReached.ml:166-178]: iterative reachability fixpoint vs memoized DFS
    cycle bug. Nodes are [0 .. N-1] with predecessor lists [preds : nat -> list nat],
    [is_entry : nat -> bool], [is_dead : nat -> bool]. *)
Definition cfg_reach_step (preds : nat -> list nat) (is_entry is_dead : nat -> bool)
  (r : nat -> bool) (u : nat) : bool :=
  if is_dead u then false
  else is_entry u || existsb r (preds u).

Fixpoint cfg_reach_iter (fuel : nat) (preds : nat -> list nat)
  (is_entry is_dead : nat -> bool) (r : nat -> bool) : nat -> bool :=
  match fuel with
  | O => r
  | S k => cfg_reach_iter k preds is_entry is_dead (cfg_reach_step preds is_entry is_dead r)
  end.

Inductive cfg_live_path (preds : nat -> list nat) (is_entry is_dead : nat -> bool)
  : nat -> nat -> Prop :=
  | CLP_Entry : forall u, is_dead u = false -> is_entry u = true ->
      cfg_live_path preds is_entry is_dead 0%nat u
  | CLP_Step : forall d p u,
      is_dead u = false ->
      In p (preds u) ->
      cfg_live_path preds is_entry is_dead d p ->
      cfg_live_path preds is_entry is_dead (S d) u.

Lemma cfg_reach_step_mono : forall preds is_entry is_dead r1 r2,
  (forall u, r1 u = true -> r2 u = true) ->
  forall u, cfg_reach_step preds is_entry is_dead r1 u = true ->
            cfg_reach_step preds is_entry is_dead r2 u = true.
Proof.
  intros preds is_entry is_dead r1 r2 Hle u H. unfold cfg_reach_step in *.
  destruct (is_dead u); [discriminate|].
  rewrite Bool.orb_true_iff, existsb_exists in *.
  destruct H as [He | [p [Hp Hr]]]; [left; exact He | right; exists p; auto].
Qed.

Theorem wpreached_cfg_reach_complete : forall preds is_entry is_dead d u fuel,
  (d < fuel)%nat ->
  cfg_live_path preds is_entry is_dead d u ->
  cfg_reach_iter fuel preds is_entry is_dead (fun _ => false) u = true.
Proof.
  intros preds is_entry is_dead d u fuel Hlt Hpath.
  assert (Hcomm : forall k r,
    cfg_reach_iter (S k) preds is_entry is_dead r =
    cfg_reach_step preds is_entry is_dead (cfg_reach_iter k preds is_entry is_dead r)).
  { induction k as [|k IH]; intros r; cbn; [reflexivity | apply IH]. }
  assert (Hgen : forall d0 u0 k, (d0 <= k)%nat ->
            cfg_live_path preds is_entry is_dead d0 u0 ->
            cfg_reach_iter (S k) preds is_entry is_dead (fun _ => false) u0 = true).
  { induction d0 as [|d0 IH]; intros u0 k Hle Hp;
      inversion Hp as [? Hd He | ? p ? Hd Hin Hp']; subst.
    - rewrite Hcomm. unfold cfg_reach_step. rewrite Hd, He. reflexivity.
    - destruct k as [|k]; [lia|].
      rewrite Hcomm. unfold cfg_reach_step. rewrite Hd.
      rewrite Bool.orb_true_iff. right. rewrite existsb_exists.
      exists p. split; [exact Hin | apply IH; [lia | exact Hp']]. }
  destruct fuel as [|k]; [lia | apply (Hgen d u k); [lia | exact Hpath]].
Qed.

(** Upstream [wpReached.ml:166-178] memoized DFS on a cycle:
    Graph: node 0 = entry, node 1 (A) has preds [2; 3], node 2 (B) has preds [1],
    node 3 (C) has preds [0]. Visiting A (sets A=unreachable) -> visits B (sets
    B=unreachable) -> reads A (cached true!) -> permanently caches B=true!
    Then A visits C -> entry (false) -> A becomes false, while B stays cached true
    even though path [0 -> 3 -> 1 -> 2] reaches B! *)
Definition dfs_cycle_preds (u : nat) : list nat :=
  match u with
  | 1%nat => [2%nat; 3%nat]
  | 2%nat => [1%nat]
  | 3%nat => [0%nat]
  | _ => []
  end.

Definition dfs_cycle_entry (u : nat) : bool := Nat.eqb u 0%nat.
Definition dfs_cycle_dead (_ : nat) : bool := false.

(** Simulates upstream [wpReached.ml:166-178] memoized DFS starting at [u]
    with memo table [mem : list (nat * bool)] (returns updated memo + result). *)
Fixpoint unreachable_dfs_upstream (fuel : nat) (preds : nat -> list nat)
  (is_entry is_dead : nat -> bool) (mem : list (nat * bool)) (u : nat)
  : list (nat * bool) * bool :=
  match assoc_find_nat u mem with
  | Some r => (mem, r)
  | None =>
      match fuel with
      | O => (mem, true)
      | S k =>
          let mem0 := assoc_set_nat u true mem in
          if is_dead u then (assoc_set_nat u true mem0, true)
          else if is_entry u then (assoc_set_nat u false mem0, false)
          else
            let '(mem1, all_u) :=
              fold_left
                (fun acc p =>
                   let '(m, cur) := acc in
                   if negb cur then (m, false)
                   else unreachable_dfs_upstream k preds is_entry is_dead m p)
                (preds u) (mem0, true) in
            (assoc_set_nat u all_u mem1, all_u)
      end
  end.

Theorem wpreached_dfs_cycle_bug_witness :
  let '(mem_after_A, _) :=
    unreachable_dfs_upstream 10%nat dfs_cycle_preds dfs_cycle_entry dfs_cycle_dead [] 1%nat in
  assoc_find_nat 2%nat mem_after_A = Some true /\
  cfg_reach_iter 4%nat dfs_cycle_preds dfs_cycle_entry dfs_cycle_dead (fun _ => false) 2%nat = true.
Proof. split; reflexivity. Qed.
