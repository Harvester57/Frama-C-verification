(** * NegativeWitnesses: catalogue of the behaviours of Frama-C 34.0~beta
    [src/plugins/eva/domains/multidim/] that the verified Multidim_core does
    not reproduce, or reproduces under a stated condition.

    Every entry has a stem.  Its theorems are named after the stem only:
    - [refute_<stem>[_<variant>]]: the faithful model of the upstream
      behaviour violates a specification predicate (statement of the form
      [~ spec upstream_operation], proved on a concrete instance);
    - [fixed_<stem>[_<variant>]_satisfies_spec]: the positive counterpart,
      for every input: the operation of Multidim_core, or the guarded
      operation defined in this file, against the very same specification;
    - [companion_<stem>_<what>]: a concrete instance or a side fact.
    All the theorems of this file are closed under the global context.

    The classification of an entry is NOT part of the theorem names.  It is
    the [class] field of the machine-readable lines below, read by verify.sh
    (identifier of an entry: [<class>_<stem>]):
    - [bug]: a defect confirmed on live Frama-C by the differential probe
      (the [diff] field names its entry of [known_bugs] in
      multidim-verified/diff/diff_report.json, which must say
      [reproduced_live]);
    - [design]: a design assumption or a latent defect of the source that is
      proved at the level of the model only and was not shown reachable
      from a C program;
    - [precond]: a documented precondition, with the total answer of the
      model;
    - [cand]: a rejected candidate.
    The [file] and [lines] fields give the upstream source; [diff] is an
    identifier of diff_report.json or [none].

    WITNESS stem=raw_union_padding class=bug file=typed_memory.ml lines=228 diff=bug_multidim_union_padding
    WITNESS stem=bound_unsigned_wrap class=bug file=segmentation.ml lines=166-184,224-240 diff=bug_multidim_unsigned_wrap_bound
    WITNESS stem=add_index_out_of_range class=bug file=abstract_offset.ml lines=96-115 diff=bug_multidim_pointer_index_range
    WITNESS stem=empty_segmentation class=bug file=segmentation.ml lines=515-518 diff=bug_multidim_partition_empty_crash
    WITNESS stem=weak_erase_array_bounds class=design file=typed_memory.ml lines=250-262 diff=none

    The entry [bound_unsigned_wrap] covers two live defects: the creation of
    a bound from an unsigned expression (theorem
    [refute_bound_unsigned_wrap], known bug
    [bug_multidim_unsigned_wrap_bound]) and the rewriting of the bounds at
    an unsigned assignment (theorem [refute_bound_unsigned_wrap_incr],
    known bug [bug_multidim_unsigned_wrap_incr]).

    The other live defects are in the glue around the verified core
    ([cell_memory.ml], [cell_oracle.ml], and the expressions inside the
    bounds, which Multidim_core restricts to a variable plus a constant).
    They have no model here and therefore no theorem; they are replayed live
    by the differential probe and listed in diff_report.json:

    LIVE id=bug_multidim_copy_loses_referers file=cell_memory.ml lines=310-343,626-637
    LIVE id=bug_multidim_unsigned_wrap_incr file=cell_memory.ml lines=234-249
    LIVE id=bug_multidim_scope_drops_referers file=cell_memory.ml lines=212-217,741-747
    LIVE id=bug_multidim_oracle_addrof_crash file=cell_oracle.ml lines=42-45
    LIVE id=bug_multidim_linearity_addrof file=segmentation.ml lines=137-160
    LIVE id=bug_multidim_memexec_stale_bounds file=cell_memory.ml lines=774-780 *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation AbstractStructure
  TypedMemory.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** raw_union_padding                                                         *)
(** ========================================================================= *)

(** [raw] gives bits that every cell of the memory satisfies.  The reads of
    another member of a union, [to_value], the unification with a memory of
    another shape and the updates through an incompatible type all rely on
    it. *)
Definition raw_spec (rw : mem -> bit) : Prop :=
  forall e m t, gamma e m t -> leaves_sat (gamma_bit (rw m)) t.

(** A union whose active member is an initialized zero and whose other bytes
    are uninitialized: [union { char c; int i; } u; u.c = 0;]. *)
Definition w_union : mem := MUnion 0 BUninit (MRaw bit_zero).
Definition w_union_tree : ctree := CUnion 0 (CLeaf (CInt 0)) (CLeaf CUninit).

Lemma w_union_gamma : forall e, gamma e w_union w_union_tree.
Proof.
  intros e. simpl. intros tg rg [[_ [Ht Hr]] | [Hne _]].
  - subst tg rg. simpl. split; reflexivity.
  - exfalso. apply Hne. reflexivity.
Qed.

(** typed_memory.ml:228 returns the bits of the active member only. *)
Theorem refute_raw_union_padding : ~ raw_spec raw_upstream.
Proof.
  intros H. specialize (H (fun _ => 0) w_union w_union_tree (w_union_gamma _)).
  cbv in H. destruct H as [_ H]. discriminate H.
Qed.

Theorem fixed_raw_union_padding_satisfies_spec : raw_spec raw.
Proof. intros e m t. apply raw_sound. Qed.

(** The consequence for a reader: the raw view of the union says that every
    byte is an initialized zero. *)
Theorem companion_raw_union_padding_values :
  raw_upstream w_union = bit_zero /\ raw w_union = BZero MaybeUninit.
Proof. split; reflexivity. Qed.

(** ========================================================================= *)
(** bound_unsigned_wrap                                                       *)
(** ========================================================================= *)

(** The value of the C expression [x + c] in an unsigned type of [bits]
    bits. *)
Definition c_unsigned (bits v : Z) : Z := v mod 2 ^ bits.

(** A bound [BVar x c] made from the unsigned expression [x + c] must denote
    the value of that expression.  [guard] decides whether the bound is
    made. *)
Definition bound_of_unsigned_spec (bits : Z) (guard : oracle -> var_id -> Z -> bool) : Prop :=
  forall o e x c,
    oracle_sound o e -> guard o x c = true ->
    eval_bound e (BVar x c) = c_unsigned bits (e x + c).

(** segmentation.ml:166-184 makes the bound for every linear expression. *)
Definition guard_upstream (_ : oracle) (_ : var_id) (_ : Z) : bool := true.

(** The bound is made when the oracle proves that [x + c] does not wrap. *)
Definition guard_no_wrap (bits : Z) (o : oracle) (x : var_id) (c : Z) : bool :=
  match b_lo o (BVar x c), b_hi o (BVar x c) with
  | Some l, Some h => Z.leb 0 l && Z.ltb h (2 ^ bits)
  | _, _ => false
  end.

(** [a[i + 4294967295u]] with [i = 1] is [a[0]], not [a[4294967296]]. *)
Theorem refute_bound_unsigned_wrap : ~ bound_of_unsigned_spec 32 guard_upstream.
Proof.
  intros H.
  specialize (H o_top (fun _ => 1) 0 4294967295 (o_top_sound _) eq_refl).
  cbv in H. discriminate H.
Qed.

Theorem fixed_bound_unsigned_wrap_satisfies_spec : forall bits,
  bound_of_unsigned_spec bits (guard_no_wrap bits).
Proof.
  intros bits o e x c Ho Hg. unfold guard_no_wrap in Hg.
  destruct (b_lo o (BVar x c)) as [l|] eqn:El; [| discriminate].
  destruct (b_hi o (BVar x c)) as [h|] eqn:Eh; [| discriminate].
  apply andb_true_iff in Hg. destruct Hg as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  pose proof (b_lo_sound _ _ _ _ Ho El) as Hl.
  pose proof (b_hi_sound _ _ _ _ Ho Eh) as Hh.
  unfold c_unsigned. simpl in *. symmetry. apply Z.mod_small. lia.
Qed.

(** The assignment [x = x + d] in an unsigned type, as the C semantics has
    it, and as cell_memory.ml:234-249 and segmentation.ml:224-240 take it
    ([env_incr]: the new value is the old one plus [d], in unbounded
    integers). *)
Definition env_incr_unsigned (bits : Z) (e e' : env) (x : var_id) (d : Z) : Prop :=
  (forall y, y <> x -> e' y = e y) /\ e' x = c_unsigned bits (e x + d).

Definition incr_unsigned_spec (bits : Z) (guard : oracle -> var_id -> Z -> bool) : Prop :=
  forall o e e' x d,
    oracle_sound o e -> guard o x d = true ->
    env_incr_unsigned bits e e' x d -> env_incr e e' x (Some d).

Definition w_env_after_decr : env := fun y => if Z.eqb y 0 then 4294967295 else 0.

(** [i--] at [i = 0]: the variable becomes 4294967295, not -1. *)
Theorem refute_bound_unsigned_wrap_incr : ~ incr_unsigned_spec 32 guard_upstream.
Proof.
  intros H.
  specialize (H o_top (fun _ => 0) w_env_after_decr 0 (-1) (o_top_sound _) eq_refl).
  assert (Hc : env_incr_unsigned 32 (fun _ => 0) w_env_after_decr 0 (-1)).
  { split; [| reflexivity]. intros y Hy. unfold w_env_after_decr.
    destruct (Z.eqb_spec y 0) as [Heq|Hne]; [contradiction | reflexivity]. }
  specialize (H Hc). destruct H as [_ H]. cbv in H. discriminate H.
Qed.

Theorem fixed_bound_unsigned_wrap_incr_satisfies_spec : forall bits,
  incr_unsigned_spec bits (guard_no_wrap bits).
Proof.
  intros bits o e e' x d Ho Hg [Hother Hx]. split; [exact Hother |].
  rewrite Hx. symmetry.
  exact (fixed_bound_unsigned_wrap_satisfies_spec bits o e x d Ho Hg).
Qed.

(** ========================================================================= *)
(** add_index_out_of_range                                                    *)
(** ========================================================================= *)

(** A path stays inside the arrays of the type it crosses. *)
Fixpoint path_in_bounds (t : mtyp) (p : list pstep) : Prop :=
  match p, t with
  | PIdx i :: q, TArr elem len =>
    0 <= i /\
    match len with
    | Some n => i < n
    | None => True
    end /\
    path_in_bounds elem q
  | _, _ => True
  end.

(** Every path of the offset that [add_index] returns stays inside the
    arrays of the type of the base.  The tree model gives one independent
    cell to every index, so that an index outside an inner array is a cell
    that no other path reaches, whereas the C object at this address is a
    cell of the next row. *)
Definition add_index_spec (addi : oracle -> mtyp -> aoffset -> mbound -> option aoffset) : Prop :=
  forall o e ty base d o' p,
    addi o ty base d = Some o' -> oracle_sound o e -> gamma_off e o' p -> path_in_bounds ty p.

(** abstract_offset.ml:96-115, with its comment "is the new range inside
    bounds ?". *)
Definition add_index_upstream (o : oracle) (_ : mtyp) (base : aoffset) (d : mbound) :
    option aoffset :=
  ao_add_index o base d.

(** The same, kept when the oracle proves that every index range is inside
    its array. *)
Fixpoint ao_in_bounds (o : oracle) (t : mtyp) (off : aoffset) : bool :=
  match off, t with
  | AIndex lo hi _ sub, TArr elem len =>
    match b_lo o lo with
    | Some l => Z.leb 0 l
    | None => false
    end &&
    match len with
    | Some n =>
      match b_hi o hi with
      | Some h => Z.ltb h n
      | None => false
      end
    | None => true
    end &&
    ao_in_bounds o elem sub
  | _, _ => true
  end.

Definition add_index_checked (o : oracle) (t : mtyp) (base : aoffset) (d : mbound) :
    option aoffset :=
  match ao_add_index o base d with
  | Some o' => if ao_in_bounds o t o' then Some o' else None
  | None => None
  end.

Lemma ao_in_bounds_sound : forall o e off t p,
  oracle_sound o e -> ao_in_bounds o t off = true -> gamma_off e off p -> path_in_bounds t p.
Proof.
  intros o e off. induction off as [ty|lo hi el sub IH|ci s fi sub IH]; intros t p Ho Hb Hg.
  - simpl in Hg. subst p. destruct t; exact I.
  - destruct p as [|[i|fj|fj] q]; simpl in Hg; try contradiction.
    destruct Hg as [[Hl Hh] Hq].
    destruct t as [| | | |elem len|]; simpl; try exact I.
    simpl in Hb. apply andb_true_iff in Hb. destruct Hb as [Hb Hsub].
    apply andb_true_iff in Hb. destruct Hb as [Hlo Hhi].
    destruct (b_lo o lo) as [l|] eqn:El; [| discriminate].
    apply Z.leb_le in Hlo. pose proof (b_lo_sound _ _ _ _ Ho El) as Hl'.
    split; [lia |]. split.
    + destruct len as [n|]; [| exact I].
      destruct (b_hi o hi) as [h|] eqn:Eh; [| discriminate].
      apply Z.ltb_lt in Hhi. pose proof (b_hi_sound _ _ _ _ Ho Eh) as Hh'. lia.
    + apply IH; assumption.
  - destruct p as [|[i|fj|fj] q]; simpl in Hg; try contradiction; destruct t; simpl; exact I.
Qed.

(** [int m[4][4]; int *p = &m[0][0]; p[5]]: the offset [m[0][0]] plus 5. *)
Definition w_int : mtyp := TInt 32 true.
Definition w_matrix : mtyp := TArr (TArr w_int (Some 4)) (Some 4).
Definition w_m00 : aoffset :=
  AIndex (BConst 0) (BConst 0) (TArr w_int (Some 4))
    (AIndex (BConst 0) (BConst 0) w_int (ANoOffset w_int)).

Theorem refute_add_index_out_of_range : ~ add_index_spec add_index_upstream.
Proof.
  intros H.
  specialize (H o_top (fun _ => 0) w_matrix w_m00 (BConst 5) _ [PIdx 0; PIdx 5] eq_refl
                (o_top_sound _)).
  assert (Hg : gamma_off (fun _ => 0)
                 (AIndex (BConst 0) (BConst 0) (TArr w_int (Some 4))
                    (AIndex (BConst 5) (BConst 5) w_int (ANoOffset w_int)))
                 [PIdx 0; PIdx 5]).
  { simpl. repeat split; lia. }
  specialize (H Hg). simpl in H. lia.
Qed.

Theorem fixed_add_index_out_of_range_satisfies_spec : add_index_spec add_index_checked.
Proof.
  intros o e ty base d o' p Ha Ho Hg. unfold add_index_checked in Ha.
  destruct (ao_add_index o base d) as [o1|]; [| discriminate].
  destruct (ao_in_bounds o ty o1) eqn:Eb; [| discriminate].
  inversion Ha. subst o'. eapply ao_in_bounds_sound; eassumption.
Qed.

(** The cell [m[0][5]] of the model and the cell [m[1][1]] are two paths of
    the tree, and one object of the C program. *)
Theorem companion_add_index_out_of_range_alias :
  path_bit_offset [] w_matrix [PIdx 0; PIdx 5] = Some 160 /\
  path_bit_offset [] w_matrix [PIdx 1; PIdx 1] = Some 160.
Proof. split; reflexivity. Qed.

Theorem companion_add_index_out_of_range_checked :
  add_index_checked o_top w_matrix w_m00 (BConst 5) = None /\
  add_index_checked o_top w_matrix w_m00 (BConst 3) =
    Some (AIndex (BConst 0) (BConst 0) (TArr w_int (Some 4))
            (AIndex (BConst 3) (BConst 3) w_int (ANoOffset w_int))).
Proof. split; reflexivity. Qed.

(** ========================================================================= *)
(** empty_segmentation                                                        *)
(** ========================================================================= *)

(** segmentation.ml:515-518 asserts that the list of segments is not empty;
    [array_partition a, l, u] with [l = u] on an array without segmentation
    makes one empty segment, which the next update removes, and the
    assertion fails.  In Multidim_core a segmentation without segment is a
    value: every cell is padding. *)
Definition empty_segmentation_spec : Prop :=
  forall (G : mem -> ctree -> Prop) ev start pad cells,
    sgm_sat G ev (mk_sgm start [] pad) cells <->
    (forall i, leaves_sat (gamma_bit pad) (cells i)).

Theorem fixed_empty_segmentation_satisfies_spec : empty_segmentation_spec.
Proof.
  intros G ev start pad cells. unfold sgm_sat, seg_sat. simpl. split.
  - intros [_ H] i. apply H. lia.
  - intros H. split; [exact I |]. intros i _. apply H.
Qed.

(** The invariant check of segmentation.ml:515-518 ([None] is the failed
    assertion) and the property that [remove_empty_segments] relies on: the
    check accepts its result. *)
Definition check_upstream (s : sgm mem) : option (sgm mem) :=
  match sg_segs s with
  | [] => None
  | _ => Some s
  end.

Definition check_total_spec (check : sgm mem -> option (sgm mem)) : Prop :=
  forall o s, check (seg_remove_empty o s) <> None.

(** One segment [0 .. 0]: what [array_partition a, 0, i] makes when [i] is
    0. *)
Definition w_empty_seg : sgm mem := mk_sgm (BConst 0, 0) [(MRaw bit_zero, (BConst 0, 0))] bit_zero.

Theorem refute_empty_segmentation : ~ check_total_spec check_upstream.
Proof. intros H. apply (H o_top w_empty_seg). vm_compute. reflexivity. Qed.

Theorem fixed_empty_segmentation_check_satisfies_spec : check_total_spec (fun s => Some s).
Proof. intros o s. discriminate. Qed.

(** The hint with two equal bounds on raw bits is refused by the guard of
    [add_bounds] or gives a memory that contains the same states. *)
Theorem companion_empty_segmentation_hint : forall e c o m off bounds t,
  oracle_sound o e -> off_inh e off -> gamma e m t ->
  exists m', tm_segmentation_hint c o m off bounds = Some m' /\ gamma e m' t.
Proof. intros e c o m off bounds t. apply tm_segmentation_hint_sound. Qed.

(** ========================================================================= *)
(** weak_erase_array_bounds                                                   *)
(** ========================================================================= *)

(** [weak_erase b m] contains the states of [m] and the states where every
    cell satisfies [b]. *)
Definition weak_erase_spec (we : bit -> mem -> mem) : Prop :=
  forall e b m t, gamma e m t \/ leaves_sat (gamma_bit b) t -> gamma e (we b m) t.

(** typed_memory.ml:252-253 and segmentation.ml:485-490 keep the bounds of
    the segmentation of an array. *)
Definition we_keep_bounds (b : bit) (m : mem) : mem :=
  match m with
  | MArray cell start segs pad =>
    MArray cell start (map (fun sg => (tm_weak_erase b (fst sg), snd sg)) segs) (bit_join pad b)
  | _ => tm_weak_erase b m
  end.

(** A segmentation [0 .. i]: its bounds are ordered in the states of the
    array only, not in the erased states where [i] is negative. *)
Definition w_arr : mem := MArray w_int (BConst 0, 0) [(MRaw bit_zero, (BVar 0 0, 0))] bit_zero.

Theorem refute_weak_erase_array_bounds : ~ weak_erase_spec we_keep_bounds.
Proof.
  intros H.
  specialize (H (fun _ => -1) bit_zero w_arr (CLeaf (CInt 0)) (or_intror eq_refl)).
  unfold we_keep_bounds, w_arr in H. cbn [map fst snd] in H.
  change (seg_sat (gamma (fun _ => -1)) (eval_bound (fun _ => -1)) (BConst 0, 0)
            [(tm_weak_erase bit_zero (MRaw bit_zero), (BVar 0 0, 0))]
            (bit_join bit_zero bit_zero) (as_arr (CLeaf (CInt 0)))) in H.
  destruct H as [[H _] _]. simpl in H. lia.
Qed.

Theorem fixed_weak_erase_array_bounds_satisfies_spec : weak_erase_spec tm_weak_erase.
Proof. intros e b m t. apply tm_weak_erase_sound. Qed.

